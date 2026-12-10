# U32 lemmas in U64.up form: a word is below 2^32 (uval), a sum is its two
# words less 2^32 when the sum came out below the first (A32), a difference
# is its words plus 2^32 when a < b (S32); adding or subtracting 0; and the
# digit algebra of the U64 add and sub (ALGADD, ALGSUB).
import Base
import ../u64.bend as U64
import ./nat.bend as Nx
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def uval(+x: U32) -> {Nat.is_lt(U32.to_nat(x), U64.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U64.up(32n, 1n)), Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), Nx.upE(32n, 1n)),
    Nt.u.val(x))

def tob(c: Bool) -> {U32.to_nat(Bool.to_u32(c)) == U64.bit(c) : Nat}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# up(32, bit(c)) as proof-kit writes it
def upbit(+c: Bool) -> {U64.up(32n, U64.bit(c)) == Arr.C4.Nat.up(32n, Arr.C4.Bit(c)) : Nat}:
  Equal.trans(Nat, U64.up(32n, U64.bit(c)), U64.up(32n, Arr.C4.Bit(c)), Arr.C4.Nat.up(32n, Arr.C4.Bit(c)),
    Equal.cong(Nat, Nat, z => U64.up(32n, z), U64.bit(c), Arr.C4.Bit(c), Nx.bitE(c)),
    Nx.upE(32n, Arr.C4.Bit(c)))

def A32(+a: U32, +b: U32) -> {Nat.add(U32.to_nat(U32.add(a, b)), U64.up(32n, U64.bit(U32.is_lt(U32.add(a, b), a)))) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), U64.up(32n, U64.bit(Arr.C4.Word.carry(32n, x, y, False{})))), Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), Arr.C4.Nat.up(32n, Arr.C4.Bit(Arr.C4.Word.carry(32n, x, y, False{})))), Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), z), U64.up(32n, U64.bit(Arr.C4.Word.carry(32n, x, y, False{}))), Arr.C4.Nat.up(32n, Arr.C4.Bit(Arr.C4.Word.carry(32n, x, y, False{}))), upbit(Arr.C4.Word.carry(32n, x, y, False{}))),
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), Arr.C4.Nat.up(32n, Arr.C4.Bit(Arr.C4.Word.carry(32n, x, y, False{})))), Nat.add(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})), 0n), Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})),
          Arr.C4.Word.adc.val(32n, x, y, False{}),
          Arr.C4.Nat.add_zero(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})))))
      +g = Nx.G(32n, U32.to_nat(U32{x}), U32.to_nat(U32{y}), U32.to_nat(U32.add(U32{x}, U32{y})), U64.bit(Arr.C4.Word.carry(32n, x, y, False{})), uval(U32{x}), uval(U32{y}), e1)
      +eb = Equal.trans(Nat, U64.up(32n, U64.bit(U32.is_lt(U32.add(U32{x}, U32{y}), U32{x}))), U64.up(32n, U64.bit(Nat.is_lt(U32.to_nat(U32.add(U32{x}, U32{y})), U32.to_nat(U32{x})))), U64.up(32n, U64.bit(Arr.C4.Word.carry(32n, x, y, False{}))),
        Equal.cong(Bool, Nat, z => U64.up(32n, U64.bit(z)), U32.is_lt(U32.add(U32{x}, U32{y}), U32{x}), Nat.is_lt(U32.to_nat(U32.add(U32{x}, U32{y})), U32.to_nat(U32{x})), Arr.AR.u32.lt(U32.add(U32{x}, U32{y}), U32{x})),
        Equal.cong(Nat, Nat, z => U64.up(32n, z), U64.bit(Nat.is_lt(U32.to_nat(U32.add(U32{x}, U32{y})), U32.to_nat(U32{x}))), U64.bit(Arr.C4.Word.carry(32n, x, y, False{})), g))
      Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), U64.up(32n, U64.bit(U32.is_lt(U32.add(U32{x}, U32{y}), U32{x})))), Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), U64.up(32n, U64.bit(Arr.C4.Word.carry(32n, x, y, False{})))), Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), z), U64.up(32n, U64.bit(U32.is_lt(U32.add(U32{x}, U32{y}), U32{x}))), U64.up(32n, U64.bit(Arr.C4.Word.carry(32n, x, y, False{}))), eb),
        e1)

def S32(+a: U32, +b: U32) -> {Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)) == Nat.add(U32.to_nat(a), U64.up(32n, U64.bit(U32.is_lt(a, b)))) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      +eU = Equal.trans(Nat, U64.up(32n, U64.bit(U32.is_lt(U32{x}, U32{y}))), U64.up(32n, U64.bit(Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})))), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})))),
        Equal.cong(Bool, Nat, z => U64.up(32n, U64.bit(z)), U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), Arr.AR.u32.lt(U32{x}, U32{y})),
        upbit(Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y}))))
      Equal.trans(Nat, Nat.add(U32.to_nat(U32.sub(U32{x}, U32{y})), U32.to_nat(U32{y})), Nat.add(U32.to_nat(U32{x}), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y}))))), Nat.add(U32.to_nat(U32{x}), U64.up(32n, U64.bit(U32.is_lt(U32{x}, U32{y})))),
        Arr.V.Sub.val(32n, x, y),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32{x}), z), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})))), U64.up(32n, U64.bit(U32.is_lt(U32{x}, U32{y}))),
          Equal.sym(Nat, U64.up(32n, U64.bit(U32.is_lt(U32{x}, U32{y}))), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})))), eU)))

def wadd0(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), False{}, False{}) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{b, +t}:
      match b:
        case False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, wadd0(p, t))
        case True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, wadd0(p, t))

def wsub0(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), True{}, True{}) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{b, +t}:
      match b:
        case False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, wsub0(p, t))
        case True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, wsub0(p, t))

def add0(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, Word.zero(32n), False{}, False{}), w, wadd0(32n, w))

def sub0(a: U32) -> {U32.sub(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, Word.zero(32n), True{}, True{}), w, wsub0(32n, w))

# the sum's digits: lo + 2^k kl = xl + yl, h1 + 2^k j1 = xh + yh and
# h2 + 2^k j2 = h1 + kl give (2^k h2 + lo) + 2^2k (j2 + j1) = x + y
def ALGADD(+k: Nat, +xh: Nat, +xl: Nat, +yh: Nat, +yl: Nat, +lo: Nat, +kl: Nat, +h1: Nat, +j1: Nat, +h2: Nat, +j2: Nat, +elo: {Nat.add(lo, U64.up(k, kl)) == Nat.add(xl, yl) : Nat}, +e1: {Nat.add(h1, U64.up(k, j1)) == Nat.add(xh, yh) : Nat}, +e2: {Nat.add(h2, U64.up(k, j2)) == Nat.add(h1, kl) : Nat}) -> {Nat.add(Nat.add(U64.up(k, h2), lo), U64.up(k, U64.up(k, Nat.add(j2, j1)))) == Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)) : Nat}:
  +hi = Equal.trans(Nat, Nat.add(h2, U64.up(k, Nat.add(j2, j1))), Nat.add(h2, Nat.add(U64.up(k, j2), U64.up(k, j1))), Nat.add(Nat.add(xh, yh), kl),
    Equal.cong(Nat, Nat, z => Nat.add(h2, z), U64.up(k, Nat.add(j2, j1)), Nat.add(U64.up(k, j2), U64.up(k, j1)), Nx.upadd(k, j2, j1)),
    Equal.trans(Nat, Nat.add(h2, Nat.add(U64.up(k, j2), U64.up(k, j1))), Nat.add(Nat.add(h2, U64.up(k, j2)), U64.up(k, j1)), Nat.add(Nat.add(xh, yh), kl),
      Equal.sym(Nat, Nat.add(Nat.add(h2, U64.up(k, j2)), U64.up(k, j1)), Nat.add(h2, Nat.add(U64.up(k, j2), U64.up(k, j1))), Arr.C4.Nat.add_assoc(h2, U64.up(k, j2), U64.up(k, j1))),
      Equal.trans(Nat, Nat.add(Nat.add(h2, U64.up(k, j2)), U64.up(k, j1)), Nat.add(Nat.add(h1, kl), U64.up(k, j1)), Nat.add(Nat.add(xh, yh), kl),
        Equal.cong(Nat, Nat, z => Nat.add(z, U64.up(k, j1)), Nat.add(h2, U64.up(k, j2)), Nat.add(h1, kl), e2),
        Equal.trans(Nat, Nat.add(Nat.add(h1, kl), U64.up(k, j1)), Nat.add(Nat.add(h1, U64.up(k, j1)), kl), Nat.add(Nat.add(xh, yh), kl),
          Nx.swap3(h1, kl, U64.up(k, j1)),
          Equal.cong(Nat, Nat, z => Nat.add(z, kl), Nat.add(h1, U64.up(k, j1)), Nat.add(xh, yh), e1)))))
  Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, h2), lo), U64.up(k, U64.up(k, Nat.add(j2, j1)))), Nat.add(Nat.add(U64.up(k, h2), U64.up(k, U64.up(k, Nat.add(j2, j1)))), lo), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
    Nx.swap3(U64.up(k, h2), lo, U64.up(k, U64.up(k, Nat.add(j2, j1)))),
    Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, h2), U64.up(k, U64.up(k, Nat.add(j2, j1)))), lo), Nat.add(U64.up(k, Nat.add(h2, U64.up(k, Nat.add(j2, j1)))), lo), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
      Equal.cong(Nat, Nat, z => Nat.add(z, lo), Nat.add(U64.up(k, h2), U64.up(k, U64.up(k, Nat.add(j2, j1)))), U64.up(k, Nat.add(h2, U64.up(k, Nat.add(j2, j1)))), Equal.sym(Nat, U64.up(k, Nat.add(h2, U64.up(k, Nat.add(j2, j1)))), Nat.add(U64.up(k, h2), U64.up(k, U64.up(k, Nat.add(j2, j1)))), Nx.upadd(k, h2, U64.up(k, Nat.add(j2, j1))))),
      Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(h2, U64.up(k, Nat.add(j2, j1)))), lo), Nat.add(U64.up(k, Nat.add(Nat.add(xh, yh), kl)), lo), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
        Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, z), lo), Nat.add(h2, U64.up(k, Nat.add(j2, j1))), Nat.add(Nat.add(xh, yh), kl), hi),
        Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(Nat.add(xh, yh), kl)), lo), Nat.add(Nat.add(U64.up(k, Nat.add(xh, yh)), U64.up(k, kl)), lo), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
          Equal.cong(Nat, Nat, z => Nat.add(z, lo), U64.up(k, Nat.add(Nat.add(xh, yh), kl)), Nat.add(U64.up(k, Nat.add(xh, yh)), U64.up(k, kl)), Nx.upadd(k, Nat.add(xh, yh), kl)),
          Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, Nat.add(xh, yh)), U64.up(k, kl)), lo), Nat.add(U64.up(k, Nat.add(xh, yh)), Nat.add(U64.up(k, kl), lo)), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
            Arr.C4.Nat.add_assoc(U64.up(k, Nat.add(xh, yh)), U64.up(k, kl), lo),
            Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(xh, yh)), Nat.add(U64.up(k, kl), lo)), Nat.add(U64.up(k, Nat.add(xh, yh)), Nat.add(lo, U64.up(k, kl))), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
              Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, Nat.add(xh, yh)), z), Nat.add(U64.up(k, kl), lo), Nat.add(lo, U64.up(k, kl)), Arr.C4.Nat.add_comm(U64.up(k, kl), lo)),
              Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(xh, yh)), Nat.add(lo, U64.up(k, kl))), Nat.add(U64.up(k, Nat.add(xh, yh)), Nat.add(xl, yl)), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
                Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, Nat.add(xh, yh)), z), Nat.add(lo, U64.up(k, kl)), Nat.add(xl, yl), elo),
                Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(xh, yh)), Nat.add(xl, yl)), Nat.add(Nat.add(U64.up(k, xh), U64.up(k, yh)), Nat.add(xl, yl)), Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)),
                  Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(xl, yl)), U64.up(k, Nat.add(xh, yh)), Nat.add(U64.up(k, xh), U64.up(k, yh)), Nx.upadd(k, xh, yh)),
                  Equal.sym(Nat, Nat.add(Nat.add(U64.up(k, xh), xl), Nat.add(U64.up(k, yh), yl)), Nat.add(Nat.add(U64.up(k, xh), U64.up(k, yh)), Nat.add(xl, yl)), Arr.C4.Nat.add_swap(U64.up(k, xh), xl, U64.up(k, yh), yl))))))))))

# the difference's digits: lo + yl = xl + 2^k bl, h1 + yh = xh + 2^k j1 and
# h2 + bl = h1 + 2^k j2 give (2^k h2 + lo) + y = x + 2^2k (j1 + j2)
def ALGSUB(+k: Nat, +xh: Nat, +xl: Nat, +yh: Nat, +yl: Nat, +lo: Nat, +bl: Nat, +h1: Nat, +j1: Nat, +h2: Nat, +j2: Nat, +elo: {Nat.add(lo, yl) == Nat.add(xl, U64.up(k, bl)) : Nat}, +e1: {Nat.add(h1, yh) == Nat.add(xh, U64.up(k, j1)) : Nat}, +e2: {Nat.add(h2, bl) == Nat.add(h1, U64.up(k, j2)) : Nat}) -> {Nat.add(Nat.add(U64.up(k, h2), lo), Nat.add(U64.up(k, yh), yl)) == Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))) : Nat}:
  +hi = Equal.trans(Nat, Nat.add(Nat.add(h2, yh), bl), Nat.add(Nat.add(h2, bl), yh), Nat.add(xh, U64.up(k, Nat.add(j1, j2))),
    Nx.swap3(h2, yh, bl),
    Equal.trans(Nat, Nat.add(Nat.add(h2, bl), yh), Nat.add(Nat.add(h1, U64.up(k, j2)), yh), Nat.add(xh, U64.up(k, Nat.add(j1, j2))),
      Equal.cong(Nat, Nat, z => Nat.add(z, yh), Nat.add(h2, bl), Nat.add(h1, U64.up(k, j2)), e2),
      Equal.trans(Nat, Nat.add(Nat.add(h1, U64.up(k, j2)), yh), Nat.add(Nat.add(h1, yh), U64.up(k, j2)), Nat.add(xh, U64.up(k, Nat.add(j1, j2))),
        Nx.swap3(h1, U64.up(k, j2), yh),
        Equal.trans(Nat, Nat.add(Nat.add(h1, yh), U64.up(k, j2)), Nat.add(Nat.add(xh, U64.up(k, j1)), U64.up(k, j2)), Nat.add(xh, U64.up(k, Nat.add(j1, j2))),
          Equal.cong(Nat, Nat, z => Nat.add(z, U64.up(k, j2)), Nat.add(h1, yh), Nat.add(xh, U64.up(k, j1)), e1),
          Equal.trans(Nat, Nat.add(Nat.add(xh, U64.up(k, j1)), U64.up(k, j2)), Nat.add(xh, Nat.add(U64.up(k, j1), U64.up(k, j2))), Nat.add(xh, U64.up(k, Nat.add(j1, j2))),
            Arr.C4.Nat.add_assoc(xh, U64.up(k, j1), U64.up(k, j2)),
            Equal.cong(Nat, Nat, z => Nat.add(xh, z), Nat.add(U64.up(k, j1), U64.up(k, j2)), U64.up(k, Nat.add(j1, j2)), Equal.sym(Nat, U64.up(k, Nat.add(j1, j2)), Nat.add(U64.up(k, j1), U64.up(k, j2)), Nx.upadd(k, j1, j2))))))))
  Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, h2), lo), Nat.add(U64.up(k, yh), yl)), Nat.add(Nat.add(U64.up(k, h2), U64.up(k, yh)), Nat.add(lo, yl)), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
    Arr.C4.Nat.add_swap(U64.up(k, h2), lo, U64.up(k, yh), yl),
    Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, h2), U64.up(k, yh)), Nat.add(lo, yl)), Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(lo, yl)), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(lo, yl)), Nat.add(U64.up(k, h2), U64.up(k, yh)), U64.up(k, Nat.add(h2, yh)), Equal.sym(Nat, U64.up(k, Nat.add(h2, yh)), Nat.add(U64.up(k, h2), U64.up(k, yh)), Nx.upadd(k, h2, yh))),
      Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(lo, yl)), Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(xl, U64.up(k, bl))), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
        Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, Nat.add(h2, yh)), z), Nat.add(lo, yl), Nat.add(xl, U64.up(k, bl)), elo),
        Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(xl, U64.up(k, bl))), Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(U64.up(k, bl), xl)), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
          Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, Nat.add(h2, yh)), z), Nat.add(xl, U64.up(k, bl)), Nat.add(U64.up(k, bl), xl), Arr.C4.Nat.add_comm(xl, U64.up(k, bl))),
          Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(U64.up(k, bl), xl)), Nat.add(Nat.add(U64.up(k, Nat.add(h2, yh)), U64.up(k, bl)), xl), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
            Equal.sym(Nat, Nat.add(Nat.add(U64.up(k, Nat.add(h2, yh)), U64.up(k, bl)), xl), Nat.add(U64.up(k, Nat.add(h2, yh)), Nat.add(U64.up(k, bl), xl)), Arr.C4.Nat.add_assoc(U64.up(k, Nat.add(h2, yh)), U64.up(k, bl), xl)),
            Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, Nat.add(h2, yh)), U64.up(k, bl)), xl), Nat.add(U64.up(k, Nat.add(Nat.add(h2, yh), bl)), xl), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
              Equal.cong(Nat, Nat, z => Nat.add(z, xl), Nat.add(U64.up(k, Nat.add(h2, yh)), U64.up(k, bl)), U64.up(k, Nat.add(Nat.add(h2, yh), bl)), Equal.sym(Nat, U64.up(k, Nat.add(Nat.add(h2, yh), bl)), Nat.add(U64.up(k, Nat.add(h2, yh)), U64.up(k, bl)), Nx.upadd(k, Nat.add(h2, yh), bl))),
              Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(Nat.add(h2, yh), bl)), xl), Nat.add(U64.up(k, Nat.add(xh, U64.up(k, Nat.add(j1, j2)))), xl), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
                Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, z), xl), Nat.add(Nat.add(h2, yh), bl), Nat.add(xh, U64.up(k, Nat.add(j1, j2))), hi),
                Equal.trans(Nat, Nat.add(U64.up(k, Nat.add(xh, U64.up(k, Nat.add(j1, j2)))), xl), Nat.add(Nat.add(U64.up(k, xh), U64.up(k, U64.up(k, Nat.add(j1, j2)))), xl), Nat.add(Nat.add(U64.up(k, xh), xl), U64.up(k, U64.up(k, Nat.add(j1, j2)))),
                  Equal.cong(Nat, Nat, z => Nat.add(z, xl), U64.up(k, Nat.add(xh, U64.up(k, Nat.add(j1, j2)))), Nat.add(U64.up(k, xh), U64.up(k, U64.up(k, Nat.add(j1, j2)))), Nx.upadd(k, xh, U64.up(k, Nat.add(j1, j2)))),
                  Nx.swap3(U64.up(k, xh), U64.up(k, U64.up(k, Nat.add(j1, j2))), xl)))))))))

