# U32 bit lists: spec's bitsn(k, v) against the word's own bits, and the
# shapes the bit reader and writer build (or with a shifted byte, shifts,
# masks). Generic in the counts; nothing big is instantiated.
import Base
import ./spec.bend as S
import ../../proof-kit/bits.bend as Bits
import ../../proof-kit/array.bend as Arr

# the first k bits of an n-bit word, zeros past its end
def bt(+k: Nat, +n: Nat, +w: Word(n)) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      match n w:
        case 0n WNil{}:
          Con{False{}, bt(p, 0n, WNil{})}
        case 1n+(+m) WCon{+b, +t}:
          Con{b, bt(p, m, t)}

# a word padded with a zero on top has the same bits
def bt.pad(+p: Nat, +m: Nat, +t: Word(m)) -> {bt(p, 1n+m, Word.shr.pad(m, t)) == bt(p, m, t) : List<&2, Bool>}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      match m t:
        case 0n WNil{}:
          {==}
        case 1n+(+k) WCon{+b, +s}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{b, l}, bt(q, 1n+k, Word.shr.pad(k, s)), bt(q, k, s), bt.pad(q, k, s))

# the low bit of a word
def hb(+b: Bool, +t: Word(31n)) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, t)) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == False{} : Bool}
      {==}
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, t)) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == True{} : Bool}
      {==}

# spec's bitsn is the word's bits
def G(+k: Nat, +w: Word(32n)) -> {S.bitsn(k, U32{w}) == bt(k, 32n, w) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          +e1 = Equal.trans(List<&2, Bool>, S.bitsn(p, U32{Word.shr.pad(31n, t)}), bt(p, 32n, Word.shr.pad(31n, t)), bt(p, 31n, t), G(p, Word.shr.pad(31n, t)), bt.pad(p, 31n, t))
          +e2 = Equal.cong(Bool, List<&2, Bool>, x => Con{x, S.bitsn(p, U32{Word.shr.pad(31n, t)})}, U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), b, hb(b, t))
          Equal.trans(List<&2, Bool>, Con{U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), S.bitsn(p, U32{Word.shr.pad(31n, t)})}, Con{b, S.bitsn(p, U32{Word.shr.pad(31n, t)})}, Con{b, bt(p, 31n, t)}, e2,
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{b, l}, S.bitsn(p, U32{Word.shr.pad(31n, t)}), bt(p, 31n, t), e1))

# List helpers
# ------------

def lt0(+x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      {==}

# elementwise or / and of two bit lists (of the same length)
def zor(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Nil{} ys:
      ys
    case Con{+x, +xt} Nil{}:
      Con{x, xt}
    case Con{+x, +xt} Con{+y, +yt}:
      Con{Bool.or(x, y), zor(xt, yt)}

def zand(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Nil{} ys:
      []
    case Con{+x, +xt} Nil{}:
      []
    case Con{+x, +xt} Con{+y, +yt}:
      Con{Bool.and(x, y), zand(xt, yt)}

def ones(+k: Nat) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      Con{True{}, ones(p)}

# Word bits
# ---------

def bt.or(+k: Nat, +n: Nat, +a: Word(n), +b: Word(n)) -> {bt(k, n, Word.or(n, a, b)) == zor(bt(k, n, a), bt(k, n, b)) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match n a b:
        case 0n WNil{} WNil{}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, bt(p, 0n, WNil{}), zor(bt(p, 0n, WNil{}), bt(p, 0n, WNil{})), bt.or(p, 0n, WNil{}, WNil{}))
        case 1n+(+m) WCon{+x, +s} WCon{+y, +u}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Bool.or(x, y), l}, bt(p, m, Word.or(m, s, u)), zor(bt(p, m, s), bt(p, m, u)), bt.or(p, m, s, u))

def bt.and(+k: Nat, +n: Nat, +a: Word(n), +b: Word(n)) -> {bt(k, n, Word.and(n, a, b)) == zand(bt(k, n, a), bt(k, n, b)) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match n a b:
        case 0n WNil{} WNil{}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, bt(p, 0n, WNil{}), zand(bt(p, 0n, WNil{}), bt(p, 0n, WNil{})), bt.and(p, 0n, WNil{}, WNil{}))
        case 1n+(+m) WCon{+x, +s} WCon{+y, +u}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Bool.and(x, y), l}, bt(p, m, Word.and(m, s, u)), zand(bt(p, m, s), bt(p, m, u)), bt.and(p, m, s, u))

# shifting left by one pushes the bits up; the top one falls off
def bt.put(+p: Nat, +m: Nat, +c: Bool, +t: Word(m), +h: {Nat.is_lt(p, 1n+m) == True{} : Bool}) -> {bt(p, m, Word.shl.put(m, c, t)) == bt(p, 1n+m, WCon{c, t}) : List<&2, Bool>}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      match m t:
        case 0n WNil{}:
          Arr.C1.Bool.clash.ft({bt(1n+q, 0n, Word.shl.put(0n, c, WNil{})) == bt(1n+q, 1n, WCon{c, WNil{}}) : List<&2, Bool>}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, lt0(q)), h))
        case 1n+(+k) WCon{+b, +s}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{c, l}, bt(q, k, Word.shl.put(k, b, s)), bt(q, 1n+k, WCon{b, s}), bt.put(q, k, b, s, h))

# U32 bits
# --------

def hbit(+v: U32) -> Bool:
  U32.is_eq(U32.and(v, 1), 1)

# shifting left once: a zero comes in below (p < 32 bits looked at)
def shl1(+p: Nat, +v: U32, +h: {Nat.is_lt(p, 32n) == True{} : Bool}) -> {S.bitsn(1n+p, U32.shl(v)) == Con{False{}, S.bitsn(p, v)} : List<&2, Bool>}:
  match v:
    case U32{+w}:
      match w:
        case WCon{+b, +t}:
          Equal.trans(List<&2, Bool>, S.bitsn(1n+p, U32{WCon{False{}, Word.shl.put(31n, b, t)}}), Con{False{}, bt(p, 31n, Word.shl.put(31n, b, t))}, Con{False{}, S.bitsn(p, U32{WCon{b, t}})},
            G(1n+p, WCon{False{}, Word.shl.put(31n, b, t)}),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, bt(p, 31n, Word.shl.put(31n, b, t)), S.bitsn(p, U32{WCon{b, t}}),
              Equal.trans(List<&2, Bool>, bt(p, 31n, Word.shl.put(31n, b, t)), bt(p, 32n, WCon{b, t}), S.bitsn(p, U32{WCon{b, t}}), bt.put(p, 31n, b, t, h), Equal.sym(List<&2, Bool>, S.bitsn(p, U32{WCon{b, t}}), bt(p, 32n, WCon{b, t}), G(p, WCon{b, t})))))

# shifting left by c: c zeros come in below
def shln.bits(+c: Nat, +m: Nat, +v: U32, +h: {Nat.is_lt(Nat.add(c, m), 33n) == True{} : Bool}) -> {S.bitsn(Nat.add(c, m), U32.shln(v, c)) == S.app(S.zeros(c), S.bitsn(m, v)) : List<&2, Bool>}:
  match c:
    case 0n:
      {==}
    case 1n+(+k):
      +ih = shln.bits(k, m, v, Arr.V.Lt.succ(Nat.add(k, m), 32n, h))
      Equal.trans(List<&2, Bool>, S.bitsn(1n+Nat.add(k, m), U32.shl(U32.shln(v, k))), Con{False{}, S.bitsn(Nat.add(k, m), U32.shln(v, k))}, Con{False{}, S.app(S.zeros(k), S.bitsn(m, v))},
        shl1(Nat.add(k, m), U32.shln(v, k), h),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, S.bitsn(Nat.add(k, m), U32.shln(v, k)), S.app(S.zeros(k), S.bitsn(m, v)), ih))

# shifts right commute
def shr.comm(+v: U32, +k: Nat) -> {U32.shrn(U32.shr(v), k) == U32.shr(U32.shrn(v, k)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(U32.shr(v), j), U32.shr(U32.shrn(v, j)), shr.comm(v, j))

# the first k + m bits are the first k, then m from v >> k
def split(+k: Nat, +m: Nat, +v: U32) -> {S.bitsn(Nat.add(k, m), v) == S.app(S.bitsn(k, v), S.bitsn(m, U32.shrn(v, k))) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      +ih = split(j, m, U32.shr(v))
      +e = Equal.cong(U32, List<&2, Bool>, z => S.app(S.bitsn(j, U32.shr(v)), S.bitsn(m, z)), U32.shrn(U32.shr(v), j), U32.shr(U32.shrn(v, j)), shr.comm(v, j))
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{hbit(v), l}, S.bitsn(Nat.add(j, m), U32.shr(v)), S.app(S.bitsn(j, U32.shr(v)), S.bitsn(m, U32.shr(U32.shrn(v, j)))),
        Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(j, m), U32.shr(v)), S.app(S.bitsn(j, U32.shr(v)), S.bitsn(m, U32.shrn(U32.shr(v), j))), S.app(S.bitsn(j, U32.shr(v)), S.bitsn(m, U32.shr(U32.shrn(v, j)))), ih, e))

def bits0(+k: Nat) -> {S.bitsn(k, 0) == S.zeros(k) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, S.bitsn(p, 0), S.zeros(p), bits0(p))

def bits.len(+k: Nat, +v: U32) -> {S.blen(S.bitsn(k, v)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.bitsn(p, U32.shrn(v, 1n))), p, bits.len(p, U32.shrn(v, 1n)))

def zeros.len(+k: Nat) -> {S.blen(S.zeros(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.zeros(p)), p, zeros.len(p))

# Lists of bits
# -------------

def app.assoc(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>) -> {S.app(S.app(a, b), c) == S.app(a, S.app(b, c)) : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, S.app(S.app(t, b), c), S.app(t, S.app(b, c)), app.assoc(t, b, c))

def app.nil(+a: List<&2, Bool>) -> {S.app(a, []) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, S.app(t, []), t, app.nil(t))

def app.len(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {S.blen(S.app(a, b)) == Nat.add(S.blen(a), S.blen(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.app(t, b)), Nat.add(S.blen(t), S.blen(b)), app.len(t, b))

def zor.zl(+ys: List<&2, Bool>) -> {zor(S.zeros(S.blen(ys)), ys) == ys : List<&2, Bool>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{y, l}, zor(S.zeros(S.blen(t)), t), t, zor.zl(t))

def or.f(+x: Bool) -> {Bool.or(x, False{}) == x : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def and.t(+x: Bool) -> {Bool.and(x, True{}) == x : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def and.f(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# x's bits then zeros, or'ed with zeros then y's bits: x then y
def zor.app(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {zor(S.app(xs, S.zeros(S.blen(ys))), S.app(S.zeros(S.blen(xs)), ys)) == S.app(xs, ys) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      zor.zl(ys)
    case Con{+x, +t}:
      Equal.trans(List<&2, Bool>, Con{Bool.or(x, False{}), zor(S.app(t, S.zeros(S.blen(ys))), S.app(S.zeros(S.blen(t)), ys))}, Con{x, zor(S.app(t, S.zeros(S.blen(ys))), S.app(S.zeros(S.blen(t)), ys))}, Con{x, S.app(t, ys)},
        Equal.cong(Bool, List<&2, Bool>, b => Con{b, zor(S.app(t, S.zeros(S.blen(ys))), S.app(S.zeros(S.blen(t)), ys))}, Bool.or(x, False{}), x, or.f(x)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, zor(S.app(t, S.zeros(S.blen(ys))), S.app(S.zeros(S.blen(t)), ys)), S.app(t, ys), zor.app(t, ys)))

# masking with k ones then zeros keeps x's first k bits
def zand.ones(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +zs: List<&2, Bool>) -> {zand(S.app(xs, ys), S.app(ones(S.blen(xs)), zs)) == S.app(xs, zand(ys, zs)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, Bool>, Con{Bool.and(x, True{}), zand(S.app(t, ys), S.app(ones(S.blen(t)), zs))}, Con{x, zand(S.app(t, ys), S.app(ones(S.blen(t)), zs))}, Con{x, S.app(t, zand(ys, zs))},
        Equal.cong(Bool, List<&2, Bool>, b => Con{b, zand(S.app(t, ys), S.app(ones(S.blen(t)), zs))}, Bool.and(x, True{}), x, and.t(x)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, zand(S.app(t, ys), S.app(ones(S.blen(t)), zs)), S.app(t, zand(ys, zs)), zand.ones(t, ys, zs)))

def zand.zeros(+ys: List<&2, Bool>) -> {zand(ys, S.zeros(S.blen(ys))) == S.zeros(S.blen(ys)) : List<&2, Bool>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.trans(List<&2, Bool>, Con{Bool.and(y, False{}), zand(t, S.zeros(S.blen(t)))}, Con{False{}, zand(t, S.zeros(S.blen(t)))}, Con{False{}, S.zeros(S.blen(t))},
        Equal.cong(Bool, List<&2, Bool>, b => Con{b, zand(t, S.zeros(S.blen(t)))}, Bool.and(y, False{}), False{}, and.f(y)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, zand(t, S.zeros(S.blen(t))), S.zeros(S.blen(t)), zand.zeros(t)))

# Values
# ------

def val.bt(+n: Nat, +w: Word(n)) -> {S.val(bt(n, n, w)) == Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+m) WCon{+b, +t}:
      match b:
        case False{}:
          Equal.cong(Nat, Nat, z => Nat.double(z), S.val(bt(m, m, t)), Word.to_nat(m, t), val.bt(m, t))
        case True{}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), S.val(bt(m, m, t)), Word.to_nat(m, t), val.bt(m, t))

# a U32 is the value of its 32 bits
def val.u32(+v: U32) -> {S.val(S.bitsn(32n, v)) == U32.to_nat(v) : Nat}:
  match v:
    case U32{+w}:
      Equal.trans(Nat, S.val(S.bitsn(32n, U32{w})), S.val(bt(32n, 32n, w)), Word.to_nat(32n, w), Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.bitsn(32n, U32{w}), bt(32n, 32n, w), G(32n, w)), val.bt(32n, w))

def val.zeros(+xs: List<&2, Bool>, +m: Nat) -> {S.val(S.app(xs, S.zeros(m))) == S.val(xs) : Nat}:
  match xs:
    case Nil{}:
      match m:
        case 0n:
          {==}
        case 1n+(+k):
          Equal.cong(Nat, Nat, z => Nat.double(z), S.val(S.zeros(k)), 0n, val.zeros([], k))
    case Con{+x, +t}:
      match x:
        case False{}:
          Equal.cong(Nat, Nat, z => Nat.double(z), S.val(S.app(t, S.zeros(m))), S.val(t), val.zeros(t, m))
        case True{}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), S.val(S.app(t, S.zeros(m))), S.val(t), val.zeros(t, m))

# shifting by 32 empties a word
def shrn32(+v: U32) -> {U32.shrn(v, 32n) == 0 : U32}:
  match v:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# shifts right add up
def shrn.add(+v: U32, +a: Nat, +b: Nat) -> {U32.shrn(U32.shrn(v, a), b) == U32.shrn(v, Nat.add(b, a)) : U32}:
  match b:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(U32.shrn(v, a), j), U32.shrn(v, Nat.add(j, a)), shrn.add(v, a, j))

def bits.or(+k: Nat, +a: U32, +b: U32) -> {S.bitsn(k, U32.or(a, b)) == zor(S.bitsn(k, a), S.bitsn(k, b)) : List<&2, Bool>}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.trans(List<&2, Bool>, S.bitsn(k, U32{Word.or(32n, x, y)}), bt(k, 32n, Word.or(32n, x, y)), zor(S.bitsn(k, U32{x}), S.bitsn(k, U32{y})), G(k, Word.or(32n, x, y)),
        Equal.trans(List<&2, Bool>, bt(k, 32n, Word.or(32n, x, y)), zor(bt(k, 32n, x), bt(k, 32n, y)), zor(S.bitsn(k, U32{x}), S.bitsn(k, U32{y})), bt.or(k, 32n, x, y),
          Equal.trans(List<&2, Bool>, zor(bt(k, 32n, x), bt(k, 32n, y)), zor(S.bitsn(k, U32{x}), bt(k, 32n, y)), zor(S.bitsn(k, U32{x}), S.bitsn(k, U32{y})),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zor(l, bt(k, 32n, y)), bt(k, 32n, x), S.bitsn(k, U32{x}), Equal.sym(List<&2, Bool>, S.bitsn(k, U32{x}), bt(k, 32n, x), G(k, x))),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zor(S.bitsn(k, U32{x}), l), bt(k, 32n, y), S.bitsn(k, U32{y}), Equal.sym(List<&2, Bool>, S.bitsn(k, U32{y}), bt(k, 32n, y), G(k, y))))))

def bits.and(+k: Nat, +a: U32, +b: U32) -> {S.bitsn(k, U32.and(a, b)) == zand(S.bitsn(k, a), S.bitsn(k, b)) : List<&2, Bool>}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.trans(List<&2, Bool>, S.bitsn(k, U32{Word.and(32n, x, y)}), bt(k, 32n, Word.and(32n, x, y)), zand(S.bitsn(k, U32{x}), S.bitsn(k, U32{y})), G(k, Word.and(32n, x, y)),
        Equal.trans(List<&2, Bool>, bt(k, 32n, Word.and(32n, x, y)), zand(bt(k, 32n, x), bt(k, 32n, y)), zand(S.bitsn(k, U32{x}), S.bitsn(k, U32{y})), bt.and(k, 32n, x, y),
          Equal.trans(List<&2, Bool>, zand(bt(k, 32n, x), bt(k, 32n, y)), zand(S.bitsn(k, U32{x}), bt(k, 32n, y)), zand(S.bitsn(k, U32{x}), S.bitsn(k, U32{y})),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zand(l, bt(k, 32n, y)), bt(k, 32n, x), S.bitsn(k, U32{x}), Equal.sym(List<&2, Bool>, S.bitsn(k, U32{x}), bt(k, 32n, x), G(k, x))),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zand(S.bitsn(k, U32{x}), l), bt(k, 32n, y), S.bitsn(k, U32{y}), Equal.sym(List<&2, Bool>, S.bitsn(k, U32{y}), bt(k, 32n, y), G(k, y))))))

def hd(+l: List<&2, Bool>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{+x, +t}:
      x

def tl(+l: List<&2, Bool>) -> List<&2, Bool>:
  match l:
    case Nil{}:
      []
    case Con{+x, +t}:
      t

# words with the same bits are equal
def bt.inj(+n: Nat, +a: Word(n), +b: Word(n), +h: {bt(n, n, a) == bt(n, n, b) : List<&2, Bool>}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+m) WCon{+x, +s} WCon{+y, +t}:
      +ex = Equal.cong(List<&2, Bool>, Bool, l => hd(l), Con{x, bt(m, m, s)}, Con{y, bt(m, m, t)}, h)
      +et = bt.inj(m, s, t, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => tl(l), Con{x, bt(m, m, s)}, Con{y, bt(m, m, t)}, h))
      Equal.trans(Word(1n+m), WCon{x, s}, WCon{y, s}, WCon{y, t}, Equal.cong(Bool, Word(1n+m), z => WCon{z, s}, x, y, ex), Equal.cong(Word(m), Word(1n+m), z => WCon{y, z}, s, t, et))

def inj32(+a: U32, +b: U32, +h: {S.bitsn(32n, a) == S.bitsn(32n, b) : List<&2, Bool>}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +e = Equal.trans(List<&2, Bool>, bt(32n, 32n, x), S.bitsn(32n, U32{x}), bt(32n, 32n, y), Equal.sym(List<&2, Bool>, S.bitsn(32n, U32{x}), bt(32n, 32n, x), G(32n, x)), Equal.trans(List<&2, Bool>, S.bitsn(32n, U32{x}), S.bitsn(32n, U32{y}), bt(32n, 32n, y), h, G(32n, y)))
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, bt.inj(32n, x, y, e))

def pre(+k: Nat, +l: List<&2, Bool>) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+j):
      Con{hd(l), pre(j, tl(l))}

def suf(+k: Nat, +l: List<&2, Bool>) -> List<&2, Bool>:
  match k:
    case 0n:
      l
    case 1n+(+j):
      suf(j, tl(l))

def pre.app(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {pre(S.blen(a), S.app(a, b)) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, pre(S.blen(t), S.app(t, b)), t, pre.app(t, b))

def suf.app(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {suf(S.blen(a), S.app(a, b)) == b : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      suf.app(t, b)

# equal concatenations with equally long fronts have equal parts
def cancel.l(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>, +d: List<&2, Bool>, +hl: {S.blen(a) == S.blen(c) : Nat}, +h: {S.app(a, b) == S.app(c, d) : List<&2, Bool>}) -> {a == c : List<&2, Bool>}:
  +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => pre(S.blen(a), l), S.app(a, b), S.app(c, d), h)
  +e2 = Equal.cong(Nat, List<&2, Bool>, k => pre(k, S.app(c, d)), S.blen(a), S.blen(c), hl)
  Equal.trans(List<&2, Bool>, a, pre(S.blen(a), S.app(a, b)), c, Equal.sym(List<&2, Bool>, pre(S.blen(a), S.app(a, b)), a, pre.app(a, b)),
    Equal.trans(List<&2, Bool>, pre(S.blen(a), S.app(a, b)), pre(S.blen(a), S.app(c, d)), c, e1, Equal.trans(List<&2, Bool>, pre(S.blen(a), S.app(c, d)), pre(S.blen(c), S.app(c, d)), c, e2, pre.app(c, d))))

def cancel.r(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>, +d: List<&2, Bool>, +hl: {S.blen(a) == S.blen(c) : Nat}, +h: {S.app(a, b) == S.app(c, d) : List<&2, Bool>}) -> {b == d : List<&2, Bool>}:
  +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => suf(S.blen(a), l), S.app(a, b), S.app(c, d), h)
  +e2 = Equal.cong(Nat, List<&2, Bool>, k => suf(k, S.app(c, d)), S.blen(a), S.blen(c), hl)
  Equal.trans(List<&2, Bool>, b, suf(S.blen(a), S.app(a, b)), d, Equal.sym(List<&2, Bool>, suf(S.blen(a), S.app(a, b)), b, suf.app(a, b)),
    Equal.trans(List<&2, Bool>, suf(S.blen(a), S.app(a, b)), suf(S.blen(a), S.app(c, d)), d, e1, Equal.trans(List<&2, Bool>, suf(S.blen(a), S.app(c, d)), suf(S.blen(c), S.app(c, d)), d, e2, suf.app(c, d))))

def zeros.add(+a: Nat, +b: Nat) -> {S.app(S.zeros(a), S.zeros(b)) == S.zeros(Nat.add(a, b)) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, S.app(S.zeros(j), S.zeros(b)), S.zeros(Nat.add(j, b)), zeros.add(j, b))

# The refill
# ----------

# a word whose bits from c up are zero: its first c + m bits
def hi(+c: Nat, +m: Nat, +v: U32, +hz: {U32.shrn(v, c) == 0 : U32}) -> {S.bitsn(Nat.add(c, m), v) == S.app(S.bitsn(c, v), S.zeros(m)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(c, m), v), S.app(S.bitsn(c, v), S.bitsn(m, U32.shrn(v, c))), S.app(S.bitsn(c, v), S.zeros(m)), split(c, m, v),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(c, v), S.bitsn(m, U32.shrn(v, c))), S.app(S.bitsn(c, v), S.bitsn(m, 0)), S.app(S.bitsn(c, v), S.zeros(m)),
      Equal.cong(U32, List<&2, Bool>, z => S.app(S.bitsn(c, v), S.bitsn(m, z)), U32.shrn(v, c), 0, hz),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(c, v), l), S.bitsn(m, 0), S.zeros(m), bits0(m))))

# the refill's word, buf | B << c, as bits (c + 8 + r = 32)
def rf.all(+c: Nat, +r: Nat, +buf: U32, +b: U32, +hz: {U32.shrn(buf, c) == 0 : U32}, +hb: {U32.shrn(b, 8n) == 0 : U32}, +e: {Nat.add(c, Nat.add(8n, r)) == 32n : Nat}) -> {S.bitsn(Nat.add(c, Nat.add(8n, r)), U32.or(buf, U32.shln(b, c))) == S.app(S.bitsn(c, buf), S.app(S.bitsn(8n, b), S.zeros(r))) : List<&2, Bool>}:
  +L = Nat.add(8n, r)
  +X = S.bitsn(c, buf)
  +Y = S.app(S.bitsn(8n, b), S.zeros(r))
  +h33 = Equal.trans(Bool, Nat.is_lt(Nat.add(c, L), 33n), Nat.is_lt(32n, 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), Nat.add(c, L), 32n, e), {==})
  +eb = Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(c, L), U32.shln(b, c)), S.app(S.zeros(c), S.bitsn(L, b)), S.app(S.zeros(c), Y), shln.bits(c, L, b, h33),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.zeros(c), l), S.bitsn(L, b), Y, hi(8n, r, b, hb)))
  +ea = hi(c, L, buf, hz)
  +lx = bits.len(c, buf)
  +ly = Equal.trans(Nat, S.blen(Y), Nat.add(S.blen(S.bitsn(8n, b)), S.blen(S.zeros(r))), L, app.len(S.bitsn(8n, b), S.zeros(r)),
    Equal.trans(Nat, Nat.add(S.blen(S.bitsn(8n, b)), S.blen(S.zeros(r))), Nat.add(8n, S.blen(S.zeros(r))), L, Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(S.zeros(r))), S.blen(S.bitsn(8n, b)), 8n, bits.len(8n, b)), Equal.cong(Nat, Nat, z => Nat.add(8n, z), S.blen(S.zeros(r)), r, zeros.len(r))))
  +ez = Equal.trans(List<&2, Bool>, zor(S.app(X, S.zeros(L)), S.app(S.zeros(c), Y)), zor(S.app(X, S.zeros(S.blen(Y))), S.app(S.zeros(c), Y)), S.app(X, Y),
    Equal.cong(Nat, List<&2, Bool>, k => zor(S.app(X, S.zeros(k)), S.app(S.zeros(c), Y)), L, S.blen(Y), Equal.sym(Nat, S.blen(Y), L, ly)),
    Equal.trans(List<&2, Bool>, zor(S.app(X, S.zeros(S.blen(Y))), S.app(S.zeros(c), Y)), zor(S.app(X, S.zeros(S.blen(Y))), S.app(S.zeros(S.blen(X)), Y)), S.app(X, Y),
      Equal.cong(Nat, List<&2, Bool>, k => zor(S.app(X, S.zeros(S.blen(Y))), S.app(S.zeros(k), Y)), c, S.blen(X), Equal.sym(Nat, S.blen(X), c, lx)),
      zor.app(X, Y)))
  Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(c, L), U32.or(buf, U32.shln(b, c))), zor(S.bitsn(Nat.add(c, L), buf), S.bitsn(Nat.add(c, L), U32.shln(b, c))), S.app(X, Y), bits.or(Nat.add(c, L), buf, U32.shln(b, c)),
    Equal.trans(List<&2, Bool>, zor(S.bitsn(Nat.add(c, L), buf), S.bitsn(Nat.add(c, L), U32.shln(b, c))), zor(S.app(X, S.zeros(L)), S.app(S.zeros(c), Y)), S.app(X, Y),
      Equal.trans(List<&2, Bool>, zor(S.bitsn(Nat.add(c, L), buf), S.bitsn(Nat.add(c, L), U32.shln(b, c))), zor(S.app(X, S.zeros(L)), S.bitsn(Nat.add(c, L), U32.shln(b, c))), zor(S.app(X, S.zeros(L)), S.app(S.zeros(c), Y)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zor(l, S.bitsn(Nat.add(c, L), U32.shln(b, c))), S.bitsn(Nat.add(c, L), buf), S.app(X, S.zeros(L)), ea),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zor(S.app(X, S.zeros(L)), l), S.bitsn(Nat.add(c, L), U32.shln(b, c)), S.app(S.zeros(c), Y), eb)),
      ez))

def rf.parts(+c: Nat, +r: Nat, +buf: U32, +b: U32, +hz: {U32.shrn(buf, c) == 0 : U32}, +hb: {U32.shrn(b, 8n) == 0 : U32}, +e: {Nat.add(c, Nat.add(8n, r)) == 32n : Nat}) -> {S.app(S.bitsn(Nat.add(c, 8n), U32.or(buf, U32.shln(b, c))), S.bitsn(r, U32.shrn(U32.or(buf, U32.shln(b, c)), Nat.add(c, 8n)))) == S.app(S.app(S.bitsn(c, buf), S.bitsn(8n, b)), S.zeros(r)) : List<&2, Bool>}:
  +w = U32.or(buf, U32.shln(b, c))
  +X = S.bitsn(c, buf)
  +B = S.bitsn(8n, b)
  +ea = Arr.C4.Nat.add_assoc(c, 8n, r)
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(Nat.add(c, 8n), w), S.bitsn(r, U32.shrn(w, Nat.add(c, 8n)))), S.bitsn(Nat.add(Nat.add(c, 8n), r), w), S.app(S.app(X, B), S.zeros(r)),
    Equal.sym(List<&2, Bool>, S.bitsn(Nat.add(Nat.add(c, 8n), r), w), S.app(S.bitsn(Nat.add(c, 8n), w), S.bitsn(r, U32.shrn(w, Nat.add(c, 8n)))), split(Nat.add(c, 8n), r, w)),
    Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(Nat.add(c, 8n), r), w), S.bitsn(Nat.add(c, Nat.add(8n, r)), w), S.app(S.app(X, B), S.zeros(r)),
      Equal.cong(Nat, List<&2, Bool>, k => S.bitsn(k, w), Nat.add(Nat.add(c, 8n), r), Nat.add(c, Nat.add(8n, r)), ea),
      Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(c, Nat.add(8n, r)), w), S.app(X, S.app(B, S.zeros(r))), S.app(S.app(X, B), S.zeros(r)), rf.all(c, r, buf, b, hz, hb, e),
        Equal.sym(List<&2, Bool>, S.app(S.app(X, B), S.zeros(r)), S.app(X, S.app(B, S.zeros(r))), app.assoc(X, B, S.zeros(r))))))

def rf.len(+c: Nat, +buf: U32, +b: U32, +w: U32) -> {S.blen(S.bitsn(Nat.add(c, 8n), w)) == S.blen(S.app(S.bitsn(c, buf), S.bitsn(8n, b))) : Nat}:
  Equal.trans(Nat, S.blen(S.bitsn(Nat.add(c, 8n), w)), Nat.add(c, 8n), S.blen(S.app(S.bitsn(c, buf), S.bitsn(8n, b))), bits.len(Nat.add(c, 8n), w),
    Equal.sym(Nat, S.blen(S.app(S.bitsn(c, buf), S.bitsn(8n, b))), Nat.add(c, 8n),
      Equal.trans(Nat, S.blen(S.app(S.bitsn(c, buf), S.bitsn(8n, b))), Nat.add(S.blen(S.bitsn(c, buf)), S.blen(S.bitsn(8n, b))), Nat.add(c, 8n), app.len(S.bitsn(c, buf), S.bitsn(8n, b)),
        Equal.trans(Nat, Nat.add(S.blen(S.bitsn(c, buf)), S.blen(S.bitsn(8n, b))), Nat.add(c, S.blen(S.bitsn(8n, b))), Nat.add(c, 8n),
          Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(S.bitsn(8n, b))), S.blen(S.bitsn(c, buf)), c, bits.len(c, buf)),
          Equal.cong(Nat, Nat, z => Nat.add(c, z), S.blen(S.bitsn(8n, b)), 8n, bits.len(8n, b))))))

# the refill: buf | B << c holds buf's c bits, then B's 8
def rf.bits(+c: Nat, +r: Nat, +buf: U32, +b: U32, +hz: {U32.shrn(buf, c) == 0 : U32}, +hb: {U32.shrn(b, 8n) == 0 : U32}, +e: {Nat.add(c, Nat.add(8n, r)) == 32n : Nat}) -> {S.bitsn(Nat.add(c, 8n), U32.or(buf, U32.shln(b, c))) == S.app(S.bitsn(c, buf), S.bitsn(8n, b)) : List<&2, Bool>}:
  +w = U32.or(buf, U32.shln(b, c))
  cancel.l(S.bitsn(Nat.add(c, 8n), w), S.bitsn(r, U32.shrn(w, Nat.add(c, 8n))), S.app(S.bitsn(c, buf), S.bitsn(8n, b)), S.zeros(r), rf.len(c, buf, b, w), rf.parts(c, r, buf, b, hz, hb, e))

# and keeps the bits from c + 8 up zero
def rf.hz(+c: Nat, +r: Nat, +buf: U32, +b: U32, +hz: {U32.shrn(buf, c) == 0 : U32}, +hb: {U32.shrn(b, 8n) == 0 : U32}, +e: {Nat.add(c, Nat.add(8n, r)) == 32n : Nat}) -> {U32.shrn(U32.or(buf, U32.shln(b, c)), Nat.add(c, 8n)) == 0 : U32}:
  +w = U32.or(buf, U32.shln(b, c))
  +c8 = Nat.add(c, 8n)
  +y = U32.shrn(w, c8)
  +ry = cancel.r(S.bitsn(c8, w), S.bitsn(r, y), S.app(S.bitsn(c, buf), S.bitsn(8n, b)), S.zeros(r), rf.len(c, buf, b, w), rf.parts(c, r, buf, b, hz, hb, e))
  +E2 = Equal.trans(Nat, Nat.add(r, c8), Nat.add(c8, r), 32n, Arr.C4.Nat.add_comm(r, c8), Equal.trans(Nat, Nat.add(c8, r), Nat.add(c, Nat.add(8n, r)), 32n, Arr.C4.Nat.add_assoc(c, 8n, r), e))
  +sy = Equal.trans(U32, U32.shrn(y, r), U32.shrn(w, Nat.add(r, c8)), 0, shrn.add(w, c8, r),
    Equal.trans(U32, U32.shrn(w, Nat.add(r, c8)), U32.shrn(w, 32n), 0, Equal.cong(Nat, U32, k => U32.shrn(w, k), Nat.add(r, c8), 32n, E2), shrn32(w)))
  +by = Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(r, c8), y), S.app(S.bitsn(r, y), S.bitsn(c8, U32.shrn(y, r))), S.bitsn(Nat.add(r, c8), 0), split(r, c8, y),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(r, y), S.bitsn(c8, U32.shrn(y, r))), S.app(S.zeros(r), S.bitsn(c8, U32.shrn(y, r))), S.bitsn(Nat.add(r, c8), 0),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(c8, U32.shrn(y, r))), S.bitsn(r, y), S.zeros(r), ry),
      Equal.trans(List<&2, Bool>, S.app(S.zeros(r), S.bitsn(c8, U32.shrn(y, r))), S.app(S.zeros(r), S.bitsn(c8, 0)), S.bitsn(Nat.add(r, c8), 0),
        Equal.cong(U32, List<&2, Bool>, z => S.app(S.zeros(r), S.bitsn(c8, z)), U32.shrn(y, r), 0, sy),
        Equal.trans(List<&2, Bool>, S.app(S.zeros(r), S.bitsn(c8, 0)), S.app(S.zeros(r), S.zeros(c8)), S.bitsn(Nat.add(r, c8), 0),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.zeros(r), l), S.bitsn(c8, 0), S.zeros(c8), bits0(c8)),
          Equal.trans(List<&2, Bool>, S.app(S.zeros(r), S.zeros(c8)), S.zeros(Nat.add(r, c8)), S.bitsn(Nat.add(r, c8), 0), zeros.add(r, c8), Equal.sym(List<&2, Bool>, S.bitsn(Nat.add(r, c8), 0), S.zeros(Nat.add(r, c8)), bits0(Nat.add(r, c8))))))))
  +b32 = Equal.trans(List<&2, Bool>, S.bitsn(32n, y), S.bitsn(Nat.add(r, c8), y), S.bitsn(32n, 0),
    Equal.cong(Nat, List<&2, Bool>, k => S.bitsn(k, y), 32n, Nat.add(r, c8), Equal.sym(Nat, Nat.add(r, c8), 32n, E2)),
    Equal.trans(List<&2, Bool>, S.bitsn(Nat.add(r, c8), y), S.bitsn(Nat.add(r, c8), 0), S.bitsn(32n, 0), by, Equal.cong(Nat, List<&2, Bool>, k => S.bitsn(k, 0), Nat.add(r, c8), 32n, E2)))
  inj32(y, 0, b32)

def npred(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      p

# and of two concatenations, piece by piece
def zand.app(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>, +e: List<&2, Bool>, +h: {S.blen(a) == S.blen(c) : Nat}) -> {zand(S.app(a, b), S.app(c, e)) == S.app(zand(a, c), zand(b, e)) : List<&2, Bool>}:
  match a c:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +t}:
      Arr.C1.Bool.clash.tf({zand(S.app([], b), S.app(Con{y, t}, e)) == S.app(zand([], Con{y, t}), zand(b, e)) : List<&2, Bool>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+S.blen(t), h))
    case Con{+x, +s} Nil{}:
      Arr.C1.Bool.clash.tf({zand(S.app(Con{x, s}, b), S.app([], e)) == S.app(zand(Con{x, s}, []), zand(b, e)) : List<&2, Bool>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+S.blen(s), Equal.sym(Nat, 1n+S.blen(s), 0n, h)))
    case Con{+x, +s} Con{+y, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Bool.and(x, y), l}, zand(S.app(s, b), S.app(t, e)), S.app(zand(s, t), zand(b, e)), zand.app(s, b, t, e, Equal.cong(Nat, Nat, z => npred(z), 1n+S.blen(s), 1n+S.blen(t), h)))

def zand.ones1(+ys: List<&2, Bool>) -> {zand(ys, ones(S.blen(ys))) == ys : List<&2, Bool>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.trans(List<&2, Bool>, Con{Bool.and(y, True{}), zand(t, ones(S.blen(t)))}, Con{y, zand(t, ones(S.blen(t)))}, Con{y, t},
        Equal.cong(Bool, List<&2, Bool>, b => Con{b, zand(t, ones(S.blen(t)))}, Bool.and(y, True{}), y, and.t(y)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{y, l}, zand(t, ones(S.blen(t))), t, zand.ones1(t)))
