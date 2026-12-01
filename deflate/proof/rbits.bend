# U32 bit lists: spec's bitsn(k, v) against the word's own bits, and the
# shapes the bit reader and writer build (or with a shifted byte, shifts,
# masks). Generic in the counts; nothing big is instantiated.
import Base
import ./spec.bend as S
import ./bits.bend as Bits
import ./array.bend as Arr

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
