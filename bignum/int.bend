# gralha-bignum integers: a sign and a natural magnitude (nat.bend).
#
# Zero is never negative. Operations consume their operands, as nat.bend's
# do; divisions round toward zero (tdiv, like C and GMP's mpz_tdiv_qr) or
# toward minus infinity (fdiv, like Python's // and %).
import Base
import ./nat.bend as N
import ./dec.bend as D

type Int is Type:
  Int{neg: Bool, m: N.Big}

def mk.z(neg: Bool, m: N.Big, z: Bool) -> Int:
  match z:
    case True{}:
      Int{False{}, m}
    case False{}:
      Int{neg, m}

def mk.at(neg: Bool, r: N.Big & Bool) -> Int:
  (m, z) = r
  mk.z(neg, m, z)

# the integer of sign neg (True for negative) and magnitude m
def mk(neg: Bool, m: N.Big) -> Int:
  mk.at(neg, N.is_zero(m))

def from_nat(m: N.Big) -> Int:
  Int{False{}, m}

def from_u32(+v: U32) -> Int:
  Int{False{}, N.from_u32(v)}

def zero() -> Int:
  Int{False{}, N.zero()}

def neg(x: Int) -> Int:
  Int{s, m} = x
  mk(Bool.not(s), m)

def abs(x: Int) -> N.Big:
  Int{s, m} = x
  m

# whether x is negative, x handed back
def is_neg(x: Int) -> Int & Bool:
  Int{+s, m} = x
  (Int{s, m}, s)

def clone.at(+s: Bool, r: N.Big & N.Big) -> Int & Int:
  (a, b) = r
  (Int{s, a}, Int{s, b})

def clone(x: Int) -> Int & Int:
  Int{+s, m} = x
  clone.at(s, N.clone(m))

def add.diff(+sa: Bool, +sb: Bool, r: N.Big & Bool) -> Int:
  (d, +ylarger) = r
  mk(Bool.or(Bool.and(ylarger, sb), Bool.and(Bool.not(ylarger), sa)), d)

def add.signs(sa: Bool, a: N.Big, sb: Bool, b: N.Big, same: Bool) -> Int:
  match same:
    case True{}:
      mk(sa, N.add(a, b))
    case False{}:
      add.diff(sa, sb, N.diff(a, b))

def same(+a: Bool, +b: Bool) -> Bool:
  Bool.not(Bool.xor(a, b))

def add(x: Int, y: Int) -> Int:
  Int{+sa, a} = x
  Int{+sb, b} = y
  add.signs(sa, a, sb, b, same(sa, sb))

def sub(x: Int, y: Int) -> Int:
  add(x, neg(y))

def mul(x: Int, y: Int) -> Int:
  Int{+sa, a} = x
  Int{+sb, b} = y
  mk(Bool.xor(sa, sb), N.mul(a, b))

def mul_u32(x: Int, +k: U32) -> Int:
  Int{s, a} = x
  mk(s, N.mul_u32(a, k))

def cmp.flip(sa: Bool, o: Cmp) -> Cmp:
  match sa o:
    case True{} LT{}:
      GT{}
    case True{} GT{}:
      LT{}
    case _ o2:
      o2

def cmp.mag(sa: Bool, r: (N.Big & N.Big) & Cmp) -> Cmp:
  (p, o) = r
  cmp.flip(sa, o)

def cmp.signs(a: N.Big, b: N.Big, sa: Bool, sb: Bool) -> Cmp:
  match sa sb:
    case True{} False{}:
      LT{}
    case False{} True{}:
      GT{}
    case s _:
      cmp.mag(s, N.cmp(a, b))

def cmp(x: Int, y: Int) -> Cmp:
  Int{sa, a} = x
  Int{sb, b} = y
  cmp.signs(a, b, sa, sb)

# Division
# --------

def tdiv.at(+sa: Bool, +sb: Bool, r: N.Big & N.Big) -> Int & Int:
  (q, r2) = r
  (mk(Bool.xor(sa, sb), q), mk(sa, r2))

# x / y rounded toward zero, and x - y (x / y), which has x's sign; y not 0
def tdiv(x: Int, y: Int) -> Int & Int:
  Int{+sa, a} = x
  Int{+sb, b} = y
  tdiv.at(sa, sb, N.divmod(a, b))

def fdiv.off(+sa: Bool, +sb: Bool, q: N.Big, r: N.Big, b: N.Big, same: Bool) -> Int & Int:
  match same:
    case True{}:
      (Int{False{}, q}, mk(sa, r))
    case False{}:
      (mk(True{}, N.add_u32(q, 1)), mk(sb, N.sub(b, r)))

def fdiv.z(+sa: Bool, +sb: Bool, q: N.Big, r2: N.Big, b: N.Big, z: Bool) -> Int & Int:
  match z:
    case True{}:
      (mk(Bool.xor(sa, sb), q), Int{False{}, r2})
    case False{}:
      fdiv.off(sa, sb, q, r2, b, same(sa, sb))

def fdiv.fix(+sa: Bool, +sb: Bool, q: N.Big, r: N.Big & Bool, b: N.Big) -> Int & Int:
  (r2, z) = r
  fdiv.z(sa, sb, q, r2, b, z)

def fdiv.at(+sa: Bool, +sb: Bool, r: N.DivMod) -> Int & Int:
  N.DivMod{q, r2, b} = r
  fdiv.fix(sa, sb, q, N.is_zero(r2), b)

# x / y rounded toward minus infinity, and x - y (x / y), which has y's sign
# (or is 0); y not 0
def fdiv(x: Int, y: Int) -> Int & Int:
  Int{+sa, a} = x
  Int{+sb, b} = y
  fdiv.at(sa, sb, N.divmod_by(a, b))

# Text
# ----

def show(x: Int) -> String:
  match x:
    case Int{True{}, m}:
      "-" ++ D.show(m)
    case Int{False{}, m}:
      D.show(m)

def read.neg(m: Maybe<N.Big>) -> Maybe<Int>:
  match m:
    case Some{v}:
      Some{mk(True{}, v)}
    case None{}:
      None{}

def read.pos(m: Maybe<N.Big>) -> Maybe<Int>:
  match m:
    case Some{v}:
      Some{Int{False{}, v}}
    case None{}:
      None{}

# the integer that s spells in decimal: digits after an optional "-"
def read(+s: String) -> Maybe<Int>:
  match s:
    case SCon{Chr{45}, t}:
      read.neg(D.read(t))
    case r:
      read.pos(D.read(r))

# Multiples of a natural
# ----------------------

def am.pos(r: N.Big & N.Big) -> Int & N.Big:
  (a, x) = r
  (Int{False{}, a}, x)

def am.neg(r: N.SubS) -> Int & N.Big:
  N.SubS{d, x, +f} = r
  (mk(Bool.not(f), d), x)

# r + x k, x handed back (mpz_addmul_ui)
def addmul_u32(r: Int, x: N.Big, +k: U32) -> Int & N.Big:
  match r:
    case Int{False{}, a}:
      am.pos(N.addmul_u32(a, x, k))
    case Int{True{}, a}:
      am.neg(N.submul_s(a, x, k))

def sm.pos(r: N.SubS) -> Int & N.Big:
  N.SubS{d, x, +f} = r
  (mk(f, d), x)

def sm.neg(r: N.Big & N.Big) -> Int & N.Big:
  (a, x) = r
  (mk(True{}, a), x)

# r - x k, x handed back (mpz_submul_ui)
def submul_u32(r: Int, x: N.Big, +k: U32) -> Int & N.Big:
  match r:
    case Int{False{}, a}:
      sm.pos(N.submul_s(a, x, k))
    case Int{True{}, a}:
      sm.neg(N.addmul_u32(a, x, k))

def tdiv_n.at(+s: Bool, r: N.DivMod) -> Int & N.Big:
  N.DivMod{q, r2, y} = r
  (mk(s, q), y)

# x / y rounded toward zero, y a natural handed back (mpz_tdiv_q)
def tdiv_n(x: Int, y: N.Big) -> Int & N.Big:
  Int{+s, a} = x
  tdiv_n.at(s, N.divmod_by(a, y))
