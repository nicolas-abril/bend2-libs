# Proofs of LAWS.bend. A U64 is two base-2^32 digits: proof/word.bend gives
# each U32 add or sub as its digit plus or minus 2^32 times its carry (A32,
# S32), proof/word.bend's ALGADD/ALGSUB put the two digits together, and
# proof/nat.bend's G and SB (for k = 64) show that the U64 carry (sum below
# x) and borrow (x below y) are the 2^64 multiples. Comparison is LEX (two
# digits compare as the high ones, then the low ones). Nothing builds 2^32
# or 2^64: every lemma is over a symbolic k, taken at 32 or 64 last.
import Base
import ./LAWS.bend as Laws
import ./u64.bend as U64
import ./proof/nat.bend as Nx
import ./proof/word.bend as Wx
import ../proof-kit/array.bend as Arr
import ../proof-kit/nat.bend as Nt

# Values
# ------

# below 2^64 (written B: the closed 2^64 is never compared)
def VALg(x: U64.U64, +B: Nat, +eB: {U64.up(32n, U64.up(32n, 1n)) == B : Nat}) -> {Nat.is_lt(U64.to_nat(x), B) == True{} : Bool}:
  match x:
    case U64.U64{+h, +l}:
      +b = Nx.LT2(32n, U32.to_nat(h), U32.to_nat(l), U64.up(32n, 1n), Wx.uval(l), Wx.uval(h))
      Equal.trans(Bool, Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), B), Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), U64.up(32n, U64.up(32n, 1n))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), z), B, U64.up(32n, U64.up(32n, 1n)), Equal.sym(Nat, U64.up(32n, U64.up(32n, 1n)), B, eB)),
        b)

def VAL(+x: U64.U64) -> {Nat.is_lt(U64.to_nat(x), U64.up(64n, 1n)) == True{} : Bool}:
  VALg(x, U64.up(64n, 1n), Nx.e64(1n))

def Laws.val(x):
  VAL(x)

def Laws.split(x):
  match x:
    case U64.U64{h, l}:
      {==}

def Laws.zero():
  {==}

def Laws.from_u32(v):
  {==}

# Comparison
# ----------

def CMP(x: U64.U64, y: U64.U64) -> {U64.cmp(x, y) == Nat.cmp(U64.to_nat(x), U64.to_nat(y)) : Cmp}:
  match x y:
    case U64.U64{+xh, +xl} U64.U64{+yh, +yl}:
      +lx = Nx.LEX(32n, U32.to_nat(xh), U32.to_nat(yh), U32.to_nat(xl), U32.to_nat(yl), Wx.uval(xl), Wx.uval(yl))
      Equal.trans(Cmp, U64.lex(U32.cmp(xh, yh), U32.cmp(xl, yl)), U64.lex(Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), U32.cmp(xl, yl)), Nat.cmp(Nat.add(U64.up(32n, U32.to_nat(xh)), U32.to_nat(xl)), Nat.add(U64.up(32n, U32.to_nat(yh)), U32.to_nat(yl))),
        Equal.cong(Cmp, Cmp, z => U64.lex(z, U32.cmp(xl, yl)), U32.cmp(xh, yh), Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), U32.cmp(xh, yh), Arr.BP.U.cmp(xh, yh))),
        Equal.trans(Cmp, U64.lex(Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), U32.cmp(xl, yl)), U64.lex(Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), Nat.cmp(U32.to_nat(xl), U32.to_nat(yl))), Nat.cmp(Nat.add(U64.up(32n, U32.to_nat(xh)), U32.to_nat(xl)), Nat.add(U64.up(32n, U32.to_nat(yh)), U32.to_nat(yl))),
          Equal.cong(Cmp, Cmp, z => U64.lex(Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), z), U32.cmp(xl, yl), Nat.cmp(U32.to_nat(xl), U32.to_nat(yl)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(xl), U32.to_nat(yl)), U32.cmp(xl, yl), Arr.BP.U.cmp(xl, yl))),
          Equal.sym(Cmp, Nat.cmp(Nat.add(U64.up(32n, U32.to_nat(xh)), U32.to_nat(xl)), Nat.add(U64.up(32n, U32.to_nat(yh)), U32.to_nat(yl))), U64.lex(Nat.cmp(U32.to_nat(xh), U32.to_nat(yh)), Nat.cmp(U32.to_nat(xl), U32.to_nat(yl))), lx)))

def Laws.cmp(x, y):
  CMP(x, y)

def LT(+x: U64.U64, +y: U64.U64) -> {U64.lt(x, y) == Nat.is_lt(U64.to_nat(x), U64.to_nat(y)) : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U64.cmp(x, y), Nat.cmp(U64.to_nat(x), U64.to_nat(y)), CMP(x, y))

def Laws.lt(x, y):
  LT(x, y)

def Laws.le(x, y):
  Equal.cong(Cmp, Bool, z => Cmp.is_le(z), U64.cmp(x, y), Nat.cmp(U64.to_nat(x), U64.to_nat(y)), CMP(x, y))

def Laws.eq(x, y):
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U64.cmp(x, y), Nat.cmp(U64.to_nat(x), U64.to_nat(y)), CMP(x, y))

def Laws.is_zero(x):
  match x:
    case U64.U64{+h, +l}:
      Equal.trans(Bool, Bool.and(U32.is_zero(h), U32.is_zero(l)), Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Nat.is_eq(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), 0n),
        Equal.sym(Bool, Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Bool.and(Cmp.is_eq(U32.cmp(h, 0)), Cmp.is_eq(U32.cmp(l, 0))), Nx.LEXEQ(U32.cmp(h, 0), U32.cmp(l, 0))),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U64.cmp(U64.U64{h, l}, U64.zero()), Nat.cmp(U64.to_nat(U64.U64{h, l}), U64.to_nat(U64.zero())), CMP(U64.U64{h, l}, U64.zero())))

def INJ(x: U64.U64, y: U64.U64, h: {U64.to_nat(x) == U64.to_nat(y) : Nat}) -> {x == y : U64.U64}:
  match x y:
    case U64.U64{+xh, +xl} U64.U64{+yh, +yl}:
      +c = Equal.trans(Cmp, U64.cmp(U64.U64{xh, xl}, U64.U64{yh, yl}), Nat.cmp(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl})), EQ{}, CMP(U64.U64{xh, xl}, U64.U64{yh, yl}),
        Equal.trans(Cmp, Nat.cmp(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl})), Nat.cmp(U64.to_nat(U64.U64{yh, yl}), U64.to_nat(U64.U64{yh, yl})), EQ{},
          Equal.cong(Nat, Cmp, z => Nat.cmp(z, U64.to_nat(U64.U64{yh, yl})), U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl}), h), Nt.ncmp(U64.to_nat(U64.U64{yh, yl}))))
      +eh = Nt.ueq(xh, yh, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(xh, yh), EQ{}, Nx.lexE1(U32.cmp(xh, yh), U32.cmp(xl, yl), c)))
      +el = Nt.ueq(xl, yl, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(xl, yl), EQ{}, Nx.lexE2(U32.cmp(xh, yh), U32.cmp(xl, yl), c)))
      Equal.trans(U64.U64, U64.U64{xh, xl}, U64.U64{yh, xl}, U64.U64{yh, yl},
        Equal.cong(U32, U64.U64, z => U64.U64{z, xl}, xh, yh, eh),
        Equal.cong(U32, U64.U64, z => U64.U64{yh, z}, xl, yl, el))

def Laws.inj(x, y, h):
  INJ(x, y, h)

# is_u32, low, clamp
# ------------------

def ISU32g(x: U64.U64, +B: Nat, +eB: {U64.up(32n, 1n) == B : Nat}) -> {U64.is_u32(x) == Nat.is_lt(U64.to_nat(x), B) : Bool}:
  match x:
    case U64.U64{+h, +l}:
      Equal.trans(Bool, Cmp.is_eq(U32.cmp(h, 0)), Cmp.is_eq(Nat.cmp(U32.to_nat(h), 0n)), Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), B),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(h, 0), Nat.cmp(U32.to_nat(h), 0n), Equal.sym(Cmp, Nat.cmp(U32.to_nat(h), U32.to_nat(0)), U32.cmp(h, 0), Arr.BP.U.cmp(h, 0))),
        Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(h), 0n)), Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), U64.up(32n, 1n)), Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), B),
          Nx.ISUk(32n, U32.to_nat(h), U32.to_nat(l), Wx.uval(l)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), z), U64.up(32n, 1n), B, eB)))

def ISU32(+x: U64.U64) -> {U64.is_u32(x) == Nat.is_lt(U64.to_nat(x), U64.up(32n, 1n)) : Bool}:
  ISU32g(x, U64.up(32n, 1n), Nx.rflN(U64.up(32n, 1n)))

def Laws.is_u32(x):
  ISU32(x)

def Laws.low(x, h):
  match x:
    case U64.U64{+hi, +lo}:
      Equal.sym(Nat, Nat.add(U64.up(32n, U32.to_nat(hi)), U32.to_nat(lo)), U32.to_nat(lo),
        Equal.cong(U32, Nat, z => Nat.add(U64.up(32n, U32.to_nat(z)), U32.to_nat(lo)), hi, 0, Nt.ueq(hi, 0, h)))

def UMINc(+a: U32, +b: U32, c: Bool, +hc: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == c : Bool}) -> {U32.to_nat(Bool.pick(U32, c, a, b)) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match c:
    case True{}:
      Equal.sym(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a), Nx.NMIN1(U32.to_nat(a), U32.to_nat(b), hc))
    case False{}:
      Equal.sym(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(b), Nx.NMIN2(U32.to_nat(a), U32.to_nat(b), hc))

def UMIN(a: U32, b: U32) -> {U32.to_nat(U32.min(a, b)) == Nat.min(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.trans(Nat, U32.to_nat(Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y})), U32.to_nat(Bool.pick(U32, Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), U32{x}, U32{y})), Nat.min(U32.to_nat(U32{x}), U32.to_nat(U32{y})),
        Equal.cong(Bool, Nat, z => U32.to_nat(Bool.pick(U32, z, U32{x}, U32{y})), U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), Arr.AR.u32.lt(U32{x}, U32{y})),
        UMINc(U32{x}, U32{y}, Nat.is_lt(U32.to_nat(U32{x}), U32.to_nat(U32{y})), {==}))

def CLf(H: Nat, +L: Nat, +R: Nat, hH: {Cmp.is_eq(Nat.cmp(H, 0n)) == False{} : Bool}, +hR: {Nat.is_lt(R, U64.up(32n, 1n)) == True{} : Bool}) -> {R == Nat.min(Nat.add(U64.up(32n, H), L), R) : Nat}:
  match H:
    case 0n:
      Arr.C1.Bool.clash.tf({R == Nat.min(Nat.add(U64.up(32n, 0n), L), R) : Nat}, hH)
    case 1n+(+p):
      +lt = Nt.lt.le(U64.up(32n, 1n), R, Nat.add(U64.up(32n, 1n+p), L), hR, Nx.ge1(32n, p, L))
      Equal.sym(Nat, Nat.min(Nat.add(U64.up(32n, 1n+p), L), R), R, Nx.NMIN2(Nat.add(U64.up(32n, 1n+p), L), R, Arr.V.Lt.asym(R, Nat.add(U64.up(32n, 1n+p), L), lt)))

def CLz(+h: U32, +l: U32, +room: U32, z: Bool, +hz: {U32.is_zero(h) == z : Bool}) -> {U32.to_nat(Bool.pick(U32, z, U32.min(l, room), room)) == Nat.min(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), U32.to_nat(room)) : Nat}:
  match z:
    case True{}:
      Equal.trans(Nat, U32.to_nat(U32.min(l, room)), Nat.min(U32.to_nat(l), U32.to_nat(room)), Nat.min(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), U32.to_nat(room)),
        UMIN(l, room),
        Equal.sym(Nat, Nat.min(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), U32.to_nat(room)), Nat.min(U32.to_nat(l), U32.to_nat(room)),
          Equal.cong(U32, Nat, w => Nat.min(Nat.add(U64.up(32n, U32.to_nat(w)), U32.to_nat(l)), U32.to_nat(room)), h, 0, Nt.ueq(h, 0, hz))))
    case False{}:
      +hH = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(h), 0n)), Cmp.is_eq(U32.cmp(h, 0)), False{},
        Equal.cong(Cmp, Bool, w => Cmp.is_eq(w), Nat.cmp(U32.to_nat(h), 0n), U32.cmp(h, 0), Arr.BP.U.cmp(h, 0)), hz)
      CLf(U32.to_nat(h), U32.to_nat(l), U32.to_nat(room), hH, Wx.uval(room))

def Laws.clamp(x, room):
  match x:
    case U64.U64{+h, +l}:
      CLz(h, l, room, U32.is_zero(h), {==})
