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

# Addition
# --------

def ADDC(x: U64.U64, y: U64.U64) -> {Nat.add(U64.to_nat(U64.add(x, y)), U64.up(64n, U64.bit(U64.carry(x, y)))) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}:
  match x y:
    case U64.U64{+xh, +xl} U64.U64{+yh, +yl}:
      +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl)))), U64.up(32n, U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))))), Nat.add(U32.to_nat(U32.add(xh, yh)), U32.to_nat(Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl)))), Nat.add(U32.to_nat(U32.add(xh, yh)), U64.bit(U32.is_lt(U32.add(xl, yl), xl))),
        Wx.A32(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.add(xh, yh)), z), U32.to_nat(Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U64.bit(U32.is_lt(U32.add(xl, yl), xl)), Wx.tob(U32.is_lt(U32.add(xl, yl), xl))))
      +alg = Wx.ALGADD(32n, U32.to_nat(xh), U32.to_nat(xl), U32.to_nat(yh), U32.to_nat(yl), U32.to_nat(U32.add(xl, yl)), U64.bit(U32.is_lt(U32.add(xl, yl), xl)), U32.to_nat(U32.add(xh, yh)), U64.bit(U32.is_lt(U32.add(xh, yh), xh)), U32.to_nat(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl)))), U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), Wx.A32(xl, yl), Wx.A32(xh, yh), e2)
      +E = Equal.trans(Nat, Nat.add(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.up(64n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh))))), Nat.add(Nat.add(U64.up(32n, U32.to_nat(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))))), U32.to_nat(U32.add(xl, yl))), U64.up(32n, U64.up(32n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh)))))), Nat.add(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl})),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U64.up(32n, U32.to_nat(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))))), U32.to_nat(U32.add(xl, yl))), z), U64.up(64n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh)))), U64.up(32n, U64.up(32n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh))))), Equal.sym(Nat, U64.up(32n, U64.up(32n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh))))), U64.up(64n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh)))), Nx.e64(Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh)))))),
        alg)
      +g = Nx.G(64n, U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl}), U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh))), VAL(U64.U64{xh, xl}), VAL(U64.U64{yh, yl}), E)
      +eb = Equal.trans(Nat, U64.up(64n, U64.bit(U64.carry(U64.U64{xh, xl}, U64.U64{yh, yl}))), U64.up(64n, U64.bit(Nat.is_lt(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.to_nat(U64.U64{xh, xl})))), U64.up(64n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh)))),
        Equal.cong(Bool, Nat, z => U64.up(64n, U64.bit(z)), U64.carry(U64.U64{xh, xl}, U64.U64{yh, yl}), Nat.is_lt(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.to_nat(U64.U64{xh, xl})), LT(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl}), U64.U64{xh, xl})),
        Equal.cong(Nat, Nat, z => U64.up(64n, z), U64.bit(Nat.is_lt(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.to_nat(U64.U64{xh, xl}))), Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh))), g))
      Equal.trans(Nat, Nat.add(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.up(64n, U64.bit(U64.carry(U64.U64{xh, xl}, U64.U64{yh, yl})))), Nat.add(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.up(64n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh))))), Nat.add(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl})),
        Equal.cong(Nat, Nat, z => Nat.add(U64.to_nat(U64.add(U64.U64{xh, xl}, U64.U64{yh, yl})), z), U64.up(64n, U64.bit(U64.carry(U64.U64{xh, xl}, U64.U64{yh, yl}))), U64.up(64n, Nat.add(U64.bit(U32.is_lt(U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(U32.add(xl, yl), xl))), U32.add(xh, yh))), U64.bit(U32.is_lt(U32.add(xh, yh), xh)))), eb),
        E)

def Laws.add_carry(x, y):
  ADDC(x, y)

def CARRY(+x: U64.U64, +y: U64.U64) -> {U64.carry(x, y) == Bool.not(Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n))) : Bool}:
  Nx.CRc(64n, U64.to_nat(U64.add(x, y)), Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.carry(x, y), ADDC(x, y), VAL(U64.add(x, y)))

def Laws.carry(x, y):
  CARRY(x, y)

def Laws.add_mod(x, y):
  Nx.AMc(64n, U64.to_nat(U64.add(x, y)), Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.carry(x, y), ADDC(x, y), VAL(U64.add(x, y)))

def ADDNC(+x: U64.U64, +y: U64.U64, +h: {U64.carry(x, y) == False{} : Bool}) -> {U64.to_nat(U64.add(x, y)) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}:
  Nx.NCc(64n, U64.to_nat(U64.add(x, y)), Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.carry(x, y), ADDC(x, y), h)

def Laws.add_nc(x, y, h):
  ADDNC(x, y, h)

def ADDFIT(+x: U64.U64, +y: U64.U64, +h: {Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(U64.add(x, y)) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}:
  ADDNC(x, y, Nx.NOTF(U64.carry(x, y), Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n)), CARRY(x, y), h))

def Laws.add_fit(x, y, h):
  ADDFIT(x, y, h)

def ADDU32(x: U64.U64, +v: U32) -> {U64.add_u32(x, v) == U64.add(x, U64.from_u32(v)) : U64.U64}:
  match x:
    case U64.U64{+xh, +xl}:
      Equal.cong(U32, U64.U64, z => U64.U64{U32.add(z, Bool.to_u32(U32.is_lt(U32.add(xl, v), xl))), U32.add(xl, v)}, xh, U32.add(xh, 0), Equal.sym(U32, U32.add(xh, 0), xh, Wx.add0(xh)))

def Laws.add_u32(x, v):
  ADDU32(x, v)

def Laws.add_u32_fit(x, v, h):
  Equal.trans(Nat, U64.to_nat(U64.add_u32(x, v)), U64.to_nat(U64.add(x, U64.from_u32(v))), Nat.add(U64.to_nat(x), U32.to_nat(v)),
    Equal.cong(U64.U64, Nat, z => U64.to_nat(z), U64.add_u32(x, v), U64.add(x, U64.from_u32(v)), ADDU32(x, v)),
    ADDFIT(x, U64.from_u32(v), h))

# Subtraction
# -----------

def SUBB(x: U64.U64, y: U64.U64) -> {Nat.add(U64.to_nat(U64.sub(x, y)), U64.to_nat(y)) == Nat.add(U64.to_nat(x), U64.up(64n, U64.bit(U64.lt(x, y)))) : Nat}:
  match x y:
    case U64.U64{+xh, +xl} U64.U64{+yh, +yl}:
      +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(U32.sub(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))), U64.bit(U32.is_lt(xl, yl))), Nat.add(U32.to_nat(U32.sub(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))), U32.to_nat(Bool.to_u32(U32.is_lt(xl, yl)))), Nat.add(U32.to_nat(U32.sub(xh, yh)), U64.up(32n, U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))))),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.sub(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))), z), U64.bit(U32.is_lt(xl, yl)), U32.to_nat(Bool.to_u32(U32.is_lt(xl, yl))), Equal.sym(Nat, U32.to_nat(Bool.to_u32(U32.is_lt(xl, yl))), U64.bit(U32.is_lt(xl, yl)), Wx.tob(U32.is_lt(xl, yl)))),
        Wx.S32(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))
      +alg = Wx.ALGSUB(32n, U32.to_nat(xh), U32.to_nat(xl), U32.to_nat(yh), U32.to_nat(yl), U32.to_nat(U32.sub(xl, yl)), U64.bit(U32.is_lt(xl, yl)), U32.to_nat(U32.sub(xh, yh)), U64.bit(U32.is_lt(xh, yh)), U32.to_nat(U32.sub(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))), Wx.S32(xl, yl), Wx.S32(xh, yh), e2)
      +E = Equal.trans(Nat, Nat.add(U64.to_nat(U64.sub(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.to_nat(U64.U64{yh, yl})), Nat.add(Nat.add(U64.up(32n, U32.to_nat(xh)), U32.to_nat(xl)), U64.up(32n, U64.up(32n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))))))), Nat.add(U64.to_nat(U64.U64{xh, xl}), U64.up(64n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))))),
        alg,
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U64.up(32n, U32.to_nat(xh)), U32.to_nat(xl)), z), U64.up(32n, U64.up(32n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))))), U64.up(64n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))))), Nx.e64(Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))))))
      +sb = Nx.SB(64n, U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl}), U64.to_nat(U64.sub(U64.U64{xh, xl}, U64.U64{yh, yl})), Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))), VAL(U64.U64{yh, yl}), VAL(U64.sub(U64.U64{xh, xl}, U64.U64{yh, yl})), E)
      +eb = Equal.trans(Nat, U64.up(64n, U64.bit(U64.lt(U64.U64{xh, xl}, U64.U64{yh, yl}))), U64.up(64n, U64.bit(Nat.is_lt(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl})))), U64.up(64n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))))),
        Equal.cong(Bool, Nat, z => U64.up(64n, U64.bit(z)), U64.lt(U64.U64{xh, xl}, U64.U64{yh, yl}), Nat.is_lt(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl})), LT(U64.U64{xh, xl}, U64.U64{yh, yl})),
        Equal.cong(Nat, Nat, z => U64.up(64n, z), U64.bit(Nat.is_lt(U64.to_nat(U64.U64{xh, xl}), U64.to_nat(U64.U64{yh, yl}))), Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))), sb))
      Equal.trans(Nat, Nat.add(U64.to_nat(U64.sub(U64.U64{xh, xl}, U64.U64{yh, yl})), U64.to_nat(U64.U64{yh, yl})), Nat.add(U64.to_nat(U64.U64{xh, xl}), U64.up(64n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))))))), Nat.add(U64.to_nat(U64.U64{xh, xl}), U64.up(64n, U64.bit(U64.lt(U64.U64{xh, xl}, U64.U64{yh, yl})))),
        E,
        Equal.cong(Nat, Nat, z => Nat.add(U64.to_nat(U64.U64{xh, xl}), z), U64.up(64n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))))), U64.up(64n, U64.bit(U64.lt(U64.U64{xh, xl}, U64.U64{yh, yl}))), Equal.sym(Nat, U64.up(64n, U64.bit(U64.lt(U64.U64{xh, xl}, U64.U64{yh, yl}))), U64.up(64n, Nat.add(U64.bit(U32.is_lt(xh, yh)), U64.bit(U32.is_lt(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl)))))), eb)))

def Laws.sub_borrow(x, y):
  SUBB(x, y)

def SUB(+x: U64.U64, +y: U64.U64, +h: {Nat.is_lt(U64.to_nat(x), U64.to_nat(y)) == False{} : Bool}) -> {U64.to_nat(U64.sub(x, y)) == Nat.sub(U64.to_nat(x), U64.to_nat(y)) : Nat}:
  Nx.SUBc(64n, U64.to_nat(U64.sub(x, y)), U64.to_nat(x), U64.to_nat(y), U64.lt(x, y), SUBB(x, y), Equal.trans(Bool, U64.lt(x, y), Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), False{}, LT(x, y), h))

def Laws.sub(x, y, h):
  SUB(x, y, h)

def SSc(+x: U64.U64, +y: U64.U64, c: Bool, +hc: {U64.lt(x, y) == c : Bool}) -> {U64.to_nat(Bool.pick(U64.U64, c, U64.zero(), U64.sub(x, y))) == Nat.sub(U64.to_nat(x), U64.to_nat(y)) : Nat}:
  match c:
    case True{}:
      Equal.sym(Nat, Nat.sub(U64.to_nat(x), U64.to_nat(y)), 0n, Nx.NSUB0(U64.to_nat(x), U64.to_nat(y), Equal.trans(Bool, Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), U64.lt(x, y), True{}, Equal.sym(Bool, U64.lt(x, y), Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), LT(x, y)), hc)))
    case False{}:
      SUB(x, y, Equal.trans(Bool, Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), U64.lt(x, y), False{}, Equal.sym(Bool, U64.lt(x, y), Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), LT(x, y)), hc))

def Laws.sub_sat(x, y):
  SSc(x, y, U64.lt(x, y), {==})

def SUBU32(x: U64.U64, +v: U32) -> {U64.sub_u32(x, v) == U64.sub(x, U64.from_u32(v)) : U64.U64}:
  match x:
    case U64.U64{+xh, +xl}:
      Equal.cong(U32, U64.U64, z => U64.U64{U32.sub(z, Bool.to_u32(U32.is_lt(xl, v))), U32.sub(xl, v)}, xh, U32.sub(xh, 0), Equal.sym(U32, U32.sub(xh, 0), xh, Wx.sub0(xh)))

def Laws.sub_u32(x, v):
  SUBU32(x, v)

def Laws.sub_u32_le(x, v, h):
  Equal.trans(Nat, U64.to_nat(U64.sub_u32(x, v)), U64.to_nat(U64.sub(x, U64.from_u32(v))), Nat.sub(U64.to_nat(x), U32.to_nat(v)),
    Equal.cong(U64.U64, Nat, z => U64.to_nat(z), U64.sub_u32(x, v), U64.sub(x, U64.from_u32(v)), SUBU32(x, v)),
    SUB(x, U64.from_u32(v), h))

# from_nat
# --------

def FT(x: U64.U64, +M: Nat, +eM: {U64.up(32n, 1n) == M : Nat}, +hM: {Nat.is_lt(U32.to_nat(U64.low(x)), M) == True{} : Bool}) -> {U64.from_qr(Nat.divmod(U64.to_nat(x), M)) == x : U64.U64}:
  match x:
    case U64.U64{+h, +l}:
      Equal.trans(U64.U64, U64.from_qr(Nat.divmod(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), M)), U64.from_qr((U32.to_nat(h), U32.to_nat(l))), U64.U64{h, l},
        Equal.cong(Nat & Nat, U64.U64, p => U64.from_qr(p), Nat.divmod(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), M), (U32.to_nat(h), U32.to_nat(l)), Nx.DQ(32n, M, eM, U32.to_nat(h), U32.to_nat(l), hM)),
        Equal.trans(U64.U64, U64.U64{U32.from_nat(U32.to_nat(h)), U32.from_nat(U32.to_nat(l))}, U64.U64{h, U32.from_nat(U32.to_nat(l))}, U64.U64{h, l},
          Equal.cong(U32, U64.U64, z => U64.U64{z, U32.from_nat(U32.to_nat(l))}, U32.from_nat(U32.to_nat(h)), h, Nt.fn.tn(h)),
          Equal.cong(U32, U64.U64, z => U64.U64{h, z}, U32.from_nat(U32.to_nat(l)), l, Nt.fn.tn(l))))

def Laws.from_to(x):
  FT(x, U64.up(32n, 1n), Nx.rflN(U64.up(32n, 1n)), Wx.uval(U64.low(x)))

def PE(p: Nat & Nat) -> {U64.from_qr(p) == U64.U64{U32.from_nat(Nat.div.go(p)), U32.from_nat(Nat.mod.go(p))} : U64.U64}:
  match p:
    case (a, b):
      {==}

def FN(+n: Nat, M: Nat, +eM: {U64.up(32n, 1n) == M : Nat}, +hB: {Nat.is_lt(n, U64.up(32n, M)) == True{} : Bool}) -> {U64.to_nat(U64.from_qr(Nat.divmod(n, M))) == n : Nat}:
  match M:
    case 0n:
      Nt.nolt0({U64.to_nat(U64.from_qr(Nat.divmod(n, 0n))) == n : Nat}, n, Equal.trans(Bool, Nat.is_lt(n, 0n), Nat.is_lt(n, U64.up(32n, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(n, z), 0n, U64.up(32n, 0n), Equal.sym(Nat, U64.up(32n, 0n), 0n, Nx.up0(32n))), hB))
    case 1n+(+m):
      +dec = Equal.trans(Nat, Nat.add(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))), Nat.add(Nat.add(U64.up(32n, 0n), 0n), n), n,
        Nx.GO(32n, m, eM, n, m, 0n, 0n, {==}),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, 0n), n), U64.up(32n, 0n), 0n, Nx.up0(32n)))
      +rlt = Nx.GOB(m, n, m, 0n, 0n, {==})
      +l2 = Nt.le.rwb(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), Nat.add(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))), n, dec, Nt.le.addr(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))))
      +l3 = Nt.le.lt(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), n, U64.up(32n, 1n+m), l2, hB)
      +qlt = Equal.trans(Bool, Nat.is_lt(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n)), 1n+m), Nat.is_lt(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), U64.up(32n, 1n+m)), True{}, Equal.sym(Bool, Nat.is_lt(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), U64.up(32n, 1n+m)), Nat.is_lt(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n)), 1n+m), Nx.uplt(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n)), 1n+m)), l3)
      Equal.trans(Nat, U64.to_nat(U64.from_qr(Nat.divmod.go(n, m, 0n, 0n))), U64.to_nat(U64.U64{U32.from_nat(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n)))}), n,
        Equal.cong(U64.U64, Nat, z => U64.to_nat(z), U64.from_qr(Nat.divmod.go(n, m, 0n, 0n)), U64.U64{U32.from_nat(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n)))}, PE(Nat.divmod.go(n, m, 0n, 0n))),
        Equal.trans(Nat, Nat.add(U64.up(32n, U32.to_nat(U32.from_nat(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))))), U32.to_nat(U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))))), Nat.add(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), U32.to_nat(U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))))), n,
          Equal.cong(Nat, Nat, z => Nat.add(U64.up(32n, z), U32.to_nat(U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))))), U32.to_nat(U32.from_nat(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n)))), Nat.div.go(Nat.divmod.go(n, m, 0n, 0n)), Wx.TNFN(Nat.div.go(Nat.divmod.go(n, m, 0n, 0n)), 1n+m, eM, qlt)),
          Equal.trans(Nat, Nat.add(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), U32.to_nat(U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))))), Nat.add(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n))), n,
            Equal.cong(Nat, Nat, z => Nat.add(U64.up(32n, Nat.div.go(Nat.divmod.go(n, m, 0n, 0n))), z), U32.to_nat(U32.from_nat(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n)))), Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n)), Wx.TNFN(Nat.mod.go(Nat.divmod.go(n, m, 0n, 0n)), 1n+m, eM, rlt)),
            dec)))

def Laws.from_nat(n, h):
  FN(n, U64.up(32n, 1n), Nx.rflN(U64.up(32n, 1n)), Nt.lt.sub2(n, U64.up(32n, U64.up(32n, 1n)), U64.up(64n, 1n), Nx.e64(1n), h))
