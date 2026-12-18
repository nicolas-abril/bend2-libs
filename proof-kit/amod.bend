# An index and a mask of d low ones: the index mod 2^d. Array.get of a
# perfect tree of depth d masks its index so (array.bend's AR.get.ok has
# only the index below 2^d): past the array, word i is word i mod 2^d.
import Base
import ./array.bend as Arr

# b and False is False
def and.f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# 0 2^d is 0
def up0(d: Nat) -> {Arr.C4.Nat.up(d, 0n) == 0n : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(e, 0n), 0n, up0(e))

# 2^d is above 0
def p2pos(+d: Nat) -> {Nat.is_lt(0n, Arr.AR.P2(d)) == True{} : Bool}:
  Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Arr.AR.P2(d), 1n+Arr.AR.M(d), Arr.AR.p2m(d))

# w and a mask of no ones is 0
def AZ(n: Nat, w: Word(n), m: Word(n), hm: {Word.to_nat(n, m) == 0n : Nat}) -> {Word.to_nat(n, Word.and(n, w, m)) == 0n : Nat}:
  match n w m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t} WCon{+mb, +mt}:
      +MT = Word.to_nat(p, mt)
      +hm2 = Arr.C4.Eq.t(Arr.V.Bit.up(mb, MT), Word.to_nat(1n+p, WCon{mb, mt}), 0n, Equal.sym(Nat, Word.to_nat(1n+p, WCon{mb, mt}), Arr.V.Bit.up(mb, MT), Arr.BP.tn.wcon(p, mb, mt)), hm)
      +emb = Arr.AR.zb(mb, MT, hm2)
      +emt = Arr.AR.zt(mb, MT, hm2)
      +ih = AZ(p, t, mt, emt)
      +A = Word.to_nat(p, Word.and(p, t, mt))
      +ea = Arr.BP.tn.wcon(p, Bool.and(b, mb), Word.and(p, t, mt))
      +eb = Equal.trans(Bool, Bool.and(b, mb), Bool.and(b, False{}), False{}, Equal.cong(Bool, Bool, z => Bool.and(b, z), mb, False{}, emb), and.f(b))
      +e1 = Equal.cong(Bool, Nat, z => Arr.V.Bit.up(z, A), Bool.and(b, mb), False{}, eb)
      +e2 = Equal.cong(Nat, Nat, z => Arr.V.Bit.up(False{}, z), A, 0n, ih)
      Arr.C4.Eq.t(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Arr.V.Bit.up(Bool.and(b, mb), A), 0n, ea, Arr.C4.Eq.t(Arr.V.Bit.up(Bool.and(b, mb), A), Arr.V.Bit.up(False{}, A), 0n, e1, e2))

# the masked value K and the q with w = K + q 2^d, K below 2^d
def MT(n: Nat, w: Word(n), m: Word(n), d: Nat) -> Type:
  Sigma<&2, &2, Nat, q => Sigma<&2, &2, {Word.to_nat(n, w) == Nat.add(Word.to_nat(n, Word.and(n, w, m)), Arr.C4.Nat.up(d, q)) : Nat}, _ => {Nat.is_lt(Word.to_nat(n, Word.and(n, w, m)), Arr.AR.P2(d)) == True{} : Bool}>>

def MM.s(+p: Nat, +b: Bool, +t: Word(p), +mb: Bool, +mt: Word(p), +e: Nat, +emb: {mb == True{} : Bool}, ih: MT(p, t, mt, e)) -> MT(1n+p, WCon{b, t}, WCon{mb, mt}, 1n+e):
  match ih:
    case (+q, +r):
      match r:
        case (+eT, +lA):
          +T = Word.to_nat(p, t)
          +A = Word.to_nat(p, Word.and(p, t, mt))
          +S = Arr.C4.Nat.up(e, q)
          +ew = Arr.BP.tn.wcon(p, b, t)
          +ea = Arr.BP.tn.wcon(p, Bool.and(b, mb), Word.and(p, t, mt))
          +kb = Arr.AR.mask.b1(b, mb, A, A, emb, {==})
          +c1 = Equal.cong(Nat, Nat, z => Arr.V.Bit.up(b, z), T, Nat.add(A, S), eT)
          +c2 = Equal.sym(Nat, Nat.add(Arr.V.Bit.up(b, A), Nat.double(S)), Arr.V.Bit.up(b, Nat.add(A, S)), Arr.V.Bit.up.add(A, b, S))
          +c3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(S)), Arr.V.Bit.up(b, A), Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Arr.C4.Eq.t(Arr.V.Bit.up(b, A), Arr.V.Bit.up(Bool.and(b, mb), A), Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Equal.sym(Nat, Arr.V.Bit.up(Bool.and(b, mb), A), Arr.V.Bit.up(b, A), kb), Equal.sym(Nat, Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Arr.V.Bit.up(Bool.and(b, mb), A), ea)))
          +eq = Arr.C4.Eq.t(Word.to_nat(1n+p, WCon{b, t}), Arr.V.Bit.up(b, T), Nat.add(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Nat.double(S)), ew, Arr.C4.Eq.t(Arr.V.Bit.up(b, T), Arr.V.Bit.up(b, Nat.add(A, S)), Nat.add(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Nat.double(S)), c1, Arr.C4.Eq.t(Arr.V.Bit.up(b, Nat.add(A, S)), Nat.add(Arr.V.Bit.up(b, A), Nat.double(S)), Nat.add(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Nat.double(S)), c2, c3)))
          +lt0 = Equal.trans(Bool, Nat.is_lt(Arr.V.Bit.up(Bool.and(b, mb), A), Nat.double(Arr.AR.P2(e))), Nat.is_lt(A, Arr.AR.P2(e)), True{}, Arr.V.Lt.up(A, Arr.AR.P2(e), Bool.and(b, mb)), lA)
          +lt = Equal.trans(Bool, Nat.is_lt(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Nat.double(Arr.AR.P2(e))), Nat.is_lt(Arr.V.Bit.up(Bool.and(b, mb), A), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(Arr.AR.P2(e))), Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), Arr.V.Bit.up(Bool.and(b, mb), A), ea), lt0)
          (q, (eq, lt))

# Exported: w and a mask of d low ones is w mod 2^d
def MM.z(+n: Nat, +w: Word(n), +m: Word(n), hm: {Word.to_nat(n, m) == 0n : Nat}) -> MT(n, w, m, 0n):
  +ez = AZ(n, w, m, hm)
  +eq = Equal.cong(Nat, Nat, z => Nat.add(z, Word.to_nat(n, w)), Word.to_nat(n, Word.and(n, w, m)), 0n, ez)
  +lt = Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), Word.to_nat(n, Word.and(n, w, m)), 0n, ez)
  (Word.to_nat(n, w), (Equal.sym(Nat, Nat.add(Word.to_nat(n, Word.and(n, w, m)), Word.to_nat(n, w)), Word.to_nat(n, w), eq), lt))

# Exported: w and a mask of d low ones is w mod 2^d
def MM(n: Nat, w: Word(n), m: Word(n), +d: Nat, hm: {Word.to_nat(n, m) == Arr.AR.M(d) : Nat}) -> MT(n, w, m, d):
  match n w m:
    case 0n WNil{} WNil{}:
      (0n, (Equal.sym(Nat, Arr.C4.Nat.up(d, 0n), 0n, up0(d)), p2pos(d)))
    case 1n+(+p) WCon{+b, +t} WCon{+mb, +mt}:
      match d:
        case 0n:
          MM.z(1n+p, WCon{b, t}, WCon{mb, mt}, hm)
        case 1n+(+e):
          +MTn = Word.to_nat(p, mt)
          +hm2 = Arr.C4.Eq.t(Arr.V.Bit.up(mb, MTn), Word.to_nat(1n+p, WCon{mb, mt}), Arr.AR.M(1n+e), Equal.sym(Nat, Word.to_nat(1n+p, WCon{mb, mt}), Arr.V.Bit.up(mb, MTn), Arr.BP.tn.wcon(p, mb, mt)), hm)
          +emb = Arr.AR.ob(mb, MTn, Arr.AR.M(e), hm2)
          +emt = Arr.AR.ot(mb, MTn, Arr.AR.M(e), hm2)
          MM.s(p, b, t, mb, mt, e, emb, MM(p, t, mt, e, emt))

# the same for a U32
def UT(+i: U32, +m: U32, +d: Nat) -> Type:
  Sigma<&2, &2, Nat, q => Sigma<&2, &2, {U32.to_nat(i) == Nat.add(U32.to_nat(U32.and(i, m)), Arr.C4.Nat.up(d, q)) : Nat}, _ => {Nat.is_lt(U32.to_nat(U32.and(i, m)), Arr.AR.P2(d)) == True{} : Bool}>>

def UM.w(+x: Word(32n), +y: Word(32n), +d: Nat, r: MT(32n, x, y, d)) -> UT(U32{x}, U32{y}, d):
  match r:
    case (+q, +s):
      match s:
        case (+eq, +lt):
          +ex = Arr.BP.U.word(x)
          +ea = Arr.BP.U.word(Word.and(32n, x, y))
          +eq2 = Arr.C4.Eq.t(U32.to_nat(U32{x}), Word.to_nat(32n, x), Nat.add(U32.to_nat(U32{Word.and(32n, x, y)}), Arr.C4.Nat.up(d, q)), Equal.sym(Nat, Word.to_nat(32n, x), U32.to_nat(U32{x}), ex), Arr.C4.Eq.t(Word.to_nat(32n, x), Nat.add(Word.to_nat(32n, Word.and(32n, x, y)), Arr.C4.Nat.up(d, q)), Nat.add(U32.to_nat(U32{Word.and(32n, x, y)}), Arr.C4.Nat.up(d, q)), eq, Equal.cong(Nat, Nat, z => Nat.add(z, Arr.C4.Nat.up(d, q)), Word.to_nat(32n, Word.and(32n, x, y)), U32.to_nat(U32{Word.and(32n, x, y)}), ea)))
          +lt2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32{Word.and(32n, x, y)}), Arr.AR.P2(d)), Nat.is_lt(Word.to_nat(32n, Word.and(32n, x, y)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32{Word.and(32n, x, y)}), Word.to_nat(32n, Word.and(32n, x, y)), Equal.sym(Nat, Word.to_nat(32n, Word.and(32n, x, y)), U32.to_nat(U32{Word.and(32n, x, y)}), ea)), lt)
          (q, (eq2, lt2))

# Exported: U32.and(i, m), m of d low ones, is i mod 2^d
def UM(+i: U32, +m: U32, +d: Nat, hm: {U32.to_nat(m) == Arr.AR.M(d) : Nat}) -> UT(i, m, d):
  match i m:
    case U32{+x} U32{+y}:
      +hm2 = Arr.C4.Eq.t(Word.to_nat(32n, y), U32.to_nat(U32{y}), Arr.AR.M(d), Arr.BP.U.word(y), hm)
      UM.w(x, y, d, MM(32n, x, y, d, hm2))

def UMlt.h(+i: U32, +m: U32, +d: Nat, r: UT(i, m, d)) -> {Nat.is_lt(U32.to_nat(U32.and(i, m)), Arr.AR.P2(d)) == True{} : Bool}:
  match r:
    case (+q, +s):
      match s:
        case (+eq, +lt):
          lt

def UMlt(+i: U32, +m: U32, +d: Nat, hm: {U32.to_nat(m) == Arr.AR.M(d) : Nat}) -> {Nat.is_lt(U32.to_nat(U32.and(i, m)), Arr.AR.P2(d)) == True{} : Bool}:
  UMlt.h(i, m, d, UM(i, m, d, hm))

# Exported: Array.get of the array a perfect tree t of depth d (below 32)
# builds, at any index i: the array, and the leaf at i's low d bits
def GET(+d: Nat, -a: Array<U32>, +t: Arr.D.BT, ea: {a == Arr.AR.toArr(t) : Array<U32>}, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32) -> {Array.get(U32, a, i) == (a, Arr.AR.A.at(d, t, U32.to_nat(U32.and(i, U32.sub(Arr.AR.A.pow(d), 1))))) : Array<U32> & U32}:
  %Equal.sym(Array<U32>, a, Arr.AR.toArr(t), ea) : {Array.get(U32, _, i) == (_, Arr.AR.A.at(d, t, U32.to_nat(U32.and(i, U32.sub(Arr.AR.A.pow(d), 1))))) : Array<U32> & U32}
  %Equal.sym(Array<U32> & U32, Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), Arr.AR.A.pow(d)), Arr.AR.size.perfect(d, t, h)) : {Array.get.at(U32, i, _) == (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(U32.and(i, U32.sub(Arr.AR.A.pow(d), 1))))) : Array<U32> & U32}
  +hn = Arr.AR.pow.val(d, hd)
  +j = U32.and(i, U32.sub(Arr.AR.A.pow(d), 1))
  +hij = UMlt(i, U32.sub(Arr.AR.A.pow(d), 1), d, Arr.AR.msub(d, Arr.AR.A.pow(d), hn))
  +hz = Equal.trans(Bool, U32.is_lt(j, U32.shr(Arr.AR.A.pow(d))), Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.shr(Arr.AR.A.pow(d)))), Nat.is_lt(U32.to_nat(j), Arr.AR.H(d)), Arr.AR.u32.lt(j, U32.shr(Arr.AR.A.pow(d))), Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(j), z), U32.to_nat(U32.shr(Arr.AR.A.pow(d))), Arr.AR.H(d), Arr.AR.shr.p2(d, Arr.AR.A.pow(d), hn)))
  Arr.AR.get.go(d, t, h, Arr.AR.A.pow(d), j, U32.is_lt(j, U32.shr(Arr.AR.A.pow(d))), hn, hij, hz)
