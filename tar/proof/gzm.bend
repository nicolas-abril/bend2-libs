# The model's batches as tar's machine holds them: the dictionary is the
# history's window (CGT, CW), and a batch's parts are those of the batch's
# buffer at the batch depth (BPM).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/top.bend as Top
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ./pl2.bend as PL2
import ./wk1.bend as W1
import ../../deflate/proof/tar1.bend as T1
import ./cdi3.bend as C3

def tk(+n: Nat, +h: List<&2, U32>) -> List<&2, U32>:
  List.take(&2, U32, h, n)

# carry_go takes the first n, reversed onto acc
def CGT(n: Nat, h: List<&2, U32>, +acc: List<&2, U32>) -> {R.carry_go(n, h, acc) == Lk.rev_onto(List.take(&2, U32, h, n), acc) : List<&2, U32>}:
  match n, h:
    case 0n, Nil{}:
      {==}
    case 0n, Con{b, t}:
      {==}
    case 1n+p, Nil{}:
      {==}
    case 1n+p, Con{+b, t}:
      CGT(p, t, Con{b, acc})

# only the first n of h matter
def CGA(n: Nat, h: List<&2, U32>, +k: Nat, +acc: List<&2, U32>) -> {R.carry_go(n, h, acc) == R.carry_go(n, List.take(&2, U32, h, Nat.add(n, k)), acc) : List<&2, U32>}:
  match n, h:
    case 0n, Nil{}:
      {==}
    case 0n, Con{b, t}:
      {==}
    case 1n+p, Nil{}:
      {==}
    case 1n+p, Con{+b, t}:
      CGA(p, t, k, Con{b, acc})

def CGX(x: List<&2, U32>, n: Nat, +h: List<&2, U32>, +k: Nat, +acc: List<&2, U32>) -> {R.carry_go(n, T.app(x, h), acc) == R.carry_go(n, T.app(x, List.take(&2, U32, h, Nat.add(n, k))), acc) : List<&2, U32>}:
  match x, n:
    case Nil{}, n:
      CGA(n, h, k, acc)
    case Con{y, t}, 0n:
      {==}
    case Con{+y, t}, 1n+(+p):
      -L = List<&2, U32>
      Equal.trans(L, R.carry_go(p, T.app(t, h), Con{y, acc}), R.carry_go(p, T.app(t, List.take(&2, U32, h, Nat.add(p, 1n+k))), Con{y, acc}), R.carry_go(p, T.app(t, List.take(&2, U32, h, 1n+Nat.add(p, k))), Con{y, acc}),
        CGX(t, p, h, 1n+k, Con{y, acc}),
        Equal.cong(Nat, L, z => R.carry_go(p, T.app(t, List.take(&2, U32, h, z)), Con{y, acc}), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)))

# the next window: from the batch's buffer (b onto the window) as from the
# whole history (b onto h)
def CWn(+n: Nat, +b: List<&2, U32>, +h: List<&2, U32>) -> {R.carry_go(n, Lk.rev_onto(b, Lk.rev_onto(R.carry_go(n, h, []), [])), []) == R.carry_go(n, Lk.rev_onto(b, h), []) : List<&2, U32>}:
  -L = List<&2, U32>
  +x = Lk.rev_onto(b, [])
  +w = List.take(&2, U32, h, n)
  +ew = Equal.trans(L, Lk.rev_onto(R.carry_go(n, h, []), []), Lk.rev_onto(Lk.rev_onto(w, []), []), w,
    Equal.cong(L, L, z => Lk.rev_onto(z, []), R.carry_go(n, h, []), Lk.rev_onto(w, []), CGT(n, h, [])),
    Equal.trans(L, Lk.rev_onto(Lk.rev_onto(w, []), []), T.app(w, []), w, W1.roro(w, [], []), T1.app.nil(w)))
  +X0 = R.carry_go(n, Lk.rev_onto(b, Lk.rev_onto(R.carry_go(n, h, []), [])), [])
  +X1 = R.carry_go(n, Lk.rev_onto(b, w), [])
  +X2 = R.carry_go(n, T.app(x, w), [])
  +X3 = R.carry_go(n, T.app(x, List.take(&2, U32, h, Nat.add(n, 0n))), [])
  +X4 = R.carry_go(n, T.app(x, h), [])
  +X5 = R.carry_go(n, Lk.rev_onto(b, h), [])
  +e1 = Equal.cong(L, L, z => R.carry_go(n, Lk.rev_onto(b, z), []), Lk.rev_onto(R.carry_go(n, h, []), []), w, ew)
  +e2 = Equal.cong(L, L, z => R.carry_go(n, z, []), Lk.rev_onto(b, w), T.app(x, w), PL2.ro.app2(b, [], w))
  +e3 = Equal.cong(Nat, L, z => R.carry_go(n, T.app(x, List.take(&2, U32, h, z)), []), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, Arr.C4.Nat.add_zero(n)))
  +e4 = Equal.sym(L, X4, X3, CGX(x, n, h, 0n, []))
  +e5 = Equal.cong(L, L, z => R.carry_go(n, z, []), T.app(x, h), Lk.rev_onto(b, h), Equal.sym(L, Lk.rev_onto(b, h), T.app(x, h), PL2.ro.app2(b, [], h)))
  Equal.trans(L, X0, X1, X5, e1, Equal.trans(L, X1, X2, X5, e2, Equal.trans(L, X2, X3, X5, e3, Equal.trans(L, X3, X4, X5, e4, e5))))

def CW(+b: List<&2, U32>, +h: List<&2, U32>) -> {R.carry(Lk.rev_onto(b, Lk.rev_onto(R.carry(h), []))) == R.carry(Lk.rev_onto(b, h)) : List<&2, U32>}:
  CWn(32768n, b, h)

def PB(xs: List<&2, U32>, +h: List<&2, U32>) -> {R.push_bytes(xs, h) == Lk.rev_onto(xs, h) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, t}:
      PB(t, Con{x, h})

def ROA(x: List<&2, U32>, +y: List<&2, U32>, +a: List<&2, U32>) -> {Lk.rev_onto(T.app(x, y), a) == Lk.rev_onto(y, Lk.rev_onto(x, a)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+h, t}:
      ROA(t, y, Con{h, a})

# the batch's buffer, as tar holds it: b onto the window
def CAT(+c: List<&2, U32>, +b: List<&2, U32>) -> {Lk.rev_onto(R.cat_bytes(c, b), []) == Lk.rev_onto(b, Lk.rev_onto(c, [])) : List<&2, U32>}:
  -L = List<&2, U32>
  +e2 = Equal.trans(L, R.cat_bytes(c, b), R.push_bytes(Lk.rev_onto(c, []), b), Lk.rev_onto(Lk.rev_onto(c, []), b),
    Equal.cong(L, L, z => R.push_bytes(z, b), R.push_bytes(c, []), Lk.rev_onto(c, []), PB(c, [])),
    PB(Lk.rev_onto(c, []), b))
  +e3 = Equal.trans(L, Lk.rev_onto(Lk.rev_onto(c, []), b), Lk.rev_onto([], T.app(c, b)), T.app(c, b), W1.roro(c, [], b), {==})
  +e4 = Equal.trans(L, R.cat_bytes(c, b), Lk.rev_onto(Lk.rev_onto(c, []), b), T.app(c, b), e2, e3)
  Equal.trans(L, Lk.rev_onto(R.cat_bytes(c, b), []), Lk.rev_onto(T.app(c, b), []), Lk.rev_onto(b, Lk.rev_onto(c, [])),
    Equal.cong(L, L, z => Lk.rev_onto(z, []), R.cat_bytes(c, b), T.app(c, b), e4),
    ROA(c, b, []))

def PD(xs: List<&2, U32>, +h: {Nat.is_lt(0n, Pk.lenn(xs)) == True{} : Bool}) -> {R.pack_depth(xs) == 23n : Nat}:
  match xs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({0n == 23n : Nat}, h)
    case Con{x, t}:
      {==}

def lro(xs: List<&2, U32>, +acc: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, acc)) == Nat.add(Pk.lenn(xs), Pk.lenn(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{h, acc})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(acc)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(acc)), lro(t, Con{h, acc}), Arr.C4.Nat.add_succ(Pk.lenn(t), Pk.lenn(acc)))

def lenro(+xs: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, [])) == Pk.lenn(xs) : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(xs), 0n), Pk.lenn(xs), lro(xs, []), Arr.C4.Nat.add_zero(Pk.lenn(xs)))

# a model batch's parts are those of tar's buffer at the batch depth
def BPM(+level: U32, +c: List<&2, U32>, +b: List<&2, U32>, +fin: Bool, rest: List<&1, Words.Sink>, +Dp: Nat,
    +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool},
    +hne: {Nat.is_lt(0n, Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, [])))) == True{} : Bool},
    +hL: {Nat.add(U32.to_nat(R.len(c)), U32.to_nat(R.len(b))) == Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))) : Nat},
    +hDN: {Nat.is_lt(Nat.add(U32.to_nat(R.len(c)), U32.to_nat(R.len(b))), 1n+Arr.AR.P2(24n)) == True{} : Bool},
    +hP: {Nat.is_lt(Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), Lk.Bd(23n)) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), 16n), Lk.Bd(Dp)) == True{} : Bool},
    +hB23: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), 16n), Lk.Bd(23n)) == True{} : Bool})
    -> {D.parts_list(R.batch_parts(level, c, b, fin), rest) == D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, Lk.rev_onto(b, Lk.rev_onto(c, [])))), R.len(c), R.len(b), level, fin), rest) : List<&1, Words.Sink>}:
  -L = List<&2, U32>
  -S = List<&1, Words.Sink>
  +xs = R.cat_bytes(c, b)
  +rs = Lk.rev_onto(b, Lk.rev_onto(c, []))
  +ec = CAT(c, b)
  +ln = Equal.trans(Nat, Pk.lenn(xs), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(rs), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), lenro(xs)), Equal.cong(L, Nat, z => Pk.lenn(z), Lk.rev_onto(xs, []), rs, ec))
  +hne2 = Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(xs)), Nat.is_lt(0n, Pk.lenn(rs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Pk.lenn(xs), Pk.lenn(rs), ln), hne)
  +hb = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)), Nat.is_lt(Pk.lenn(rs), Lk.Bd(23n)), True{}, Equal.cong(L, Bool, z => Nat.is_lt(Pk.lenn(z), Lk.Bd(23n)), Lk.rev_onto(xs, []), rs, ec), hP)
  -X0 = D.parts_list(R.batch_parts(level, c, b, fin), rest)
  -X1 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(R.pack_depth(xs), Lk.rev_onto(xs, []))), R.len(c), R.len(b), level, fin), rest)
  -X2 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(xs, []))), R.len(c), R.len(b), level, fin), rest)
  -X3 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, rs)), R.len(c), R.len(b), level, fin), rest)
  -X4 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), R.len(c), R.len(b), level, fin), rest)
  Equal.trans(S, X0, X1, X4, Equal.cong(Words.Sink, S, z => D.parts_list(R.batch_go(z, R.len(c), R.len(b), level, fin), rest), R.pack(xs), Words.Sink{Arr.AR.toArr(Pk.packr(R.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, Top.pack.eq(xs, hb)), Equal.trans(S, X1, X2, X4, Equal.cong(Nat, S, z => D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(z, Lk.rev_onto(xs, []))), R.len(c), R.len(b), level, fin), rest), R.pack_depth(xs), 23n, PD(xs, hne2)), Equal.trans(S, X2, X3, X4, Equal.cong(L, S, z => D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, z)), R.len(c), R.len(b), level, fin), rest), Lk.rev_onto(xs, []), rs, ec), C3.E1(rs, R.len(c), R.len(b), level, fin, rest, 23n, Dp, {==}, h31, hL, hDN, hB23, hB))))
