# Proofs of LAWS.bend. proof/crcf.bend's FAST is the law on the array of a
# mirror tree (crc.bend computes fast on the trees: CV), from crcl's
# algebra (eight bit steps are one table lookup), crct's tables (each
# entry checked once, by crcw's walk on the index bits) and crca's word
# algebra (four byte steps are 32 bit steps); every array is such a tree
# (gralha-proof-kit's TOFS).
# packed: crcp's EXT, list against fast over the packed bytes (PMA reads
# them in order) and fast0; segment: crcp's SEG, the same after any bytes;
# append: crcp's APP; keeps: crc's fast.ok on the array's tree.
import Base
import ./LAWS.bend as Laws
import ./crc32.bend as Crc32
import ../proof-kit/array.bend as Arr
import ../proof-kit/gget.bend as G
import ./proof/crcf.bend as CF
import ./proof/crcp.bend as Cp
import ./proof/crc.bend as Crc
import ./proof/crcj.bend as Cj
import ./proof/crcu.bend as Cu
import ../byte-words/lists.bend as BL
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk

# fast is pure on a, given a as the array of a tree t
def FA(-a: Array<U32>, +u: Word(30n), +n: U32, +prior: U32, sa: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> {Crc32.fast(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) : Array<U32> & U32}:
  match sa:
    case (+t, +et):
      -P = Array<U32> & U32
      Equal.trans(P, Crc32.fast(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.fast(Arr.AR.toArr(t), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior),
        Equal.cong(Array<U32>, P, x => Crc32.fast(x, U32{WCon{False{}, WCon{False{}, u}}}, n, prior), a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, et)),
        Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(Arr.AR.toArr(t), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior),
          CF.FAST(t, u, n, prior),
          Equal.cong(Array<U32>, P, x => Crc32.pure(x, U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Arr.AR.toArr(t), a, et)))

def Laws.fast(a, u, n, prior):
  FA(a, u, n, prior, G.TOFS(a))

# the 30 high bits of a U32
def high30(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match w1:
            case WCon{b1, t}:
              t

# fast from the first byte is pure
def F0(a: Array<U32>, +n: U32, +prior: U32) -> {Crc32.fast(a, 0, n, prior) == Crc32.pure(a, 0, n, prior) : Array<U32> & U32}:
  %Equal.sym(U32, 0, U32{WCon{False{}, WCon{False{}, high30(0)}}}, {==}) : {Crc32.fast(a, _, n, prior) == Crc32.pure(a, _, n, prior) : Array<U32> & U32}
  FA(a, high30(0), n, prior, G.TOFS(a))

def Laws.fast0(a, n, prior):
  F0(a, n, prior)

# packed: proof/crcp's EXT (fast over the packed bytes is list) and F0
def PK(+d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +prior: U32) -> {Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, BL.len(xs), prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Crc32.list(prior, xs)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  +n = BL.len(xs)
  Equal.trans(P, Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, n, prior), Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, n, prior), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Crc32.list(prior, xs)),
    Equal.sym(P, Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, n, prior), Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, n, prior), F0(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), n, prior)),
    Cp.EXT(d, Pk.lt.pred(d, 32n, Pk.lt.pred(1n+d, 32n, hd)), hd, xs, n, Cp.LN(d, hd, xs, hb), hb, prior))

def Laws.packed(d, hd, xs, hb, prior):
  PK(d, hd, xs, hb, prior)

# segment: proof/crcp's SEG on fast, and FA
def SG(+d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +acc: List<&2, U32>, +xs: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(xs)), Lk.Bd(d)) == True{} : Bool}, +u: Word(30n), +hs: {U32.to_nat(U32{WCon{False{}, WCon{False{}, u}}}) == Pk.lenn(acc) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +prior: U32)
    -> {Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  Equal.trans(P, Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)),
    Equal.sym(P, Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior), FA(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), u, n, prior, G.TOFS(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc)))))),
    Cp.SEG(d, Pk.lt.pred(d, 32n, Pk.lt.pred(1n+d, 32n, hd)), hd, acc, xs, hb, u, hs, n, hn, prior))

def Laws.segment(d, hd, acc, xs, hb, u, hs, n, hn, prior):
  SG(d, hd, acc, xs, hb, u, hs, n, hn, prior)

def Laws.append(prior, xs, ys):
  Cp.APP(prior, xs, ys)

# keeps: on the array of a tree, proof/crc's fast.ok
def KP(-a: Array<U32>, +s: U32, +n: U32, +prior: U32, sa: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> {Crc32.fast(a, s, n, prior) == (a, Pair.snd(Array<U32>, U32, Crc32.fast(a, s, n, prior))) : Array<U32> & U32}:
  match sa:
    case (+t, +et):
      -P = Array<U32> & U32
      -A = Arr.AR.toArr(t)
      +ok = Cj.fast.ok(t, s, n, prior)
      +ea = Equal.cong(Array<U32>, P, x => Crc32.fast(x, s, n, prior), a, A, Equal.sym(Array<U32>, A, a, et))
      +e1 = Equal.trans(P, Crc32.fast(a, s, n, prior), Crc32.fast(A, s, n, prior), (A, Crc.CV(t, s, n, prior)), ea, ok)
      +e2 = Equal.cong(P, U32, r => Pair.snd(Array<U32>, U32, r), Crc32.fast(a, s, n, prior), (A, Crc.CV(t, s, n, prior)), e1)
      Equal.trans(P, Crc32.fast(a, s, n, prior), (A, Crc.CV(t, s, n, prior)), (a, Pair.snd(Array<U32>, U32, Crc32.fast(a, s, n, prior))),
        e1,
        Equal.trans(P, (A, Crc.CV(t, s, n, prior)), (a, Crc.CV(t, s, n, prior)), (a, Pair.snd(Array<U32>, U32, Crc32.fast(a, s, n, prior))),
          Equal.cong(Array<U32>, P, x => (x, Crc.CV(t, s, n, prior)), A, a, et),
          Equal.cong(U32, P, v => (a, v), Crc.CV(t, s, n, prior), Pair.snd(Array<U32>, U32, Crc32.fast(a, s, n, prior)), Equal.sym(U32, Pair.snd(Array<U32>, U32, Crc32.fast(a, s, n, prior)), Crc.CV(t, s, n, prior), e2))))

def Laws.keeps(a, start, n, prior):
  KP(a, start, n, prior, G.TOFS(a))

# fast_any: crcu's FASTS (from any start: the bytes to the word boundary,
# then crcf's FBT2) on the array's tree
def FY(-a: Array<U32>, +s: U32, +n: U32, +prior: U32, sa: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> {Crc32.fast(a, s, n, prior) == Crc32.pure(a, s, n, prior) : Array<U32> & U32}:
  match sa:
    case (+t, +et):
      -P = Array<U32> & U32
      Equal.trans(P, Crc32.fast(a, s, n, prior), Crc32.fast(Arr.AR.toArr(t), s, n, prior), Crc32.pure(a, s, n, prior),
        Equal.cong(Array<U32>, P, x => Crc32.fast(x, s, n, prior), a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, et)),
        Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), s, n, prior), Crc32.pure(Arr.AR.toArr(t), s, n, prior), Crc32.pure(a, s, n, prior),
          Cu.FASTS(t, s, n, prior),
          Equal.cong(Array<U32>, P, x => Crc32.pure(x, s, n, prior), Arr.AR.toArr(t), a, et)))

def Laws.fast_any(a, start, n, prior):
  FY(a, start, n, prior, G.TOFS(a))

# segment_any: crcu's SEGX (crcp's SEG from any start)
def SGX(+d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +acc: List<&2, U32>, +xs: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(xs)), Lk.Bd(d)) == True{} : Bool}, +s: U32, +hs: {U32.to_nat(s) == Pk.lenn(acc) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +prior: U32)
    -> {Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), s, n, prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)) : Array<U32> & U32}:
  Cu.SEGX(d, Pk.lt.pred(d, 32n, Pk.lt.pred(1n+d, 32n, hd)), hd, acc, xs, hb, s, hs, n, hn, prior)

def Laws.segment_any(d, hd, acc, xs, hb, start, hs, n, hn, prior):
  SGX(d, hd, acc, xs, hb, start, hs, n, hn, prior)
