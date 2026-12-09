# A window: any array, as tar x holds a head in it (stale bytes past n).
# MIR mirrors an array as toArr(t) for a Data tree t, and Array.get of
# toArr(t) is D.bt.get (GG), so byte P of the array is MB(t, P), byte
# r4(P) of its word WT(t, q4(P)) (BAM), and unpack reads them (UNW:
# unpack(toArr(t), n) is WL(t, n, 0)). For xs = WL(t, |xs|, 0) every read
# header_at makes within xs is the packed archive's read of xs (Pk.Sp of
# rev(xs)): RDU, HSL (hs_loop), HKL (hk_loop); hz_loop reads words (HZL),
# whose bytes are MB's (MBEQ). The packed proofs (tar4, tar5, hx) read
# toArr(packr(d, rev(xs))) the same way, at any position below Bd(d).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../ustar.bend as Ustar
import ./tar3.bend as T3
import ./tar4.bend as T4
import ./tar5.bend as T5

# Arrays as trees
# ---------------

def mir.n(-xs: Array<U32>, -ys: Array<U32>, l: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == xs : Array<U32>}>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ys : Array<U32>}>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ANode{xs, ys} : Array<U32>}>:
  match l:
    case (+tl, +el):
      match r:
        case (+tr, +er):
          (Arr.BTN{tl, tr}, Equal.trans(Array<U32>, ANode{Arr.AR.toArr(tl), Arr.AR.toArr(tr)}, ANode{xs, Arr.AR.toArr(tr)}, ANode{xs, ys},
            Equal.cong(Array<U32>, Array<U32>, z => ANode{z, Arr.AR.toArr(tr)}, Arr.AR.toArr(tl), xs, el),
            Equal.cong(Array<U32>, Array<U32>, z => ANode{xs, z}, Arr.AR.toArr(tr), ys, er)))

# every array is toArr of a Data tree
def MIR(a: Array<U32>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>:
  match a:
    case ALeaf{+x}:
      (Arr.BTL{x}, {==})
    case ANode{xs, ys}:
      mir.n(xs, ys, MIR(xs), MIR(ys))

def SZ(t: Arr.D.BT) -> {Array.size(U32, Arr.AR.toArr(t)) == (Arr.AR.toArr(t), Arr.D.bt.size(t)) : Array<U32> & U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      %Equal.sym(Array<U32> & U32, Array.size(U32, Arr.AR.toArr(l)), (Arr.AR.toArr(l), Arr.D.bt.size(l)), SZ(l)) : {Array.size.node(U32, Arr.AR.toArr(r), _) == (ANode{Arr.AR.toArr(l), Arr.AR.toArr(r)}, U32.shl(Arr.D.bt.size(l))) : Array<U32> & U32}
      {==}

def GO(t: Arr.D.BT, +n: U32, +i: U32, z: Bool) -> {Array.get.go(U32, Arr.AR.toArr(t), n, i, z) == (Arr.AR.toArr(t), Arr.D.bt.get.go(t, n, i, z)) : Array<U32> & U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      match z:
        case True{}:
          +h = U32.shr(n)
          +zl = U32.is_lt(i, U32.shr(h))
          %Equal.sym(Array<U32> & U32, Array.get.go(U32, Arr.AR.toArr(l), h, i, zl), (Arr.AR.toArr(l), Arr.D.bt.get.go(l, h, i, zl)), GO(l, h, i, zl)) : {Array.swap.lo(U32, Arr.AR.toArr(r), _) == (ANode{Arr.AR.toArr(l), Arr.AR.toArr(r)}, Arr.D.bt.get.go(l, h, i, zl)) : Array<U32> & U32}
          {==}
        case False{}:
          +h = U32.shr(n)
          +j = U32.sub(i, h)
          +zr = U32.is_lt(j, U32.shr(h))
          %Equal.sym(Array<U32> & U32, Array.get.go(U32, Arr.AR.toArr(r), h, j, zr), (Arr.AR.toArr(r), Arr.D.bt.get.go(r, h, j, zr)), GO(r, h, j, zr)) : {Array.swap.hi(U32, Arr.AR.toArr(l), _) == (ANode{Arr.AR.toArr(l), Arr.AR.toArr(r)}, Arr.D.bt.get.go(r, h, j, zr)) : Array<U32> & U32}
          {==}

# Array.get of any toArr(t) is D.bt.get
def GG(+t: Arr.D.BT, +i: U32) -> {Array.get(U32, Arr.AR.toArr(t), i) == (Arr.AR.toArr(t), Arr.D.bt.get(t, i)) : Array<U32> & U32}:
  +n = Arr.D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  %Equal.sym(Array<U32> & U32, Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), n), SZ(t)) : {Array.get.at(U32, i, _) == (Arr.AR.toArr(t), Arr.D.bt.get(t, i)) : Array<U32> & U32}
  GO(t, n, j, U32.is_lt(j, U32.shr(n)))

# Words and bytes
# ---------------

# word Q of t
def WT(+t: Arr.D.BT, +Q: Nat) -> U32:
  Arr.D.bt.get(t, U32.from_nat(Q))

# byte k of t: byte r4(k) of word q4(k)
def MB(+t: Arr.D.BT, +k: Nat) -> U32:
  U32.and(U32.shrn(WT(t, Pk.q4(k)), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255)

# byte_at reads MB
def BAM(+t: Arr.D.BT, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}) -> {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), MB(t, P)) : Array<U32> & U32}:
  +q = U32.shrn(j, 2n)
  +sh = U32.shln(U32.and(j, 3), 3n)
  +eq = Equal.sym(U32, U32.from_nat(Pk.q4(P)), q, Nt.hfl(q, Pk.q4(P), Equal.trans(Nat, U32.to_nat(q), Pk.q4(U32.to_nat(j)), Pk.q4(P), Pk.idx.q(j), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(j), P, hj))))
  +er = Equal.trans(U32, U32.and(j, 3), Pk.c4(Pk.r4(U32.to_nat(j))), Pk.c4(Pk.r4(P)), Pk.idx.r(j), Equal.cong(Nat, U32, z => Pk.c4(Pk.r4(z)), U32.to_nat(j), P, hj))
  Equal.trans(Array<U32> & U32, Words.wb_of(Array.get(U32, Arr.AR.toArr(t), q), sh), Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, q)), sh), (Arr.AR.toArr(t), MB(t, P)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, sh), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.D.bt.get(t, q)), GG(t, q)),
    Equal.trans(Array<U32> & U32, (Arr.AR.toArr(t), U32.and(U32.shrn(Arr.D.bt.get(t, q), U32.to_nat(sh)), 255)), (Arr.AR.toArr(t), U32.and(U32.shrn(WT(t, Pk.q4(P)), U32.to_nat(sh)), 255)), (Arr.AR.toArr(t), MB(t, P)),
      Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), U32.and(U32.shrn(Arr.D.bt.get(t, z), U32.to_nat(sh)), 255)), q, U32.from_nat(Pk.q4(P)), eq),
      Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), U32.and(U32.shrn(WT(t, Pk.q4(P)), U32.to_nat(U32.shln(z, 3n))), 255)), U32.and(j, 3), Pk.c4(Pk.r4(P)), er)))

# a word's bytes, by position
def MBEQ(+t: Arr.D.BT, +k: Nat, +Q: Nat, +c: Nat, +hq: {Pk.q4(k) == Q : Nat}, +hr: {Pk.r4(k) == c : Nat}) -> {MB(t, k) == U32.and(U32.shrn(WT(t, Q), U32.to_nat(U32.shln(Pk.c4(c), 3n))), 255) : U32}:
  Equal.trans(U32, MB(t, k), U32.and(U32.shrn(WT(t, Q), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), U32.and(U32.shrn(WT(t, Q), U32.to_nat(U32.shln(Pk.c4(c), 3n))), 255),
    Equal.cong(Nat, U32, z => U32.and(U32.shrn(WT(t, z), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), Pk.q4(k), Q, hq),
    Equal.cong(Nat, U32, z => U32.and(U32.shrn(WT(t, Q), U32.to_nat(U32.shln(Pk.c4(z), 3n))), 255), Pk.r4(k), c, hr))

# a low byte is its own low byte
def band2(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), b) == Bool.and(a, b) : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def wand2(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, Word.and(n, a, b), b) == Word.and(n, a, b) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +u}:
      Equal.trans(Word(1n+p), WCon{Bool.and(Bool.and(x, y), y), Word.and(p, Word.and(p, s, u), u)}, WCon{Bool.and(x, y), Word.and(p, Word.and(p, s, u), u)}, WCon{Bool.and(x, y), Word.and(p, s, u)},
        Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.and(p, Word.and(p, s, u), u)}, Bool.and(Bool.and(x, y), y), Bool.and(x, y), band2(x, y)),
        Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(x, y), z}, Word.and(p, Word.and(p, s, u), u), Word.and(p, s, u), wand2(p, s, u)))

def uand2(+v: U32, +m: U32) -> {U32.and(U32.and(v, m), m) == U32.and(v, m) : U32}:
  match v m:
    case U32{+w} U32{+k}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, Word.and(32n, w, k), k), Word.and(32n, w, k), wand2(32n, w, k))

def MB.b(+t: Arr.D.BT, +k: Nat) -> {U32.and(MB(t, k), 255) == MB(t, k) : U32}:
  uand2(U32.shrn(WT(t, Pk.q4(k)), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255)

# Reading the window back
# -----------------------

# bytes P .. P + k - 1, in order
def WL(+t: Arr.D.BT, k: Nat, +P: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{MB(t, P), WL(t, p, 1n+P)}

# bytes P + k - 1 down to P onto acc (unpack_go's list)
def WD(+t: Arr.D.BT, k: Nat, +P: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      WD(t, p, P, Con{MB(t, Nat.add(P, p)), acc})

# unpack_go reads 1 + p bytes down from P + p
def UGB(+t: Arr.D.BT, +P: Nat, p: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == Nat.add(P, p) : Nat}) -> {BL.unpack_go(1n+p, (Arr.AR.toArr(t), acc), j) == (Arr.AR.toArr(t), WD(t, 1n+p, P, acc)) : Array<U32> & List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => BL.unpack_put(r, acc), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), MB(t, Nat.add(P, 0n))), BAM(t, j, Nat.add(P, 0n), hj))
    case 1n+(+q):
      +X = Nat.add(P, 1n+q)
      +c : List<&2, U32> = Con{MB(t, X), acc}
      +hj2 = Equal.trans(Nat, U32.to_nat(j), X, 1n+Nat.add(P, q), hj, Arr.C4.Nat.add_succ(P, q))
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(1n+q, BL.unpack_put(Words.byte_at(Arr.AR.toArr(t), j), acc), (j - 1 : U32)), BL.unpack_go(1n+q, (Arr.AR.toArr(t), c), (j - 1 : U32)), (Arr.AR.toArr(t), WD(t, 1n+q, P, c)),
        Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => BL.unpack_go(1n+q, BL.unpack_put(r, acc), (j - 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), MB(t, X)), BAM(t, j, X, hj)),
        UGB(t, P, q, c, (j - 1 : U32), Lk.dec.ok(j, Nat.add(P, q), hj2)))

# the last of 1 + p bytes from P goes at the end
def wl.snoc(+t: Arr.D.BT, p: Nat, +P: Nat, +acc: List<&2, U32>) -> {BL.app(WL(t, p, P), Con{MB(t, Nat.add(P, p)), acc}) == BL.app(WL(t, 1n+p, P), acc) : List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => Con{MB(t, z), acc}, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P))
    case 1n+(+q):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{MB(t, P), l}, BL.app(WL(t, q, 1n+P), Con{MB(t, Nat.add(P, 1n+q)), acc}), BL.app(WL(t, 1n+q, 1n+P), acc),
        Equal.trans(List<&2, U32>, BL.app(WL(t, q, 1n+P), Con{MB(t, Nat.add(P, 1n+q)), acc}), BL.app(WL(t, q, 1n+P), Con{MB(t, 1n+Nat.add(P, q)), acc}), BL.app(WL(t, 1n+q, 1n+P), acc),
          Equal.cong(Nat, List<&2, U32>, z => BL.app(WL(t, q, 1n+P), Con{MB(t, z), acc}), Nat.add(P, 1n+q), 1n+Nat.add(P, q), Arr.C4.Nat.add_succ(P, q)),
          wl.snoc(t, q, 1n+P, acc)))

# the descending read is the ascending list
def WDA(+t: Arr.D.BT, +P: Nat, k: Nat, +acc: List<&2, U32>) -> {WD(t, k, P, acc) == BL.app(WL(t, k, P), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{MB(t, Nat.add(P, p)), acc}
      Equal.trans(List<&2, U32>, WD(t, p, P, c), BL.app(WL(t, p, P), c), BL.app(WL(t, 1n+p, P), acc), WDA(t, P, p, c), wl.snoc(t, p, P, acc))

def RSW(+t: Arr.D.BT, K: Nat, +pos: U32, +hK: {U32.to_nat(pos) == K : Nat}) -> {BL.unpack_list(BL.unpack_go(K, (Arr.AR.toArr(t), []), (pos - 1 : U32))) == WL(t, K, 0n) : List<&2, U32>}:
  match K:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, BL.unpack_list(BL.unpack_go(1n+p, (Arr.AR.toArr(t), []), (pos - 1 : U32))), WD(t, 1n+p, 0n, []), WL(t, 1n+p, 0n),
        Equal.cong(Array<U32> & List<&2, U32>, List<&2, U32>, r => BL.unpack_list(r), BL.unpack_go(1n+p, (Arr.AR.toArr(t), []), (pos - 1 : U32)), (Arr.AR.toArr(t), WD(t, 1n+p, 0n, [])), UGB(t, 0n, p, [], (pos - 1 : U32), Lk.dec.ok(pos, p, hK))),
        Equal.trans(List<&2, U32>, WD(t, 1n+p, 0n, []), BL.app(WL(t, 1n+p, 0n), []), WL(t, 1n+p, 0n), WDA(t, 0n, 1n+p, []), Lk.app.nil(WL(t, 1n+p, 0n))))

# unpack(toArr(t), n) is the first n bytes of t
def UNW(+t: Arr.D.BT, +n: U32) -> {BL.unpack(Arr.AR.toArr(t), n) == WL(t, U32.to_nat(n), 0n) : List<&2, U32>}:
  RSW(t, U32.to_nat(n), n, {==})

def WL.len(+t: Arr.D.BT, k: Nat, +P: Nat) -> {Pk.lenn(WL(t, k, P)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(WL(t, p, 1n+P)), p, WL.len(t, p, 1n+P))

# position i of WL(t, k, P0) is byte P0 + i
def WL.at(+t: Arr.D.BT, k: Nat, +P0: Nat, i: Nat, +hi: {Nat.is_lt(i, k) == True{} : Bool}) -> {Lk.at(WL(t, k, P0), i) == MB(t, Nat.add(P0, i)) : U32}:
  match k i:
    case 0n j:
      Arr.C1.Bool.clash.ft({Lk.at(WL(t, 0n, P0), j) == MB(t, Nat.add(P0, j)) : U32}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Arr.V.Lt.no0(j)), hi))
    case 1n+(+p) 0n:
      Equal.trans(U32, U32.and(MB(t, P0), 255), MB(t, P0), MB(t, Nat.add(P0, 0n)), MB.b(t, P0), Equal.cong(Nat, U32, z => MB(t, z), P0, Nat.add(P0, 0n), Equal.sym(Nat, Nat.add(P0, 0n), P0, Arr.C4.Nat.add_zero(P0))))
    case 1n+(+p) 1n+(+q):
      Equal.trans(U32, Lk.at(WL(t, p, 1n+P0), q), MB(t, Nat.add(1n+P0, q)), MB(t, Nat.add(P0, 1n+q)), WL.at(t, p, 1n+P0, q, hi), Equal.cong(Nat, U32, z => MB(t, z), 1n+Nat.add(P0, q), Nat.add(P0, 1n+q), Equal.sym(Nat, Nat.add(P0, 1n+q), 1n+Nat.add(P0, q), Arr.C4.Nat.add_succ(P0, q))))

# Reads within xs
# ---------------
# xs = WL(t, |xs|, 0): the window's first |xs| bytes

# byte P of the window is the packed archive's
def SPW(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +P: Nat, +hp: {Nat.is_lt(P, Pk.lenn(xs)) == True{} : Bool}) -> {Pk.Sp(Lk.rev_onto(xs, []), P) == MB(t, P) : U32}:
  Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), P), Lk.at(xs, P), MB(t, P), Lk.at.ro(xs, [], P),
    Equal.trans(U32, Lk.at(xs, P), Lk.at(WL(t, Pk.lenn(xs), 0n), P), MB(t, P), Equal.cong(List<&2, U32>, U32, l => Lk.at(l, P), xs, WL(t, Pk.lenn(xs), 0n), Equal.sym(List<&2, U32>, WL(t, Pk.lenn(xs), 0n), xs, ht)),
      WL.at(t, Pk.lenn(xs), 0n, P, hp)))

# a byte of xs read at P
def RDU(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Pk.lenn(xs)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Pk.Sp(Lk.rev_onto(xs, []), P)) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), MB(t, P)), (Arr.AR.toArr(t), Pk.Sp(Lk.rev_onto(xs, []), P)), BAM(t, j, P, hj),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), z), MB(t, P), Pk.Sp(Lk.rev_onto(xs, []), P), Equal.sym(U32, Pk.Sp(Lk.rev_onto(xs, []), P), MB(t, P), SPW(t, xs, ht, P, hp))))

# a byte of Z, after pre in xs, as MB
def BYT(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +i: Nat, +hi: {Nat.is_lt(Nat.add(Pk.lenn(pre), i), Pk.lenn(xs)) == True{} : Bool}) -> {MB(t, Nat.add(Pk.lenn(pre), i)) == Lk.at(Z, i) : U32}:
  Equal.trans(U32, MB(t, Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), Lk.at(Z, i), Equal.sym(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), MB(t, Nat.add(Pk.lenn(pre), i)), SPW(t, xs, ht, Nat.add(Pk.lenn(pre), i), hi)), T5.SPXh(xs, pre, Z, hx, i))

# a run of k bytes from P, within xs: P + k <= |xs|
def in1(+P: Nat, +p: Nat, +X: Nat, +hb: {Nat.is_lt(Nat.add(P, 1n+p), 1n+X) == True{} : Bool}) -> {Nat.is_lt(P, X) == True{} : Bool}:
  Arr.V.Lt.mono(P, p, X, Nt.ab.lt(P, p, 1n+X, hb))

# below |xs| is below the U32 bound
def XB(+d: Nat, +xs: List<&2, U32>, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +Y: Nat, +h: {Nat.is_lt(Y, 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Nat.is_lt(Y, Lk.Bd(d)) == True{} : Bool}:
  Arr.BP.lt.trans(Y, 1n+Pk.lenn(xs), Lk.Bd(d), h, hw)

# hs_loop reads k characters from P
def HSL(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +acc: String, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.hs_loop(k, Ustar.Hs2{Arr.AR.toArr(t), acc}, j) == Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(Lk.rev_onto(xs, []), k, P, acc)} : Ustar.Hs2}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +rs = Lk.rev_onto(xs, [])
      +c : String = SCon{Chr{Pk.Sp(rs, P)}, acc}
      +hp = in1(P, p, Pk.lenn(xs), hb)
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(p, Ustar.hs_cons(Words.byte_at(Arr.AR.toArr(t), j), acc), (j + 1 : U32)), Ustar.hs_loop(p, Ustar.hs_cons((Arr.AR.toArr(t), Pk.Sp(rs, P)), acc), (j + 1 : U32)), Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(rs, p, 1n+P, c)},
        Equal.cong(Array<U32> & U32, Ustar.Hs2, r => Ustar.hs_loop(p, Ustar.hs_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.Sp(rs, P)), RDU(t, xs, ht, j, P, hj, hp)),
        HSL(d, h2, xs, t, ht, hw, p, 1n+P, c, (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, XB(d, xs, hw, 1n+P, hp)), Nt.ab.lt(P, p, 1n+Pk.lenn(xs), hb)))

# hk_loop sums k bytes from P
def HKL(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +s: U32, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.hk_loop(k, Ustar.Hk{Arr.AR.toArr(t), s}, j) == Ustar.Hk{Arr.AR.toArr(t), T5.sumP(k, Lk.rev_onto(xs, []), P, s)} : Ustar.Hk}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +rs = Lk.rev_onto(xs, [])
      +v = Pk.Sp(rs, P)
      +hp = in1(P, p, Pk.lenn(xs), hb)
      Equal.trans(Ustar.Hk, Ustar.hk_loop(p, Ustar.hk_add(Words.byte_at(Arr.AR.toArr(t), j), s), (j + 1 : U32)), Ustar.hk_loop(p, Ustar.hk_add((Arr.AR.toArr(t), v), s), (j + 1 : U32)), Ustar.Hk{Arr.AR.toArr(t), T5.sumP(p, rs, 1n+P, (s + v : U32))},
        Equal.cong(Array<U32> & U32, Ustar.Hk, r => Ustar.hk_loop(p, Ustar.hk_add(r, s), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), v), RDU(t, xs, ht, j, P, hj, hp)),
        HKL(d, h2, xs, t, ht, hw, p, 1n+P, (s + v : U32), (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, XB(d, xs, hw, 1n+P, hp)), Nt.ab.lt(P, p, 1n+Pk.lenn(xs), hb)))

# Words
# -----

# hz_loop's flag over k words from Q
def HZm(+t: Arr.D.BT, k: Nat, z: Bool, +Q: Nat) -> Bool:
  match k:
    case 0n:
      z
    case 1n+p:
      HZm(t, p, Bool.and(z, U32.is_eq(WT(t, Q), 0)), 1n+Q)

def HZL(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, k: Nat, +z: Bool, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hb: {Nat.is_lt(Nat.add(Q, k), Arr.AR.P2(d)) == True{} : Bool}) -> {Ustar.hz_loop(k, Ustar.Hz{Arr.AR.toArr(t), z}, q) == Ustar.Hz{Arr.AR.toArr(t), HZm(t, k, z, Q)} : Ustar.Hz}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +W = WT(t, Q)
      +eg = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.D.bt.get(t, q)), (Arr.AR.toArr(t), W), GG(t, q),
        Equal.cong(U32, Array<U32> & U32, x => (Arr.AR.toArr(t), Arr.D.bt.get(t, x)), q, U32.from_nat(Q), Equal.sym(U32, U32.from_nat(Q), q, Nt.hfl(q, Q, hq))))
      +hs = T4.lt.dd(1n+Q, Arr.AR.P2(d), Nt.ab.s(Q, p, Arr.AR.P2(d), hb))
      Equal.trans(Ustar.Hz, Ustar.hz_loop(p, Ustar.hz_at(Array.get(U32, Arr.AR.toArr(t), q), z), (q + 1 : U32)), Ustar.hz_loop(p, Ustar.hz_at((Arr.AR.toArr(t), W), z), (q + 1 : U32)), Ustar.Hz{Arr.AR.toArr(t), HZm(t, p, Bool.and(z, U32.is_eq(W, 0)), 1n+Q)},
        Equal.cong(Array<U32> & U32, Ustar.Hz, r => Ustar.hz_loop(p, Ustar.hz_at(r, z), (q + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), W), eg),
        HZL(d, h2, t, p, Bool.and(z, U32.is_eq(W, 0)), (q + 1 : U32), 1n+Q, Lk.succ.ok(d, h2, q, Q, hq, hs), Nt.ab.lt(Q, p, Arr.AR.P2(d), hb)))

def HZ.ff(+t: Arr.D.BT, k: Nat, +Q: Nat) -> {HZm(t, k, False{}, Q) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      HZ.ff(t, p, 1n+Q)

# a nonzero word m words in
def HZ.f(+t: Arr.D.BT, k: Nat, +z: Bool, +Q: Nat, m: Nat, +hm: {Nat.is_lt(m, k) == True{} : Bool}, +hw: {U32.is_eq(WT(t, Nat.add(Q, m)), 0) == False{} : Bool}) -> {HZm(t, k, z, Q) == False{} : Bool}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({HZm(t, 0n, z, Q) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Arr.V.Lt.no0(m)), hm))
    case 1n+(+p):
      match m:
        case 0n:
          +hw0 = Equal.trans(Bool, U32.is_eq(WT(t, Q), 0), U32.is_eq(WT(t, Nat.add(Q, 0n)), 0), False{}, Equal.cong(Nat, Bool, x => U32.is_eq(WT(t, x), 0), Q, Nat.add(Q, 0n), Equal.sym(Nat, Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Q))), hw)
          %Equal.sym(Bool, U32.is_eq(WT(t, Q), 0), False{}, hw0) : {HZm(t, p, Bool.and(z, _), 1n+Q) == False{} : Bool}
          %Equal.sym(Bool, Bool.and(z, False{}), False{}, T4.and.f(z)) : {HZm(t, p, _, 1n+Q) == False{} : Bool}
          HZ.ff(t, p, 1n+Q)
        case 1n+(+n):
          +hw1 = Equal.trans(Bool, U32.is_eq(WT(t, Nat.add(1n+Q, n)), 0), U32.is_eq(WT(t, Nat.add(Q, 1n+n)), 0), False{}, Equal.cong(Nat, Bool, x => U32.is_eq(WT(t, x), 0), 1n+Nat.add(Q, n), Nat.add(Q, 1n+n), Equal.sym(Nat, Nat.add(Q, 1n+n), 1n+Nat.add(Q, n), Arr.C4.Nat.add_succ(Q, n))), hw)
          HZ.f(t, p, Bool.and(z, U32.is_eq(WT(t, Q), 0)), 1n+Q, n, hm, hw1)
