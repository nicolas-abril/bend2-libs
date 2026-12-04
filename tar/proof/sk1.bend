# tar's pure world reads appended bytes (tar/core.bend rb_go, from byte 0
# up, reversed onto out) as the proven model reads a Sink (roundtrip.bend
# sink_onto / unpack_go, from pos - 1 down): SK, for any array. An array
# is a tree: MIR mirrors it as toArr(t) for a Data tree t, Array.get of
# toArr(t) is D.bt.get (GG), so byte j is BV(t, j) (BA), and byte P of a
# Nat position is BN(t, P). Both reads list the bytes 0 .. pos - 1 (LA).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/l0loop.bend as L0l
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar4.bend as T4
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../core.bend as Tar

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

# Bytes
# -----

# byte j of toArr(t), as Words.byte_at computes it
def BV(+t: Arr.D.BT, +j: U32) -> U32:
  U32.and(U32.shrn(Arr.D.bt.get(t, U32.shrn(j, 2n)), U32.to_nat(U32.shln(U32.and(j, 3), 3n))), 255)

def BA(+t: Arr.D.BT, +j: U32) -> {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), BV(t, j)) : Array<U32> & U32}:
  +q = U32.shrn(j, 2n)
  +sh = U32.shln(U32.and(j, 3), 3n)
  Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, sh), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.D.bt.get(t, q)), GG(t, q))

# byte P, P a Nat
def BN(+t: Arr.D.BT, +P: Nat) -> U32:
  BV(t, U32.from_nat(P))

def BAN(+t: Arr.D.BT, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}) -> {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), BN(t, P)) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), BV(t, j)), (Arr.AR.toArr(t), BN(t, P)), BA(t, j),
    Equal.cong(U32, Array<U32> & U32, x => (Arr.AR.toArr(t), BV(t, x)), j, U32.from_nat(P), Equal.sym(U32, U32.from_nat(P), j, L0l.hfl(j, P, hj))))

# The two reads
# -------------

# bytes P .. P + k - 1, in order
def LA(+t: Arr.D.BT, k: Nat, +P: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{BN(t, P), LA(t, p, 1n+P)}

# bytes P + k - 1 down to P onto acc (unpack_go's list)
def UD(+t: Arr.D.BT, k: Nat, +P: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      UD(t, p, P, Con{BN(t, Nat.add(P, p)), acc})

# p + 1 below 2^32
def suc(+p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h1: {Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, Lk.one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# bound facts restated over a variable bound (no conversion near 2^32)
def bsh(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(1n+Nat.add(P, p), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+P, p), B) == True{} : Bool}:
  h

def add0l(+K: Nat, +B: Nat, +h: {Nat.is_lt(K, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(0n, K), B) == True{} : Bool}:
  h

# rb_go reads k bytes up from P (below 2^32)
def RBG(+t: Arr.D.BT, k: Nat, +P: Nat, +out: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), out}, j) == Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(LA(t, k, P), out)} : Tar.Rb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{BN(t, P), out}
      Equal.trans(Tar.Rb, Tar.rb_go(p, Tar.rb_cons(Words.byte_at(Arr.AR.toArr(t), j), out), (j + 1 : U32)), Tar.rb_go(p, Tar.rb_cons((Arr.AR.toArr(t), BN(t, P)), out), (j + 1 : U32)), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(LA(t, p, 1n+P), c)},
        Equal.cong(Array<U32> & U32, Tar.Rb, r => Tar.rb_go(p, Tar.rb_cons(r, out), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), BN(t, P)), BAN(t, j, P, hj)),
        RBG(t, p, 1n+P, c, (j + 1 : U32), suc(j, P, hj, T4.ab.s(P, p, Arr.C4.Nat.up(32n, 1n), hb)), bsh(P, p, Arr.C4.Nat.up(32n, 1n), T4.ab.lt(P, p, Arr.C4.Nat.up(32n, 1n), hb))))

# unpack_go reads 1 + p bytes down from P + p
def UGB(+t: Arr.D.BT, +P: Nat, p: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == Nat.add(P, p) : Nat}) -> {R.unpack_go(1n+p, (Arr.AR.toArr(t), acc), j) == (Arr.AR.toArr(t), UD(t, 1n+p, P, acc)) : Array<U32> & List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => R.unpack_put(r, acc), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), BN(t, Nat.add(P, 0n))), BAN(t, j, Nat.add(P, 0n), hj))
    case 1n+(+q):
      +X = Nat.add(P, 1n+q)
      +c : List<&2, U32> = Con{BN(t, X), acc}
      +hj2 = Equal.trans(Nat, U32.to_nat(j), X, 1n+Nat.add(P, q), hj, Arr.C4.Nat.add_succ(P, q))
      Equal.trans(Array<U32> & List<&2, U32>, R.unpack_go(1n+q, R.unpack_put(Words.byte_at(Arr.AR.toArr(t), j), acc), (j - 1 : U32)), R.unpack_go(1n+q, (Arr.AR.toArr(t), c), (j - 1 : U32)), (Arr.AR.toArr(t), UD(t, 1n+q, P, c)),
        Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => R.unpack_go(1n+q, R.unpack_put(r, acc), (j - 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), BN(t, X)), BAN(t, j, X, hj)),
        UGB(t, P, q, c, (j - 1 : U32), Lk.dec.ok(j, Nat.add(P, q), hj2)))

# the last of 1 + p bytes from P goes at the end
def la.snoc(+t: Arr.D.BT, p: Nat, +P: Nat, +acc: List<&2, U32>) -> {T.app(LA(t, p, P), Con{BN(t, Nat.add(P, p)), acc}) == T.app(LA(t, 1n+p, P), acc) : List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => Con{BN(t, z), acc}, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P))
    case 1n+(+q):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{BN(t, P), l}, T.app(LA(t, q, 1n+P), Con{BN(t, Nat.add(P, 1n+q)), acc}), T.app(LA(t, 1n+q, 1n+P), acc),
        Equal.trans(List<&2, U32>, T.app(LA(t, q, 1n+P), Con{BN(t, Nat.add(P, 1n+q)), acc}), T.app(LA(t, q, 1n+P), Con{BN(t, 1n+Nat.add(P, q)), acc}), T.app(LA(t, 1n+q, 1n+P), acc),
          Equal.cong(Nat, List<&2, U32>, z => T.app(LA(t, q, 1n+P), Con{BN(t, z), acc}), Nat.add(P, 1n+q), 1n+Nat.add(P, q), Arr.C4.Nat.add_succ(P, q)),
          la.snoc(t, q, 1n+P, acc)))

# the descending read is the ascending list
def UDA(+t: Arr.D.BT, +P: Nat, k: Nat, +acc: List<&2, U32>) -> {UD(t, k, P, acc) == T.app(LA(t, k, P), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : List<&2, U32> = Con{BN(t, Nat.add(P, p)), acc}
      Equal.trans(List<&2, U32>, UD(t, p, P, c), T.app(LA(t, p, P), c), T.app(LA(t, 1n+p, P), acc), UDA(t, P, p, c), la.snoc(t, p, P, acc))

# sink_onto's list at pos, K = to_nat(pos)
def RS(+t: Arr.D.BT, K: Nat, +pos: U32, +hK: {U32.to_nat(pos) == K : Nat}) -> {R.unpack_list(R.unpack_go(K, (Arr.AR.toArr(t), []), (pos - 1 : U32))) == LA(t, K, 0n) : List<&2, U32>}:
  match K:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, R.unpack_list(R.unpack_go(1n+p, (Arr.AR.toArr(t), []), (pos - 1 : U32))), UD(t, 1n+p, 0n, []), LA(t, 1n+p, 0n),
        Equal.cong(Array<U32> & List<&2, U32>, List<&2, U32>, r => R.unpack_list(r), R.unpack_go(1n+p, (Arr.AR.toArr(t), []), (pos - 1 : U32)), (Arr.AR.toArr(t), UD(t, 1n+p, 0n, [])), UGB(t, 0n, p, [], (pos - 1 : U32), Lk.dec.ok(pos, p, hK))),
        Equal.trans(List<&2, U32>, UD(t, 1n+p, 0n, []), T.app(LA(t, 1n+p, 0n), []), LA(t, 1n+p, 0n), UDA(t, 0n, 1n+p, []), T1.app.nil(LA(t, 1n+p, 0n))))

# The law
# -------

def sk.t(+t: Arr.D.BT, +cap: U32, +pos: U32, +out: List<&2, U32>, +K: Nat, +hK: {U32.to_nat(pos) == K : Nat}) -> {Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), out}, 0) == Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), out)} : Tar.Rb}:
  +hb = add0l(K, Arr.C4.Nat.up(32n, 1n), T2.lt.sub(K, U32.to_nat(pos), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, U32.to_nat(pos), K, hK), T2.u.val(pos)))
  +eS = Equal.trans(List<&2, U32>, R.unpack_list(R.unpack_go(U32.to_nat(pos), (Arr.AR.toArr(t), []), (pos - 1 : U32))), R.unpack_list(R.unpack_go(K, (Arr.AR.toArr(t), []), (pos - 1 : U32))), LA(t, K, 0n),
    Equal.cong(Nat, List<&2, U32>, k => R.unpack_list(R.unpack_go(k, (Arr.AR.toArr(t), []), (pos - 1 : U32))), U32.to_nat(pos), K, hK), RS(t, K, pos, hK))
  Equal.trans(Tar.Rb, Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), out}, 0), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(LA(t, K, 0n), out)}, Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), out)},
    Equal.trans(Tar.Rb, Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), out}, 0), Tar.rb_go(K, Tar.Rb{Arr.AR.toArr(t), out}, 0), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(LA(t, K, 0n), out)},
      Equal.cong(Nat, Tar.Rb, k => Tar.rb_go(k, Tar.Rb{Arr.AR.toArr(t), out}, 0), U32.to_nat(pos), K, hK),
      RBG(t, K, 0n, out, 0, {==}, hb)),
    Equal.cong(List<&2, U32>, Tar.Rb, l => Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(l, out)}, LA(t, K, 0n), R.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), Equal.sym(List<&2, U32>, R.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), LA(t, K, 0n), eS)))

# SK on a mirrored array
def SK.t(+t: Arr.D.BT, +cap: U32, +pos: U32, +out: List<&2, U32>) -> {Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), out}, 0) == Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), out)} : Tar.Rb}:
  sk.t(t, cap, pos, out, U32.to_nat(pos), {==})

def sk.m(-a: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +cap: U32, +pos: U32, +out: List<&2, U32>) -> {Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, out}, 0) == Tar.Rb{a, Lk.rev_onto(R.sink_onto(Words.Sink{a, cap, pos}, []), out)} : Tar.Rb}:
  match r:
    case (+t, +e):
      %e : {Tar.rb_go(U32.to_nat(pos), Tar.Rb{_, out}, 0) == Tar.Rb{_, Lk.rev_onto(R.sink_onto(Words.Sink{_, cap, pos}, []), out)} : Tar.Rb}
      SK.t(t, cap, pos, out)

# rb_go over a Sink's bytes is sink_onto, for any array
def SK(a: Array<U32>, +cap: U32, +pos: U32, +out: List<&2, U32>) -> {Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, out}, 0) == Tar.Rb{a, Lk.rev_onto(R.sink_onto(Words.Sink{a, cap, pos}, []), out)} : Tar.Rb}:
  sk.m(a, MIR(a), cap, pos, out)
