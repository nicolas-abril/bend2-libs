# Array.get on the array of ANY mirror tree t (perfect or not): the array
# back, and D.bt.get(t, i), which mirrors Array.get step by step. And every
# array is the array of a mirror tree (TOFS).
import Base
import ./array.bend as Arr

# Array.size: the tree, and D.bt.size (the left spine)
def gsize(+t: Arr.D.BT) -> {Array.size(U32, Arr.AR.toArr(t)) == (Arr.AR.toArr(t), Arr.D.bt.size(t)) : Array<U32> & U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Array.size.node(U32, Arr.AR.toArr(r), q), Array.size(U32, Arr.AR.toArr(l)), (Arr.AR.toArr(l), Arr.D.bt.size(l)), gsize(l))

# Array.get.go is D.bt.get.go
def ggo(+t: Arr.D.BT, +n: U32, +i: U32, z: Bool) -> {Array.get.go(U32, Arr.AR.toArr(t), n, i, z) == (Arr.AR.toArr(t), Arr.D.bt.get.go(t, n, i, z)) : Array<U32> & U32}:
  match t z:
    case Arr.BTL{+x} zz:
      {==}
    case Arr.BTN{+l, +r} True{}:
      +h = U32.shr(n)
      +z2 = U32.is_lt(i, U32.shr(h))
      Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Array.swap.lo(U32, Arr.AR.toArr(r), q), Array.get.go(U32, Arr.AR.toArr(l), h, i, z2), (Arr.AR.toArr(l), Arr.D.bt.get.go(l, h, i, z2)), ggo(l, h, i, z2))
    case Arr.BTN{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +z2 = U32.is_lt(j, U32.shr(h))
      Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Array.swap.hi(U32, Arr.AR.toArr(l), q), Array.get.go(U32, Arr.AR.toArr(r), h, j, z2), (Arr.AR.toArr(r), Arr.D.bt.get.go(r, h, j, z2)), ggo(r, h, j, z2))

# Array.get on toArr(t) reads D.bt.get(t, i) and gives the array back
def gget(+t: Arr.D.BT, +i: U32) -> {Array.get(U32, Arr.AR.toArr(t), i) == (Arr.AR.toArr(t), Arr.D.bt.get(t, i)) : Array<U32> & U32}:
  +n = Arr.D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  +z = U32.is_lt(j, U32.shr(n))
  Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), Array.get.go(U32, Arr.AR.toArr(t), n, j, z), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Array.get.at(U32, i, q), Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), n), gsize(t)),
    ggo(t, n, j, z))

# Array.swap.go's new tree (the old leaf is D.bt.get.go's)
def bt.sw(t: Arr.D.BT, +n: U32, +i: U32, +v: U32, z: Bool) -> Arr.D.BT:
  match t z:
    case Arr.BTL{x} zz:
      Arr.BTL{v}
    case Arr.BTN{l, r} True{}:
      +h = U32.shr(n)
      Arr.BTN{bt.sw(l, h, i, v, U32.is_lt(i, U32.shr(h))), r}
    case Arr.BTN{l, r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Arr.BTN{l, bt.sw(r, h, j, v, U32.is_lt(j, U32.shr(h)))}

def gsw(+t: Arr.D.BT, +n: U32, +i: U32, +v: U32, z: Bool) -> {Array.swap.go(U32, Arr.AR.toArr(t), n, i, v, z) == (Arr.AR.toArr(bt.sw(t, n, i, v, z)), Arr.D.bt.get.go(t, n, i, z)) : Array<U32> & U32}:
  match t z:
    case Arr.BTL{+x} zz:
      {==}
    case Arr.BTN{+l, +r} True{}:
      +h = U32.shr(n)
      +z2 = U32.is_lt(i, U32.shr(h))
      Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Array.swap.lo(U32, Arr.AR.toArr(r), q), Array.swap.go(U32, Arr.AR.toArr(l), h, i, v, z2), (Arr.AR.toArr(bt.sw(l, h, i, v, z2)), Arr.D.bt.get.go(l, h, i, z2)), gsw(l, h, i, v, z2))
    case Arr.BTN{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +z2 = U32.is_lt(j, U32.shr(h))
      Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Array.swap.hi(U32, Arr.AR.toArr(l), q), Array.swap.go(U32, Arr.AR.toArr(r), h, j, v, z2), (Arr.AR.toArr(bt.sw(r, h, j, v, z2)), Arr.D.bt.get.go(r, h, j, z2)), gsw(r, h, j, v, z2))

# the tree Array.set makes of toArr(t)
def bset(+t: Arr.D.BT, +i: U32, +v: U32) -> Arr.D.BT:
  +n = Arr.D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  bt.sw(t, n, j, v, U32.is_lt(j, U32.shr(n)))

# Array.set on toArr(t), for any t
def gset(+t: Arr.D.BT, +i: U32, +v: U32) -> {Array.set(U32, Arr.AR.toArr(t), i, v) == Arr.AR.toArr(bset(t, i, v)) : Array<U32>}:
  +n = Arr.D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  +z = U32.is_lt(j, U32.shr(n))
  Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, v), Array.set.fin(U32, Array.swap.go(U32, Arr.AR.toArr(t), n, j, v, z)), Arr.AR.toArr(bset(t, i, v)),
    Equal.cong(Array<U32> & U32, Array<U32>, q => Array.set.fin(U32, Array.swap.at(U32, i, v, q)), Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), n), gsize(t)),
    Equal.cong(Array<U32> & U32, Array<U32>, q => Array.set.fin(U32, q), Array.swap.go(U32, Arr.AR.toArr(t), n, j, v, z), (Arr.AR.toArr(bt.sw(t, n, j, v, z)), Arr.D.bt.get.go(t, n, j, z)), gsw(t, n, j, v, z)))

# Any array is a tree
# -------------------

# an array is the tree it is built as
def TN2(+tl: Arr.D.BT, -l: Array<U32>, +el: {Arr.AR.toArr(tl) == l : Array<U32>}, -r: Array<U32>, sr: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == r : Array<U32>}>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ANode{l, r} : Array<U32>}>:
  match sr:
    case (+tr, +er):
      (Arr.BTN{tl, tr}, Equal.trans(Array<U32>, ANode{Arr.AR.toArr(tl), Arr.AR.toArr(tr)}, ANode{l, Arr.AR.toArr(tr)}, ANode{l, r},
        Equal.cong(Array<U32>, Array<U32>, x => ANode{x, Arr.AR.toArr(tr)}, Arr.AR.toArr(tl), l, el),
        Equal.cong(Array<U32>, Array<U32>, x => ANode{l, x}, Arr.AR.toArr(tr), r, er)))

def TN1(-l: Array<U32>, -r: Array<U32>, sl: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == l : Array<U32>}>, sr: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == r : Array<U32>}>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == ANode{l, r} : Array<U32>}>:
  match sl:
    case (+tl, +el):
      TN2(tl, l, el, r, sr)

def TOFS(a: Array<U32>) -> Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>:
  match a:
    case ALeaf{+x}:
      (Arr.BTL{x}, {==})
    case ANode{l, r}:
      TN1(l, r, TOFS(l), TOFS(r))
