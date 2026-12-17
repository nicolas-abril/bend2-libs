# gralha-bignum decimal text: naturals shown and read in base 10.
#
# Both split a number in halves by the powers P_j = 10^(9 2^j): show
# divides by P_j (the remainder padded to its digits), read multiplies the
# upper half by P_j (Karatsuba above its threshold). Pieces of 32 chunks of
# 9 digits (288 digits) go a chunk at a time through one-limb operations.
import Base
import ./nat.bend as N

# 10^9
def chunk() -> U32:
  1000000000

# 2^leaf_levels() chunks in a base case
def leaf_levels() -> Nat:
  5n

def leaf_chunks() -> U32:
  32

def sq.go(f: Nat, x: N.Big) -> N.Big:
  match f:
    case 0n:
      x
    case 1n+p:
      sq.go(p, N.sqr(x))

# Powers
# ------

type Pows is Type:
  Pows{ps: List<N.Big>, k: Nat}

type PT is Type:
  PT{sq: N.Big, p: N.Big, more: Bool}

def pows.flag(+n: U32, sq: N.Big, r: N.Big & U32) -> PT:
  (p, +m) = r
  PT{sq, p, U32.is_lt((m + m - 1 : U32), (n + 1 : U32))}

def pows.mk(+n: U32, r: N.Big & N.Big) -> PT:
  (sq, p) = r
  pows.flag(n, sq, N.size(p))

def pows.top(ps: List<N.Big>, +k: Nat, r: PT) -> Pows:
  PT{sq, p, more} = r
  Pows{p <> ps, (1n + k : Nat)}

# [P_K, ..., P_5]: up from P_5 while P_K's square may not pass n limbs
def pows.go(f: Nat, +n: U32, ps: List<N.Big>, +k: Nat, t: PT) -> Pows:
  match f t:
    case 1n+q PT{sq, p, True{}}:
      pows.go(q, n, p <> ps, (1n + k : Nat), pows.mk(n, N.sqr_keep(sq)))
    case _ r:
      pows.top(ps, k, r)

def pows(+n: U32) -> Pows:
  pows.go(64n, n, [], 0n, pows.mk(n, N.sqr_keep(sq.go(leaf_levels(), N.from_u32(chunk())))))

# [P_K, ..., P_5] for K = 5 + k - 1
def pows_k.go(f: Nat, ps: List<N.Big>, r: N.Big & N.Big) -> List<N.Big>:
  match f:
    case 0n:
      ps
    case 1n+q:
      (sq, p) = r
      pows_k.go(q, p <> ps, N.sqr_keep(sq))

def pows_k(k: Nat) -> List<N.Big>:
  pows_k.go(k, [], N.sqr_keep(sq.go(leaf_levels(), N.from_u32(chunk()))))

# Show
# ----

# 9 digits of c, before acc
def digits(f: Nat, +c: U32, acc: String) -> String:
  match f:
    case 0n:
      acc
    case 1n+p:
      digits(p, (c / 10 : U32), SCon{Chr{((c % 10 : U32) + 48 : U32)}, acc})

type Out is Type:
  Out{x: N.Big, s: String}

def leaf.at(acc: String, r: N.Big & U32) -> Out:
  (q, +c) = r
  Out{q, digits(9n, c, acc)}

# the n chunks of x, 9 digits each, before acc
def leaf.go(n: Nat, o: Out) -> Out:
  match n o:
    case 0n _:
      o
    case 1n+p Out{x, acc}:
      leaf.go(p, leaf.at(acc, N.divmod_u32(x, chunk())))

def leaf.s(r: Out) -> String:
  Out{x, s} = r
  s

type T is Type:
  T{x: N.Big, h: List<N.Big>, s: String, pw: List<N.Big>}

def show.split(h: List<N.Big>, acc: String, rest: List<N.Big>, r: N.DivMod) -> T:
  N.DivMod{q, r2, p} = r
  T{r2, q <> p <> h, acc, rest}

def show.mid(t: T) -> T:
  match t:
    case T{x, Con{q, h}, acc, pw}:
      T{q, h, acc, pw}
    case T{x, Nil{}, acc, pw}:
      T{x, [], acc, pw}

def show.pop(t: T) -> T:
  match t:
    case T{x, Con{p, h}, acc, pw}:
      T{x, h, acc, p <> pw}
    case T{x, Nil{}, acc, pw}:
      T{x, [], acc, pw}

def show.leaf(+n: U32, h: List<N.Big>, pw: List<N.Big>, r: Out) -> T:
  Out{x, acc} = r
  T{x, h, acc, pw}

# the n chunks of t's x, 9 digits each, before its string
def show.go(+f: Nat, +n: U32, t: T) -> T:
  match f t:
    case 1n+g T{x, h, acc, Con{pw, rest}}:
      +m = U32.shr(n)
      show.pop(show.go(g, m, show.mid(show.go(g, m, show.split(h, acc, rest, N.divmod_by(x, pw))))))
    case 1n+p T{x, h, acc, Nil{}}:
      show.leaf(n, h, [], leaf.go(U32.to_nat(n), Out{x, acc}))
    case 0n r:
      r

# the string less its leading zeros (one left for zero)
def strip(s: String) -> String:
  match s:
    case SCon{Chr{48}, SCon{c, t}}:
      strip(SCon{c, t})
    case r:
      r

def show.t(r: T) -> String:
  T{x, h, s, pw} = r
  s

def show.big(x: N.Big, r: Pows) -> String:
  Pows{ps, +k} = r
  strip(show.t(show.go((k + 8n : Nat), U32.shln(leaf_chunks(), k), T{x, [], "", ps})))

def show.small(+n: U32, x: N.Big, small: Bool) -> String:
  match small:
    case True{}:
      strip(leaf.s(leaf.go(U32.to_nat((n + n / 8 + 1 : U32)), Out{x, ""})))
    case False{}:
      show.big(x, pows(n))

def show.n(r: N.Big & U32) -> String:
  (x, +n) = r
  show.small(n, x, U32.is_lt(n, 24))

# x in decimal
def show(x: N.Big) -> String:
  show.n(N.size(x))

# Read
# ----

type HL is Type:
  HL{ch: Array<U32>, v: N.Big}

def horner.at(v: N.Big, r: Array<U32> & U32) -> HL:
  (ch, +c) = r
  HL{ch, N.add_u32(N.mul_u32(v, chunk()), c)}

# v from n chunks at j, j - 1, ...
def horner(n: Nat, +j: U32, h: HL) -> HL:
  match n h:
    case 0n _:
      h
    case 1n+p HL{ch, v}:
      horner(p, (j - 1 : U32), horner.at(v, Array.get(U32, ch, j)))

type S is Type:
  S{ch: Array<U32>, i: U32, st: List<N.Big>, pw: List<N.Big>}

def read.leaf(+n: U32, +i: U32, st: List<N.Big>, r: HL) -> S:
  HL{ch, v} = r
  S{ch, (i + n : U32), v <> st, []}

def read.comb2(ch: Array<U32>, +i: U32, st: List<N.Big>, pw: List<N.Big>, hi: N.Big, lo: N.Big, r: N.Big & N.Big) -> S:
  (p1, p2) = r
  S{ch, i, N.add(N.mul(hi, p1), lo) <> st, p2 <> pw}

# the top two values v1 v0 and the power p below them: v1 p + v0
def read.comb(s: S) -> S:
  match s:
    case S{ch, i, Con{hi, Con{lo, Con{p, st}}}, pw}:
      read.comb2(ch, i, st, pw, hi, lo, N.clone(p))
    case r:
      r

# the value of n chunks from i, pushed
def read.go(+f: Nat, +n: U32, s: S) -> S:
  match f s:
    case 1n+g S{ch, +i, st, Con{pw, rest}}:
      +m = U32.shr(n)
      read.comb(read.go(g, m, read.go(g, m, S{ch, i, pw <> st, rest})))
    case 1n+g S{ch, +i, st, Nil{}}:
      read.leaf(n, i, st, horner(U32.to_nat(n), (i + n - 1 : U32), HL{ch, N.zero()}))
    case 0n r:
      r

type Pa is Type:
  Pa{a: Array<U32>, cur: U32, ok: Bool}

def parse.put(a: Array<U32>, +v: U32, +at: U32, ok: Bool, z: Bool) -> Pa:
  match z:
    case True{}:
      Pa{Array.set(U32, a, at, v), 0, ok}
    case False{}:
      Pa{a, v, ok}

# the digits into chunks of 9, rem the digits left
def parse.go(s: String, +rem: U32, p: Pa) -> Pa:
  match s p:
    case SNil{} _:
      p
    case SCon{Chr{+c}, t} Pa{a, +cur, ok}:
      +d = (c - 48 : U32)
      +r = (rem - 1 : U32)
      parse.go(t, r, parse.put(a, (cur * 10 + d : U32), (r / 9 : U32), Bool.and(ok, (d < 10 : U32)), U32.is_zero((r % 9 : U32))))

# the levels k with 32 2^k chunks at least n
def levels(f: Nat, +n: U32, +c: U32, +k: Nat, more: Bool) -> Nat:
  match f more:
    case 1n+p True{}:
      levels(p, n, (c + c : U32), (1n + k : Nat), U32.is_lt((c + c : U32), n))
    case _ _:
      k

def read.top(s: S) -> N.Big:
  match s:
    case S{ch, i, Con{v, st}, pw}:
      v
    case S{ch, i, Nil{}, pw}:
      N.zero()

def read.ok(+k: Nat, r: Pa) -> Maybe<N.Big>:
  Pa{a, c, ok} = r
  match ok:
    case True{}:
      Some{read.top(read.go((k + 8n : Nat), U32.shln(leaf_chunks(), k), S{a, 0, [], pows_k(k)}))}
    case False{}:
      None{}

def read.n(+s: String, +n: U32, +k: Nat, empty: Bool) -> Maybe<N.Big>:
  match empty:
    case True{}:
      None{}
    case False{}:
      read.ok(k, parse.go(s, n, Pa{Array.new(U32, (5n + k : Nat), 0), 0, True{}}))

def read.len(+s: String, +n: U32) -> Maybe<N.Big>:
  +c = ((n + 8 : U32) / 9 : U32)
  read.n(s, n, levels(32n, c, leaf_chunks(), 0n, U32.is_lt(leaf_chunks(), c)), U32.is_zero(n))

# the natural that s spells in decimal (digits only, at least one)
def read(+s: String) -> Maybe<N.Big>:
  read.len(s, U32.from_nat(String.length(s)))
