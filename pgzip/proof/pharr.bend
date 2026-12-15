# The plane histories the chain builds (acc.bend's ph1/ph2, packed by
# ph_arr into a fresh array) are the planes of the 32768 markers, most
# recent first, packed: the history proof/pinv.bend's PINV1/PINV2 start
# each plane's run from.
import Base
import ../specx.bend as X
import ../planes.bend as Pl
import ../acc.bend as Ac
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../deflate/proof/wput.bend as Wu

def ph1.eq(n: Nat, +c: U32) -> {Ac.ph1(n, c) == X.plane1(X.marks_go(n, c)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pl.pl1(c), z}, Ac.ph1(k, (c + 1 : U32)), X.plane1(X.marks_go(k, (c + 1 : U32))), ph1.eq(k, (c + 1 : U32)))

def ph2.eq(n: Nat, +c: U32) -> {Ac.ph2(n, c) == X.plane2(X.marks_go(n, c)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pl.pl2(c), z}, Ac.ph2(k, (c + 1 : U32)), X.plane2(X.marks_go(k, (c + 1 : U32))), ph2.eq(k, (c + 1 : U32)))

def onto.ro(bs: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(bs, h) == Lk.rev_onto(bs, h) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      onto.ro(t, Con{b, h})

def pha(+xs: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(St.onto(xs, [])), Lk.Bd(d)) == True{} : Bool}) -> {Ac.ph_arr(xs, d) == Arr.AR.toArr(Pk.packr(d, St.onto(xs, []))) : Array<U32>}:
  +e = onto.ro(xs, [])
  +hb2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)), Nat.is_lt(Pk.lenn(St.onto(xs, [])), Lk.Bd(d)), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(Pk.lenn(z), Lk.Bd(d)), Lk.rev_onto(xs, []), St.onto(xs, []), Equal.sym(List<&2, U32>, St.onto(xs, []), Lk.rev_onto(xs, []), e)), hb)
  Equal.trans(Array<U32>, Ac.ph_arr(xs, d), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Arr.AR.toArr(Pk.packr(d, St.onto(xs, []))), Wu.PB0(xs, d, hd, h2, hb2),
    Equal.cong(List<&2, U32>, Array<U32>, z => Arr.AR.toArr(Pk.packr(d, z)), Lk.rev_onto(xs, []), St.onto(xs, []), Equal.sym(List<&2, U32>, St.onto(xs, []), Lk.rev_onto(xs, []), e)))

# Exported: the chain's plane-1 history array
def PHA1(+N: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(St.onto(X.plane1(X.marks_go(N, 0)), [])), Lk.Bd(d)) == True{} : Bool}) -> {Ac.ph_arr(Ac.ph1(N, 0), d) == Arr.AR.toArr(Pk.packr(d, St.onto(X.plane1(X.marks_go(N, 0)), []))) : Array<U32>}:
  Equal.trans(Array<U32>, Ac.ph_arr(Ac.ph1(N, 0), d), Ac.ph_arr(X.plane1(X.marks_go(N, 0)), d), Arr.AR.toArr(Pk.packr(d, St.onto(X.plane1(X.marks_go(N, 0)), []))),
    Equal.cong(List<&2, U32>, Array<U32>, z => Ac.ph_arr(z, d), Ac.ph1(N, 0), X.plane1(X.marks_go(N, 0)), ph1.eq(N, 0)),
    pha(X.plane1(X.marks_go(N, 0)), d, hd, h2, hb))

# Exported: the chain's plane-2 history array
def PHA2(+N: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(St.onto(X.plane2(X.marks_go(N, 0)), [])), Lk.Bd(d)) == True{} : Bool}) -> {Ac.ph_arr(Ac.ph2(N, 0), d) == Arr.AR.toArr(Pk.packr(d, St.onto(X.plane2(X.marks_go(N, 0)), []))) : Array<U32>}:
  Equal.trans(Array<U32>, Ac.ph_arr(Ac.ph2(N, 0), d), Ac.ph_arr(X.plane2(X.marks_go(N, 0)), d), Arr.AR.toArr(Pk.packr(d, St.onto(X.plane2(X.marks_go(N, 0)), []))),
    Equal.cong(List<&2, U32>, Array<U32>, z => Ac.ph_arr(z, d), Ac.ph2(N, 0), X.plane2(X.marks_go(N, 0)), ph2.eq(N, 0)),
    pha(X.plane2(X.marks_go(N, 0)), d, hd, h2, hb))
