# The frame through the symbol loop: k symbols of a Huffman block decoded
# from any bits leave the lanes before where they started, or end past the
# limit. Written by gen_lreg.py from lfl.in.
# - OP: an output and its position with k symbols to go: the lanes of os
#   kept (Gd), or the position past the limit (Bl: nothing known of the
#   lanes). A symbol writes 1 to M lanes, and U bounds the position.
# - FZ, CDK, FL: the states of the fast loop, of a step, of the block's loop.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/gget.bend as Gg
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/fast.bend as F
import ../lane.bend as Ln
import ../seg.bend as P
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lfr.bend as Lf
import ./ltb.bend as Tb

# the sizes: the limit's 16 lanes short of the array's, and what a symbol
# and a slice may add
type CT<-e: Nat, -lim: U32, -U: Nat, -M: Nat> is Data:
  CT{he: {Nat.is_lt(e, 32n) == True{} : Bool}, h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, hM: {Nat.is_lt(637n, M) == True{} : Bool}, hU: {Nat.is_lt(U, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}}


type OC<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -lim: U32, -t: Arr.D.BT, -pos: U32> is Data:
  Gd{hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}, hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, hm: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}}
  Bl{hm: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == True{} : Bool}}

type OP<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -lim: U32, -U: Nat, -M: Nat, -k: Nat, -o: Array<U32>, -pos: U32> is Data:
  OP{t: Arr.D.BT, q: {Arr.AR.toArr(t) == o : Array<U32>}, hb: {Nat.is_lt(Nat.add(Nat.mul(k, M), U32.to_nat(pos)), 1n+U) == True{} : Bool}, c: OC<T, e, os, lim, t, pos>}

# Positions
# ---------

# the next position, and the budget then
type NP<-U: Nat, -M: Nat, -k: Nat, -pos: U32, -p2: U32, -l: Nat> is Data:
  NP{e2: {U32.to_nat(p2) == 1n+Nat.add(l, U32.to_nat(pos)) : Nat}, hb: {Nat.is_lt(Nat.add(Nat.mul(k, M), U32.to_nat(p2)), 1n+U) == True{} : Bool}}

def addas(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), addas(p, b, c))

def swap3(+a: Nat, +K: Nat, +P: Nat) -> {Nat.add(K, Nat.add(a, P)) == Nat.add(Nat.add(a, K), P) : Nat}:
  Equal.trans(Nat, Nat.add(K, Nat.add(a, P)), Nat.add(Nat.add(K, a), P), Nat.add(Nat.add(a, K), P), Equal.sym(Nat, Nat.add(Nat.add(K, a), P), Nat.add(K, Nat.add(a, P)), addas(K, a, P)), Equal.cong(Nat, Nat, z => Nat.add(z, P), Nat.add(K, a), Nat.add(a, K), Nt.add.comm(K, a)))

def next(+M: Nat, +U: Nat, +hM: {Nat.is_lt(637n, M) == True{} : Bool}, +hU: {Nat.is_lt(U, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +k: Nat, +pos: U32, +len: U32, +l: Nat, +eL: {U32.to_nat(len) == 1n+l : Nat}, +hl: {Nat.is_lt(l, 638n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.mul(1n+k, M), U32.to_nat(pos)), 1n+U) == True{} : Bool}) -> NP<U, M, k, pos, U32.add(pos, len), l>:
  +P = U32.to_nat(pos)
  +K = Nat.mul(k, M)
  +hlM = Nt.le.trans(1n+l, 638n, M, hl, hM)
  +h1 = Nt.le.trans(Nat.add(Nat.add(1n+l, K), P), Nat.add(Nat.add(M, K), P), U, Nt.add.le.l(Nat.add(1n+l, K), Nat.add(M, K), P, Nt.add.le.l(1n+l, M, K, hlM)), hb)
  +eA : {Nat.add(K, 1n+Nat.add(l, P)) == Nat.add(Nat.add(1n+l, K), P) : Nat} = swap3(1n+l, K, P)
  +h2 = Nt.le.rw(Nat.add(K, 1n+Nat.add(l, P)), Nat.add(Nat.add(1n+l, K), P), U, eA, h1)
  +h3 = Nt.le.trans(1n+Nat.add(l, P), Nat.add(K, 1n+Nat.add(l, P)), U, Nt.le.addl(K, 1n+Nat.add(l, P)), h2)
  +eS : {Nat.add(P, U32.to_nat(len)) == 1n+Nat.add(l, P) : Nat} = Equal.trans(Nat, Nat.add(P, U32.to_nat(len)), Nat.add(P, 1n+l), 1n+Nat.add(l, P), Equal.cong(Nat, Nat, z => Nat.add(P, z), U32.to_nat(len), 1n+l, eL), Nt.add.comm(P, 1n+l))
  +e2 = Equal.trans(Nat, U32.to_nat(U32.add(pos, len)), Nat.add(P, U32.to_nat(len)), 1n+Nat.add(l, P), Arr.BP.U.add(pos, len, Nt.lt.rw(Nat.add(P, U32.to_nat(len)), 1n+Nat.add(l, P), Arr.C4.Nat.up(32n, 1n), eS, Nt.lelt(1n+Nat.add(l, P), U, Arr.C4.Nat.up(32n, 1n), h3, hU))), eS)
  NP{e2, Nt.le.rw(Nat.add(K, U32.to_nat(U32.add(pos, len))), Nat.add(K, 1n+Nat.add(l, P)), U, Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(U32.add(pos, len)), 1n+Nat.add(l, P), e2), h2)}

# room for a write of 1 + l lanes that ends within the limit
def fits(+e: Nat, +lim: U32, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +l: Nat, +P: Nat, +h: {Nat.is_lt(1n+Nat.add(l, P), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(8n+Nat.add(l, P), Nat.double(Arr.AR.P2(e))) == True{} : Bool}:
  Nt.lt.sub2(8n+Nat.add(l, P), Nat.double(Arr.AR.P2(e)), Nat.add(16n, U32.to_nat(lim)), Equal.sym(Nat, Nat.add(16n, U32.to_nat(lim)), Nat.double(Arr.AR.P2(e)), hL), Nt.lt.le2(8n+Nat.add(l, P), 8n+U32.to_nat(lim), 16n+U32.to_nat(lim), h, Nt.le.addl(8n, 8n+U32.to_nat(lim))))

# a budget dropped
def WEAK(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, -o: Array<U32>, +pos: U32, h: OP<T, e, os, lim, U, M, k, o, pos>) -> OP<T, e, os, lim, U, M, 0n, o, pos>:
  match h:
    case OP{+t, +q, +hb, +c}:
      OP{t, q, Nt.le.trans(U32.to_nat(pos), Nat.add(Nat.mul(k, M), U32.to_nat(pos)), U, Nt.le.addl(Nat.mul(k, M), U32.to_nat(pos)), hb), c}

def LESS(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, -o: Array<U32>, +pos: U32, h: OP<T, e, os, lim, U, M, 1n+k, o, pos>) -> OP<T, e, os, lim, U, M, k, o, pos>:
  match h:
    case OP{+t, +q, +hb, +c}:
      OP{t, q, Nt.le.trans(Nat.add(Nat.mul(k, M), U32.to_nat(pos)), Nat.add(Nat.mul(1n+k, M), U32.to_nat(pos)), U, Nt.add.le.l(Nat.mul(k, M), Nat.add(M, Nat.mul(k, M)), U32.to_nat(pos), Nt.le.addl(M, Nat.mul(k, M))), hb), c}

# what a write gives: the lanes kept when it ends within the limit
# ------------------

def okd(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, -o: Array<U32>, +p2: U32, +hb: {Nat.is_lt(Nat.add(Nat.mul(k, M), U32.to_nat(p2)), 1n+U) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(p2)) == True{} : Bool}, +hm: {Nat.is_lt(U32.to_nat(p2), 1n+U32.to_nat(lim)) == True{} : Bool}, h: Lf.OA<T, e, os, o>) -> OP<T, e, os, lim, U, M, k, o, p2>:
  match h:
    case Lf.OA{+t, +q, +hp, +hr}:
      OP{t, q, hb, Gd{hp, hr, hl, hm}}

def obl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, -o: Array<U32>, +p2: U32, +hb: {Nat.is_lt(Nat.add(Nat.mul(k, M), U32.to_nat(p2)), 1n+U) == True{} : Bool}, +hm: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(p2)) == True{} : Bool}, h: Tb.TA<Tb.K0{}, o>) -> OP<T, e, os, lim, U, M, k, o, p2>:
  match h:
    case Tb.TA{+t, +q, +h0}:
      OP{t, q, hb, Bl{hm}}

# a copy's output
def CP(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, c: F.Cf, +pos: U32) -> Data:
  match c:
    case F.Cf{o}:
      OP<T, e, os, lim, U, M, k, o, pos>

def cpgd(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +k: Nat, c: F.Cf, +p2: U32, +hb: {Nat.is_lt(Nat.add(Nat.mul(k, M), U32.to_nat(p2)), 1n+U) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(p2)) == True{} : Bool}, +hm: {Nat.is_lt(U32.to_nat(p2), 1n+U32.to_nat(lim)) == True{} : Bool}, h: Lf.CO(T, e, os, c)) -> CP(T, e, os, lim, U, M, k, c, p2):
  match c:
    case F.Cf{o}:
      okd(T, e, os, lim, U, M, k, o, p2, hb, hl, hm, h)

def cpbl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +k: Nat, c: F.Cf, +p2: U32, +hb: {Nat.is_lt(Nat.add(Nat.mul(k, M), U32.to_nat(p2)), 1n+U) == True{} : Bool}, +hm: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(p2)) == True{} : Bool}) -> CP(T, e, os, lim, U, M, k, c, p2):
  match c:
    case F.Cf{o}:
      obl(T, e, os, lim, U, M, k, o, p2, hb, hm, Tb.ANY(o))


def past(+l: Nat, +P: Nat, +n: Nat, +hl: {Nat.is_lt(n, 1n+P) == True{} : Bool}) -> {Nat.is_lt(n, 2n+Nat.add(l, P)) == True{} : Bool}:
  Nt.le.trans(n, P, 1n+Nat.add(l, P), hl, Nt.le.addl(1n+l, P))

# within the limit or past it
def copyc(b: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +far: Bool, +t: Arr.D.BT, +dist: U32, +k: Nat, +pos: U32, +len: U32, +l: Nat, +eL: {U32.to_nat(len) == 1n+l : Nat}, +np: NP<U, M, k, pos, U32.add(pos, len), l>, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hr: {R.rep(T, e, t, os) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(U32.add(pos, len))) == b : Bool}) -> CP(T, e, os, lim, U, M, k, Ln.copy(far, Arr.AR.toArr(t), pos, len, dist), U32.add(pos, len)):
  match b, cc, np:
    case True{}, CT{+he, +h2, +hL, +hM, +hU}, NP{+e2, +hb}:
      cpbl(T, e, os, lim, U, M, CT{he, h2, hL, hM, hU}, k, Ln.copy(far, Arr.AR.toArr(t), pos, len, dist), U32.add(pos, len), hb, hq)
    case False{}, CT{+he, +h2, +hL, +hM, +hU}, NP{+e2, +hb}:
      +hm = Nt.nlt.le(U32.to_nat(U32.add(pos, len)), U32.to_nat(lim), hq)
      +hm2 = Nt.le.rw(1n+Nat.add(l, U32.to_nat(pos)), U32.to_nat(U32.add(pos, len)), U32.to_nat(lim), Equal.sym(Nat, U32.to_nat(U32.add(pos, len)), 1n+Nat.add(l, U32.to_nat(pos)), e2), hm)
      cpgd(T, e, os, lim, U, M, CT{he, h2, hL, hM, hU}, k, Ln.copy(far, Arr.AR.toArr(t), pos, len, dist), U32.add(pos, len), hb, Nt.le.rwr(U32.to_nat(U32.add(pos, len)), 1n+Nat.add(l, U32.to_nat(pos)), Pk.lenn(os), e2, past(l, U32.to_nat(pos), Pk.lenn(os), hl)), hm,
        Lf.COPYF(far, T, e, he, h2, os, Arr.AR.toArr(t), pos, U32.to_nat(pos), {==}, len, l, eL, dist, fits(e, lim, hL, l, U32.to_nat(pos), hm2), hl, Lf.OA{t, {==}, hp, hr}))

def blup(+lim: Nat, +P: Nat, +p2: Nat, +l: Nat, +e2: {p2 == 1n+Nat.add(l, P) : Nat}, +h: {Nat.is_lt(lim, P) == True{} : Bool}) -> {Nat.is_lt(lim, p2) == True{} : Bool}:
  Nt.lt.sub2(lim, p2, 1n+Nat.add(l, P), e2, Nt.lt.le2(lim, P, 1n+Nat.add(l, P), h, Nt.le.addl(1n+l, P)))

def copyp1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +far: Bool, +t: Arr.D.BT, +dist: U32, +k: Nat, +pos: U32, +len: U32, +l: Nat, +eL: {U32.to_nat(len) == 1n+l : Nat}, +np: NP<U, M, k, pos, U32.add(pos, len), l>, c: OC<T, e, os, lim, t, pos>) -> CP(T, e, os, lim, U, M, k, Ln.copy(far, Arr.AR.toArr(t), pos, len, dist), U32.add(pos, len)):
  match np, c:
    case NP{+e2, +hb}, Gd{+hp, +hr, +hl, +hm}:
      copyc(Nat.is_lt(U32.to_nat(lim), U32.to_nat(U32.add(pos, len))), T, e, os, lim, U, M, cc, far, t, dist, k, pos, len, l, eL, NP{e2, hb}, hp, hr, hl, {==})
    case NP{+e2, +hb}, Bl{+hm}:
      cpbl(T, e, os, lim, U, M, cc, k, Ln.copy(far, Arr.AR.toArr(t), pos, len, dist), U32.add(pos, len), hb, blup(U32.to_nat(lim), U32.to_nat(pos), U32.to_nat(U32.add(pos, len)), l, e2, hm))

# Exported: a copy of 1 to M lanes
def COPYP(+far: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +k: Nat, -o: Array<U32>, +pos: U32, +len: U32, +dist: U32, hl: Tb.LN<len>, h: OP<T, e, os, lim, U, M, 1n+k, o, pos>) -> CP(T, e, os, lim, U, M, k, Ln.copy(far, o, pos, len, dist), U32.add(pos, len)):
  match cc, hl, h:
    case CT{+he, +h2, +hL, +hM, +hU}, Tb.LN{+l, +eL, +hlt}, OP{+t, +q, +hb, +c}:
      %q : CP(T, e, os, lim, U, M, k, Ln.copy(far, _, pos, len, dist), U32.add(pos, len))
      copyp1(T, e, os, lim, U, M, CT{he, h2, hL, hM, hU}, far, t, dist, k, pos, len, l, eL, next(M, U, hM, hU, k, pos, len, l, eL, hlt, hb), c)

def putc(b: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +t: Arr.D.BT, +v: U32, +k: Nat, +pos: U32, +len: U32, +l: Nat, +eL: {U32.to_nat(len) == 1n+l : Nat}, +np: NP<U, M, k, pos, U32.add(pos, len), l>, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hr: {R.rep(T, e, t, os) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(U32.add(pos, len))) == b : Bool}) -> OP<T, e, os, lim, U, M, k, Ln.put(Arr.AR.toArr(t), pos, v), U32.add(pos, len)>:
  match b, cc, np:
    case True{}, CT{+he, +h2, +hL, +hM, +hU}, NP{+e2, +hb}:
      obl(T, e, os, lim, U, M, k, Ln.put(Arr.AR.toArr(t), pos, v), U32.add(pos, len), hb, hq, Tb.ANY(Ln.put(Arr.AR.toArr(t), pos, v)))
    case False{}, CT{+he, +h2, +hL, +hM, +hU}, NP{+e2, +hb}:
      +hm = Nt.nlt.le(U32.to_nat(U32.add(pos, len)), U32.to_nat(lim), hq)
      +hm2 = Nt.le.rw(1n+Nat.add(l, U32.to_nat(pos)), U32.to_nat(U32.add(pos, len)), U32.to_nat(lim), Equal.sym(Nat, U32.to_nat(U32.add(pos, len)), 1n+Nat.add(l, U32.to_nat(pos)), e2), hm)
      +hP = Nt.ltB(U32.to_nat(pos), 8n+Nat.add(l, U32.to_nat(pos)), Nat.double(Arr.AR.P2(e)), Nt.le.addl(8n+l, U32.to_nat(pos)), fits(e, lim, hL, l, U32.to_nat(pos), hm2))
      okd(T, e, os, lim, U, M, k, Ln.put(Arr.AR.toArr(t), pos, v), U32.add(pos, len), hb, Nt.le.rwr(U32.to_nat(U32.add(pos, len)), 1n+Nat.add(l, U32.to_nat(pos)), Pk.lenn(os), e2, past(l, U32.to_nat(pos), Pk.lenn(os), hl)), hm,
        Lf.PUTF(T, e, he, h2, os, Arr.AR.toArr(t), pos, U32.to_nat(pos), {==}, v, hP, hl, Lf.OA{t, {==}, hp, hr}))

def putp1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +t: Arr.D.BT, +v: U32, +k: Nat, +pos: U32, +len: U32, +l: Nat, +eL: {U32.to_nat(len) == 1n+l : Nat}, +np: NP<U, M, k, pos, U32.add(pos, len), l>, c: OC<T, e, os, lim, t, pos>) -> OP<T, e, os, lim, U, M, k, Ln.put(Arr.AR.toArr(t), pos, v), U32.add(pos, len)>:
  match np, c:
    case NP{+e2, +hb}, Gd{+hp, +hr, +hl, +hm}:
      putc(Nat.is_lt(U32.to_nat(lim), U32.to_nat(U32.add(pos, len))), T, e, os, lim, U, M, cc, t, v, k, pos, len, l, eL, NP{e2, hb}, hp, hr, hl, {==})
    case NP{+e2, +hb}, Bl{+hm}:
      obl(T, e, os, lim, U, M, k, Ln.put(Arr.AR.toArr(t), pos, v), U32.add(pos, len), hb, blup(U32.to_nat(lim), U32.to_nat(pos), U32.to_nat(U32.add(pos, len)), l, e2, hm), Tb.ANY(Ln.put(Arr.AR.toArr(t), pos, v)))

# Exported: a lane
def PUTP(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: CT<e, lim, U, M>, +k: Nat, -o: Array<U32>, +pos: U32, +v: U32, h: OP<T, e, os, lim, U, M, 1n+k, o, pos>) -> OP<T, e, os, lim, U, M, k, Ln.put(o, pos, v), U32.add(pos, 1)>:
  match cc, h:
    case CT{+he, +h2, +hL, +hM, +hU}, OP{+t, +q, +hb, +c}:
      %q : OP<T, e, os, lim, U, M, k, Ln.put(_, pos, v), U32.add(pos, 1)>
      putp1(T, e, os, lim, U, M, CT{he, h2, hL, hM, hU}, t, v, k, pos, 1, 0n, {==}, next(M, U, hM, hU, k, pos, 1, 0n, {==}, {==}, hb), c)
