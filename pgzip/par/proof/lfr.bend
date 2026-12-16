# The frame: what the symbol loop and the stored copies write never changes
# the lanes before where they stand, whatever the input's bits are (they
# need not be DEFLATE data). Written by gen_lreg.py from lfr.in.
# - OA: o's lanes still stand for the bytes os through T.
# - a write at a lane past os's keeps OA: a whole word past them (oset), or
#   a word whose low lane is kept (osh); PUTF, COPYF, PUT2F.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/gget.bend as Gg
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/outcopy.bend as Oc
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/fast.bend as F
import ../lane.bend as Ln
import ../seg.bend as P
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lstored.bend as Ls


type OA<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -o: Array<U32>> is Data:
  OA{t: Arr.D.BT, q: {Arr.AR.toArr(t) == o : Array<U32>}, hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}}

# the same, with the word at w
type OW<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -w: Nat, -o: Array<U32>, -old: U32> is Data:
  OW{t: Arr.D.BT, q: {Arr.AR.toArr(t) == o : Array<U32>}, hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}, hv: {old == Arr.AR.A.at(e, t, w) : U32}}

def GO(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, r: Array<U32> & U32) -> Data:
  match r:
    case (o, v):
      OA<T, e, os, o>

def GW(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +w: Nat, r: Array<U32> & U32) -> Data:
  match r:
    case (o, v):
      OW<T, e, os, w, o, v>

def CO(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, c: F.Cf) -> Data:
  match c:
    case F.Cf{o}:
      OA<T, e, os, o>

# Words
# -----

def kw(+n: Nat, +w: Nat, +h: {Nat.is_lt(n, 1n+Nat.double(w)) == True{} : Bool}) -> {Nat.is_lt(w, R.wd(n)) == False{} : Bool}:
  Nt.le.nlt(R.hf(1n+n), w, Nt.le.rwb(R.hf(1n+n), R.hf(1n+Nat.double(w)), w, R.hf.d1(w), Lc.hf.le(1n+n, 1n+Nat.double(w), h)))

def keeplo.c(c: Bool, +T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +b: U32, +r: List<&2, U32>, +w: Nat, +v: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(r), 1n+Nat.double(w)) == True{} : Bool}, +hv: {U32.and(v, 65535) == U32.and(Arr.AR.A.at(e, t, w), 65535) : U32}, +h: {R.rep(T, e, t, Con{b, r}) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(r), Nat.double(w)) == c : Bool}) -> {R.rep(T, e, Arr.AR.A.put(e, t, w, v), Con{b, r}) == True{} : Bool}:
  match c:
    case True{}:
      R.keep(T, e, t, Con{b, r}, w, v, hp, hw, kw(1n+Pk.lenn(r), w, hc), h)
    case False{}:
      +en = Nt.antisym(Pk.lenn(r), Nat.double(w), hc, Nt.le.nlt(Pk.lenn(r), Nat.double(w), hn))
      +q = Arr.AR.A.put(e, t, w, v)
      +l1 = Equal.trans(U32, R.lane(e, q, Pk.lenn(r)), R.lane(e, q, Nat.double(w)), U32.and(v, 65535), Equal.cong(Nat, U32, z => R.lane(e, q, z), Pk.lenn(r), Nat.double(w), en), Equal.trans(U32, R.lane(e, q, Nat.double(w)), U32.and(Arr.AR.A.at(e, q, w), 65535), U32.and(v, 65535), R.lane.d0(e, q, w), Equal.cong(U32, U32, z => U32.and(z, 65535), Arr.AR.A.at(e, q, w), v, Arr.AR.at.put.same(e, t, w, v, hp))))
      +l2 = Equal.trans(U32, R.lane(e, t, Pk.lenn(r)), R.lane(e, t, Nat.double(w)), U32.and(Arr.AR.A.at(e, t, w), 65535), Equal.cong(Nat, U32, z => R.lane(e, t, z), Pk.lenn(r), Nat.double(w), en), R.lane.d0(e, t, w))
      +l3 = Equal.trans(U32, R.lane(e, q, Pk.lenn(r)), U32.and(v, 65535), R.lane(e, t, Pk.lenn(r)), l1, Equal.trans(U32, U32.and(v, 65535), U32.and(Arr.AR.A.at(e, t, w), 65535), R.lane(e, t, Pk.lenn(r)), hv, Equal.sym(U32, R.lane(e, t, Pk.lenn(r)), U32.and(Arr.AR.A.at(e, t, w), 65535), l2)))
      R.rep.con(T, e, q, b, r, Equal.trans(U32, R.look(T, R.lane(e, q, Pk.lenn(r))), R.look(T, R.lane(e, t, Pk.lenn(r))), U32.and(b, 255), Equal.cong(U32, U32, z => R.look(T, z), R.lane(e, q, Pk.lenn(r)), R.lane(e, t, Pk.lenn(r)), l3), R.rep.hd(T, e, t, b, r, h)), R.keep(T, e, t, r, w, v, hp, hw, kw(Pk.lenn(r), w, hn), R.rep.tl(T, e, t, b, r, h)))

# a word whose low lane stays, when os ends in it at the latest
def keeplo(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, os: List<&2, U32>, +w: Nat, +v: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 2n+Nat.double(w)) == True{} : Bool}, +hv: {U32.and(v, 65535) == U32.and(Arr.AR.A.at(e, t, w), 65535) : U32}, +h: {R.rep(T, e, t, os) == True{} : Bool}) -> {R.rep(T, e, Arr.AR.A.put(e, t, w, v), os) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      keeplo.c(Nat.is_lt(Pk.lenn(r), Nat.double(w)), T, e, t, b, r, w, v, hp, hw, hn, hv, h, {==})

# Sets and gets
# -------------

def oput(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +t: Arr.D.BT, +q: {Arr.AR.toArr(t) == o : Array<U32>}, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +v: U32, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hr: {R.rep(T, e, Arr.AR.A.put(e, t, w, v), os) == True{} : Bool}) -> OA<T, e, os, Array.set(U32, o, i, v)>:
  OA{Arr.AR.A.put(e, t, w, v), Equal.trans(Array<U32>, Arr.AR.toArr(Arr.AR.A.put(e, t, w, v)), Array.set(U32, Arr.AR.toArr(t), i, v), Array.set(U32, o, i, v), Equal.sym(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, v), Arr.AR.toArr(Arr.AR.A.put(e, t, w, v)), Lc.set0(e, he, h2, t, hp, i, w, hi, v, hw)), Equal.cong(Array<U32>, Array<U32>, z => Array.set(U32, z, i, v), Arr.AR.toArr(t), o, q)), Arr.AR.perf.put(e, t, w, v, hp), hr}

def oset(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +v: U32, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: OA<T, e, os, o>) -> OA<T, e, os, Array.set(U32, o, i, v)>:
  match h:
    case OA{+t, +q, +hp, +hr}:
      oput(T, e, he, h2, os, o, t, q, hp, i, w, hi, v, hw, R.keep(T, e, t, os, w, v, hp, hw, kw(Pk.lenn(os), w, hn), hr))

def oget(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, -o: Array<U32>, +i: U32, h: OA<T, e, os, o>) -> GO(T, e, os, Array.get(U32, o, i)):
  match h:
    case OA{+t, +q, +hp, +hr}:
      %q : GO(T, e, os, Array.get(U32, _, i))
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i)) : GO(T, e, os, _)
      OA{t, {==}, hp, hr}

def ogetw(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, h: OA<T, e, os, o>) -> GW(T, e, os, w, Array.get(U32, o, i)):
  match h:
    case OA{+t, +q, +hp, +hr}:
      %q : GW(T, e, os, w, Array.get(U32, _, i))
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.AR.A.at(e, t, w)), Lc.get0(e, he, h2, t, hp, i, w, hi, hw)) : GW(T, e, os, w, _)
      OW{t, {==}, hp, hr, {==}}

# A first word: its low lane is kept when os may end in it
# -------------

def ohead(b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +old: U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +v: U32, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, hv: {b == True{} : Bool} -> {U32.and(v, 65535) == U32.and(old, 65535) : U32}, h: OW<T, e, os, w, o, old>) -> OA<T, e, os, Array.set(U32, o, i, v)>:
  match b h:
    case True{} OW{+t, +q, +hp, +hr, +ho}:
      oput(T, e, he, h2, os, o, t, q, hp, i, w, hi, v, hw, keeplo(T, e, t, os, w, v, hp, hw, hn, Equal.trans(U32, U32.and(v, 65535), U32.and(old, 65535), U32.and(Arr.AR.A.at(e, t, w), 65535), hv({==}), Equal.cong(U32, U32, z => U32.and(z, 65535), old, Arr.AR.A.at(e, t, w), ho)), hr))
    case False{} OW{+t, +q, +hp, +hr, +ho}:
      oput(T, e, he, h2, os, o, t, q, hp, i, w, hi, v, hw, R.keep(T, e, t, os, w, v, hp, hw, kw(Pk.lenn(os), w, hn), hr))

# the word at w still known after one more get
def GK(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +w: Nat, +old: U32, r: Array<U32> & U32) -> Data:
  match r:
    case (o, v):
      OW<T, e, os, w, o, old>

def okeep(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, -o: Array<U32>, +w: Nat, +old: U32, +i: U32, h: OW<T, e, os, w, o, old>) -> GK(T, e, os, w, old, Array.get(U32, o, i)):
  match h:
    case OW{+t, +q, +hp, +hr, +hv}:
      %q : GK(T, e, os, w, old, Array.get(U32, _, i))
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i)) : GK(T, e, os, w, old, _)
      OW{t, {==}, hp, hr, hv}

def putgot(b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +v: U32, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GW(T, e, os, w, r)) -> OA<T, e, os, F.put_got(r, i, R.sh(b), v)>:
  match b, r:
    case True{}, (o, +old):
      ohead(True{}, T, e, he, h2, os, o, old, i, w, hi, U32.or(U32.and(old, U32.sub(U32.shln(1, U32.to_nat(16)), 1)), U32.shln(v, U32.to_nat(16))), hw, hn, x => Lc.put1.lo(old, v), h)
    case False{}, (o, +old):
      ohead(False{}, T, e, he, h2, os, o, old, i, w, hi, U32.or(U32.and(old, U32.sub(U32.shln(1, U32.to_nat(0)), 1)), U32.shln(v, U32.to_nat(0))), hw, hn, x => Nt.clash.ft({U32.and(U32.or(U32.and(old, U32.sub(U32.shln(1, U32.to_nat(0)), 1)), U32.shln(v, U32.to_nat(0))), 65535) == U32.and(old, 65535) : U32}, x), h)

def oddp(+pos: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}) -> {U32.and(pos, 1) == R.ob(R.od(P)) : U32}:
  Equal.trans(U32, U32.and(pos, 1), R.ob(R.od(U32.to_nat(pos))), R.ob(R.od(P)), R.odd.ok(pos), Equal.cong(Nat, U32, z => R.ob(R.od(z)), U32.to_nat(pos), P, hP))

# where a position's word is
def hn2(+n: Nat, +p: Nat, +h: {Nat.is_lt(n, 1n+p) == True{} : Bool}) -> {Nat.is_lt(n, 1n+R.up(R.od(p), Nat.double(R.hf(p)))) == True{} : Bool}:
  Nt.le.rwb(n, p, R.up(R.od(p), Nat.double(R.hf(p))), Lc.dec2(p), h)

# Exported: a lane written at pos, at or past os's end
def PUTF(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, o: Array<U32>, +pos: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +v: U32, +hb: {Nat.is_lt(P, Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}, h: OA<T, e, os, o>) -> OA<T, e, os, Ln.put(o, pos, v)>:
  %Equal.sym(U32, U32.shln(U32.and(pos, 1), 4n), R.sh(R.od(P)), R.shift.ok(pos, P, hP)) : OA<T, e, os, F.put_got(Array.get(U32, o, U32.shrn(pos, 1n)), U32.shrn(pos, 1n), _, v)>
  +hw = Lc.half.lt(P, Arr.AR.P2(e), hb)
  +hi = R.half.ok2(pos, P, hP)
  putgot(R.od(P), T, e, he, h2, os, Array.get(U32, o, U32.shrn(pos, 1n)), U32.shrn(pos, 1n), R.hf(P), hi, v, hw, hn2(Pk.lenn(os), P, hn), ogetw(T, e, he, h2, os, o, U32.shrn(pos, 1n), R.hf(P), hi, hw, h))

# Copies, 8 lanes a turn
# ----------------------

# what the first word of a turn is made of keeps the old word's low lane
type HV<-b: Bool, -o1: U32, -mask: U32, -old: U32> is Data:
  V0{hf: {b == False{} : Bool}}
  V1{e1: {o1 == U32.and(old, U32.sub(U32.shln(1, U32.to_nat(16)), 1)) : U32}, e2: {mask == U32.sub(0, U32.shln(1, U32.to_nat(16))) : U32}}

def hvlo(+b: Bool, +o1: U32, +mask: U32, +old: U32, +x: U32, h: HV<b, o1, mask, old>, +hb: {b == True{} : Bool}) -> {U32.and(U32.or(o1, U32.and(x, mask)), 65535) == U32.and(old, 65535) : U32}:
  match h:
    case V0{+hf}:
      Nt.clash.ft({U32.and(U32.or(o1, U32.and(x, mask)), 65535) == U32.and(old, 65535) : U32}, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, hf), hb))
    case V1{+e1, +e2}:
      %Equal.sym(U32, o1, U32.and(old, U32.sub(U32.shln(1, U32.to_nat(16)), 1)), e1) : {U32.and(U32.or(_, U32.and(x, mask)), 65535) == U32.and(old, 65535) : U32}
      %Equal.sym(U32, mask, U32.sub(0, U32.shln(1, U32.to_nat(16))), e2) : {U32.and(U32.or(U32.and(old, U32.sub(U32.shln(1, U32.to_nat(16)), 1)), U32.and(x, _)), 65535) == U32.and(old, 65535) : U32}
      Lc.odd.lo(old, x)

# os ends in word w, or before it
def up1(b: Bool, +n: Nat, +h: Nat, +hn: {Nat.is_lt(n, 1n+R.up(b, h)) == True{} : Bool}) -> {Nat.is_lt(n, 2n+h) == True{} : Bool}:
  match b:
    case True{}:
      hn
    case False{}:
      Nt.lt.succ(n, 1n+h, hn)

def hnk(b: Bool, +n: Nat, +w: Nat, +hn: {Nat.is_lt(n, 1n+R.up(b, Nat.double(w))) == True{} : Bool}) -> {Nat.is_lt(n, 3n+Nat.double(w)) == True{} : Bool}:
  Nt.lt.succ(n, 2n+Nat.double(w), up1(b, n, Nat.double(w), hn))

# three more words after one at w
def o3(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +d1: U32, +d2: U32, +d3: U32, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 3n+Nat.double(w)) == True{} : Bool}, h: OA<T, e, os, o>) -> OA<T, e, os, Array.set(U32, Array.set(U32, Array.set(U32, o, (q + 1 : U32), d1), (q + 2 : U32), d2), (q + 3 : U32), d3)>:
  +h1 = Nt.lt.k(2n, 1n+w, Arr.AR.P2(e), hb)
  +h2w = Nt.lt.k(1n, 2n+w, Arr.AR.P2(e), hb)
  +n2 = Nt.lt.succ(Pk.lenn(os), 4n+Nat.double(w), Nt.lt.succ(Pk.lenn(os), 3n+Nat.double(w), hn))
  +n3 = Nt.lt.succ(Pk.lenn(os), 6n+Nat.double(w), Nt.lt.succ(Pk.lenn(os), 5n+Nat.double(w), n2))
  oset(T, e, he, h2, os, Array.set(U32, Array.set(U32, o, (q + 1 : U32), d1), (q + 2 : U32), d2), (q + 3 : U32), 3n+w, Fo.UA3(e, h2, q, w, hq, Lc.pb(e, 3n+w, hb)), d3, hb, n3,
    oset(T, e, he, h2, os, Array.set(U32, o, (q + 1 : U32), d1), (q + 2 : U32), 2n+w, Fo.UA2(e, h2, q, w, hq, Lc.pb(e, 2n+w, h2w)), d2, h2w, n2,
      oset(T, e, he, h2, os, o, (q + 1 : U32), 1n+w, Fo.UA1(e, h2, q, w, hq, Lc.pb(e, 1n+w, h1)), d1, h1, hn, h)))


def cpset(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +s: U32, +o1: U32, +mask: U32, +old: U32, +hv: HV<b, o1, mask, old>, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, +s0: U32, +s1: U32, +s2: U32, +s3: U32, h: GK(T, e, os, w, old, r)) -> OA<T, e, os, F.cp_set(r, q, s, o1, mask, s0, s1, s2, s3)>:
  match r:
    case (o, +s4):
      +hw = Nt.lt.k(3n, w, Arr.AR.P2(e), hb)
      +d0 = U32.or(o1, U32.and(F.fun(s0, s1, s), mask))
      o3(T, e, he, h2, os, Array.set(U32, o, q, d0), q, w, hq, F.fun(s1, s2, s), F.fun(s2, s3, s), F.fun(s3, s4, s), hb, hnk(b, Pk.lenn(os), w, hn), ohead(b, T, e, he, h2, os, o, old, q, w, hq, d0, hw, hn, hb1 => hvlo(b, o1, mask, old, F.fun(s0, s1, s), hv, hb1), h))

def cps3(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +o1: U32, +mask: U32, +old: U32, +hv: HV<b, o1, mask, old>, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, +s0: U32, +s1: U32, +s2: U32, h: GK(T, e, os, w, old, r)) -> OA<T, e, os, F.cp_s3(r, q, j, s, o1, mask, s0, s1, s2)>:
  match r:
    case (o, +s3):
      cpset(b, T, e, he, h2, os, Array.get(U32, o, (j + 4 : U32)), q, w, hq, s, o1, mask, old, hv, hb, hn, s0, s1, s2, s3, okeep(T, e, os, o, w, old, (j + 4 : U32), h))

def cps2(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +o1: U32, +mask: U32, +old: U32, +hv: HV<b, o1, mask, old>, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, +s0: U32, +s1: U32, h: GK(T, e, os, w, old, r)) -> OA<T, e, os, F.cp_s2(r, q, j, s, o1, mask, s0, s1)>:
  match r:
    case (o, +s2):
      cps3(b, T, e, he, h2, os, Array.get(U32, o, (j + 3 : U32)), q, w, hq, j, s, o1, mask, old, hv, hb, hn, s0, s1, s2, okeep(T, e, os, o, w, old, (j + 3 : U32), h))

def cps1(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +o1: U32, +mask: U32, +old: U32, +hv: HV<b, o1, mask, old>, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, +s0: U32, h: GK(T, e, os, w, old, r)) -> OA<T, e, os, F.cp_s1(r, q, j, s, o1, mask, s0)>:
  match r:
    case (o, +s1):
      cps2(b, T, e, he, h2, os, Array.get(U32, o, (j + 2 : U32)), q, w, hq, j, s, o1, mask, old, hv, hb, hn, s0, s1, okeep(T, e, os, o, w, old, (j + 2 : U32), h))

def cps0(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +o1: U32, +mask: U32, +old: U32, +hv: HV<b, o1, mask, old>, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GK(T, e, os, w, old, r)) -> OA<T, e, os, F.cp_s0(r, q, j, s, o1, mask)>:
  match r:
    case (o, +s0):
      cps1(b, T, e, he, h2, os, Array.get(U32, o, (j + 1 : U32)), q, w, hq, j, s, o1, mask, old, hv, hb, hn, s0, okeep(T, e, os, o, w, old, (j + 1 : U32), h))

def cpfour(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +o1: U32, +mask: U32, +old: U32, +hv: HV<b, o1, mask, old>, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: OW<T, e, os, w, o, old>) -> OA<T, e, os, F.cp_four(o, q, j, s, o1, mask)>:
  match h:
    case OW{+t, +q0, +hp, +hr, +ho}:
      %q0 : OA<T, e, os, F.cp_four(_, q, j, s, o1, mask)>
      cps0(b, T, e, he, h2, os, Array.get(U32, Arr.AR.toArr(t), j), q, w, hq, j, s, o1, mask, old, hv, hb, hn, okeep(T, e, os, Arr.AR.toArr(t), w, old, j, OW{t, {==}, hp, hr, ho}))

# the next turns: every word is past os's
def cpfour0(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +hb: {Nat.is_lt(3n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: OA<T, e, os, o>) -> OA<T, e, os, F.cp_four(o, q, j, s, 0, 4294967295)>:
  match h:
    case OA{+t, +q1, +hp, +hr}:
      cpfour(False{}, T, e, he, h2, os, o, q, w, hq, j, s, 0, 4294967295, Arr.AR.A.at(e, t, w), V0{{==}}, hb, hn, OW{t, q1, hp, hr, {==}})

def cpmore(n: Nat, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, c: F.Cf, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +s: U32, +hb: {Nat.is_lt(Nat.add(Ob.dd(n), w), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: CO(T, e, os, c)) -> CO(T, e, os, F.cp_more(n, c, q, j, s)):
  match n c:
    case 0n F.Cf{o}:
      h
    case 1n+(+p) F.Cf{o}:
      +hb3 = Nt.le.trans(4n+w, 4n+Nat.add(Ob.dd(p), w), Arr.AR.P2(e), Nt.le.addl(Ob.dd(p), w), hb)
      cpmore(p, T, e, he, h2, os, F.Cf{F.cp_four(o, q, j, s, 0, 4294967295)}, (q + 4 : U32), 4n+w, Fo.UA4(e, h2, q, w, hq, Nt.ltB(4n+w, Arr.AR.P2(e), Lk.Bd(e), hb3, Lc.bdp(e))), (j + 4 : U32), s, Nt.le.rw(Nat.add(Ob.dd(p), 4n+w), 4n+Nat.add(Ob.dd(p), w), Arr.AR.P2(e), Oc.add4s(Ob.dd(p), w), hb), Nt.le.trans(Pk.lenn(os), Nat.double(w), 8n+Nat.double(w), hn, Nt.le.addl(8n, Nat.double(w))), cpfour0(T, e, he, h2, os, o, q, w, hq, j, s, hb3, hn, h))

# A whole copy
# ------------

# os's end and the lanes to write, by the parity of pos
def nl(b: Bool, +l: Nat, +x: Nat) -> {Nat.add(l, R.up(b, x)) == Nat.add(R.up(b, l), x) : Nat}:
  match b:
    case True{}:
      Arr.C4.Nat.add_succ(l, x)
    case False{}:
      {==}

def nb(+l: Nat, +P: Nat, +B: Nat, +hb: {Nat.is_lt(8n+Nat.add(l, P), Nat.double(B)) == True{} : Bool}) -> {Nat.is_lt(8n+Nat.add(R.up(R.od(P), l), Nat.double(R.hf(P))), Nat.double(B)) == True{} : Bool}:
  Nt.lt.rw(8n+Nat.add(R.up(R.od(P), l), Nat.double(R.hf(P))), 8n+Nat.add(l, P), Nat.double(B), Equal.cong(Nat, Nat, z => 8n+z, Nat.add(R.up(R.od(P), l), Nat.double(R.hf(P))), Nat.add(l, P), Equal.sym(Nat, Nat.add(l, P), Nat.add(R.up(R.od(P), l), Nat.double(R.hf(P))), Equal.trans(Nat, Nat.add(l, P), Nat.add(l, R.up(R.od(P), Nat.double(R.hf(P)))), Nat.add(R.up(R.od(P), l), Nat.double(R.hf(P))), Equal.cong(Nat, Nat, z => Nat.add(l, z), P, R.up(R.od(P), Nat.double(R.hf(P))), Lc.dec2(P)), nl(R.od(P), l, Nat.double(R.hf(P)))))), hb)

# the lanes to write past the first word's start
def nof(b: Bool, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +len: U32, +l: Nat, +hL: {U32.to_nat(len) == 1n+l : Nat}, +hl: {Nat.is_lt(2n+l, Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> {U32.to_nat(U32.sub(U32.add(R.ob(b), len), 1)) == R.up(b, l) : Nat}:
  match b:
    case True{}:
      Lk.dec.ok((1 + len : U32), 1n+l, Lc.UADD(e, h2, 1, len, 1n, 1n+l, {==}, hL, hl))
    case False{}:
      Lk.dec.ok((0 + len : U32), l, Lc.UADD(e, h2, 0, len, 0n, 1n+l, {==}, hL, Nt.lt.k(1n, 1n+l, Nat.double(Arr.AR.P2(e)), hl)))

# the words to write after the first
def nkw(b: Bool, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +len: U32, +l: Nat, +hL: {U32.to_nat(len) == 1n+l : Nat}, +hl: {Nat.is_lt(3n+l, Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> {U32.to_nat(U32.sub(U32.shrn(U32.add(U32.add(len, R.ob(b)), 1), 1n), 1)) == R.hf(R.up(b, l)) : Nat}:
  match b:
    case True{}:
      +lq = Equal.trans(Nat, U32.to_nat((len + 1 : U32)), Nat.add(1n+l, 1n), 2n+l, Lc.UADD(e, h2, len, 1, 1n+l, 1n, hL, {==}, Nt.lt.rw(Nat.add(1n+l, 1n), 2n+l, Nat.double(Arr.AR.P2(e)), Nt.add.comm(1n+l, 1n), Nt.lt.k(1n, 2n+l, Nat.double(Arr.AR.P2(e)), hl))), Nt.add.comm(1n+l, 1n))
      Lk.dec.ok(((len + 1 + 1) >> 1n : U32), R.hf(1n+l), R.half.ok2((len + 1 + 1 : U32), 3n+l, Equal.trans(Nat, U32.to_nat((len + 1 + 1 : U32)), Nat.add(2n+l, 1n), 3n+l, Lc.UADD(e, h2, (len + 1 : U32), 1, 2n+l, 1n, lq, {==}, Nt.lt.rw(Nat.add(2n+l, 1n), 3n+l, Nat.double(Arr.AR.P2(e)), Nt.add.comm(2n+l, 1n), hl)), Nt.add.comm(2n+l, 1n))))
    case False{}:
      +h2l = Nt.lt.k(1n, 2n+l, Nat.double(Arr.AR.P2(e)), hl)
      +lq = Equal.trans(Nat, U32.to_nat((len + 0 : U32)), Nat.add(1n+l, 0n), 1n+l, Lc.UADD(e, h2, len, 0, 1n+l, 0n, hL, {==}, Nt.lt.rw(Nat.add(1n+l, 0n), 1n+l, Nat.double(Arr.AR.P2(e)), Nt.add.comm(1n+l, 0n), Nt.lt.k(1n, 1n+l, Nat.double(Arr.AR.P2(e)), h2l))), Nt.add.comm(1n+l, 0n))
      Lk.dec.ok(((len + 0 + 1) >> 1n : U32), R.hf(l), R.half.ok2((len + 0 + 1 : U32), 2n+l, Equal.trans(Nat, U32.to_nat((len + 0 + 1 : U32)), Nat.add(1n+l, 1n), 2n+l, Lc.UADD(e, h2, (len + 0 : U32), 1, 1n+l, 1n, lq, {==}, Nt.lt.rw(Nat.add(1n+l, 1n), 2n+l, Nat.double(Arr.AR.P2(e)), Nt.add.comm(1n+l, 1n), h2l)), Nt.add.comm(1n+l, 1n))))

def cptail(more: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, w: Array<U32>, +n: U32, +N: Nat, +eN: {U32.to_nat(n) == N : Nat}, +q: U32, +W: Nat, +hq: {U32.to_nat(q) == W : Nat}, +j: U32, +s: U32, +hb: {Nat.is_lt(8n+Nat.add(N, Nat.double(W)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 3n+Nat.double(W)) == True{} : Bool}, h: OA<T, e, os, w>) -> CO(T, e, os, F.cp_tail(w, U32.shln(n, 1n), q, j, s, more)):
  match more:
    case False{}:
      h
    case True{}:
      +hW = Lc.WB(R.hf(R.hf(R.hf(N))), N, W, Arr.AR.P2(e), Lc.oct.dn(N), Nt.lt.le1(8n+Nat.add(N, Nat.double(W)), Nat.double(Arr.AR.P2(e)), hb))
      +w4 = Nt.le.trans(4n+W, Nat.add(Ob.dd(R.hf(R.hf(R.hf(N)))), 4n+W), Arr.AR.P2(e), Nt.le.addl(Ob.dd(R.hf(R.hf(R.hf(N)))), 4n+W), hW)
      +hN = Lc.N31(e, h2, N, Nt.ltB(N, 8n+Nat.add(N, Nat.double(W)), Nat.double(Arr.AR.P2(e)), Nt.le.trans(N, Nat.add(N, Nat.double(W)), 8n+Nat.add(N, Nat.double(W)), Nt.le.addr(N, Nat.double(W)), Nt.le.addl(8n, Nat.add(N, Nat.double(W)))), hb))
      +et = Lc.turns(n, N, eN, hN)
      %Equal.sym(Nat, U32.to_nat(U32.shrn(U32.shln(n, 1n), 4n)), R.hf(R.hf(R.hf(N))), et) : CO(T, e, os, F.cp_more(_, F.Cf{w}, (q + 4 : U32), (j + 4 : U32), s))
      cpmore(R.hf(R.hf(R.hf(N))), T, e, he, h2, os, F.Cf{w}, (q + 4 : U32), 4n+W, Fo.UA4(e, h2, q, W, hq, Nt.ltB(4n+W, Arr.AR.P2(e), Lk.Bd(e), w4, Lc.bdp(e))), (j + 4 : U32), s, hW, Nt.lt.le2(Pk.lenn(os), 3n+Nat.double(W), 9n+Nat.double(W), hn, Nt.le.addl(6n, 3n+Nat.double(W))), h)

def hvof(b: Bool, +old: U32) -> HV<b, U32.and(old, U32.sub(U32.shln(1, U32.to_nat(U32.shln(R.ob(b), 4n))), 1)), U32.sub(0, U32.shln(1, U32.to_nat(U32.shln(R.ob(b), 4n)))), old>:
  match b:
    case True{}:
      V1{{==}, {==}}
    case False{}:
      V0{{==}}

def cphead(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +q: U32, +w: Nat, +hq: {U32.to_nat(q) == w : Nat}, +j: U32, +n: U32, +N: Nat, +eN: {U32.to_nat(n) == N : Nat}, +hb: {Nat.is_lt(8n+Nat.add(N, Nat.double(w)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GW(T, e, os, w, r)) -> CO(T, e, os, Ln.cp_head(r, q, j, R.ob(b), n)):
  match r:
    case (o, +old):
      +hW = Lc.WB(R.hf(R.hf(R.hf(N))), N, w, Arr.AR.P2(e), Lc.oct.dn(N), Nt.lt.le1(8n+Nat.add(N, Nat.double(w)), Nat.double(Arr.AR.P2(e)), hb))
      +w4 = Nt.le.trans(4n+w, Nat.add(Ob.dd(R.hf(R.hf(R.hf(N)))), 4n+w), Arr.AR.P2(e), Nt.le.addl(Ob.dd(R.hf(R.hf(R.hf(N)))), 4n+w), hW)
      +m = U32.shln(1, U32.to_nat(U32.shln(R.ob(b), 4n)))
      cptail(U32.is_gt(n, 7), T, e, he, h2, os, F.cp_four(o, q, U32.shrn(j, 1n), U32.shln(U32.and(j, 1), 4n), U32.and(old, U32.sub(m, 1)), U32.sub(0, m)), n, N, eN, q, w, hq, U32.shrn(j, 1n), U32.shln(U32.and(j, 1), 4n), hb, hnk(b, Pk.lenn(os), w, hn),
        cpfour(b, T, e, he, h2, os, o, q, w, hq, U32.shrn(j, 1n), U32.shln(U32.and(j, 1), 4n), U32.and(old, U32.sub(m, 1)), U32.sub(0, m), old, hvof(b, old), w4, hn, h))

# the near copies
def otwo1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, r: Array<U32> & U32, +lo: U32, +s: U32, h: GO(T, e, os, r)) -> GO(T, e, os, Ln.two1(r, lo, s)):
  match r:
    case (o, +hi):
      h

def otwo0(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, r: Array<U32> & U32, +s: U32, h: GO(T, e, os, r)) -> GO(T, e, os, Ln.two0(r, s)):
  match r:
    case (o, +lo):
      otwo1(T, e, os, Array.get(U32, o, ((s >> 1n) + 1 : U32)), lo, U32.shln(U32.and(s, 1), 4n), oget(T, e, os, o, ((s >> 1n) + 1 : U32), h))

def otwo(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, -o: Array<U32>, +s: U32, h: OA<T, e, os, o>) -> GO(T, e, os, Ln.two(o, s)):
  match h:
    case OA{+t, +q0, +hp, +hr}:
      %q0 : GO(T, e, os, Ln.two(_, s))
      otwo0(T, e, os, Array.get(U32, Arr.AR.toArr(t), U32.shrn(s, 1n)), s, oget(T, e, os, Arr.AR.toArr(t), U32.shrn(s, 1n), OA{t, {==}, hp, hr}))

def cwm1(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +v: U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GW(T, e, os, w, r)) -> CO(T, e, os, Ln.cw_m1(r, v, i, R.ob(b))):
  match b, r:
    case True{}, (o, +old):
      ohead(True{}, T, e, he, h2, os, o, old, i, w, hi, U32.or(U32.and(old, U32.sub(U32.shln(1, U32.to_nat(16)), 1)), U32.and(v, U32.sub(0, U32.shln(1, U32.to_nat(16))))), hw, hn, x => Lc.odd.lo(old, v), h)
    case False{}, (o, +old):
      +m = U32.and(U32.sub(0, 0), 65535)
      ohead(False{}, T, e, he, h2, os, o, old, i, w, hi, U32.or(U32.and(old, m), U32.and(v, U32.not(m))), hw, hn, x => Nt.clash.ft({U32.and(U32.or(U32.and(old, m), U32.and(v, U32.not(m))), 65535) == U32.and(old, 65535) : U32}, x), h)

def cwm0(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GO(T, e, os, r)) -> CO(T, e, os, Ln.cw_m0(r, i, R.ob(b))):
  match r:
    case (o, +v):
      cwm1(b, T, e, he, h2, os, Array.get(U32, o, i), v, i, w, hi, hw, hn, ogetw(T, e, he, h2, os, o, i, w, hi, hw, h))

def cwput(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: GO(T, e, os, r)) -> CO(T, e, os, Ln.cw_put(r, i)):
  match r:
    case (o, +v):
      oset(T, e, he, h2, os, o, i, w, hi, v, hw, hn, h)


def cwg1(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +v: U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, Ln.cw_m1(Array.get(U32, o, i), v, i, R.ob(b))):
  match h:
    case OA{+t, +q0, +hp, +hr}:
      %q0 : CO(T, e, os, Ln.cw_m1(Array.get(U32, _, i), v, i, R.ob(b)))
      cwm1(b, T, e, he, h2, os, Array.get(U32, Arr.AR.toArr(t), i), v, i, w, hi, hw, hn, ogetw(T, e, he, h2, os, Arr.AR.toArr(t), i, w, hi, hw, OA{t, {==}, hp, hr}))

def cwg0(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +s: U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, Ln.cw_m0(Ln.two(o, s), i, R.ob(b))):
  match h:
    case OA{+t, +q0, +hp, +hr}:
      %q0 : CO(T, e, os, Ln.cw_m0(Ln.two(_, s), i, R.ob(b)))
      cwm0(b, T, e, he, h2, os, Ln.two(Arr.AR.toArr(t), s), i, w, hi, hw, hn, otwo(T, e, os, Arr.AR.toArr(t), s, OA{t, {==}, hp, hr}))

def cwgp(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, -o: Array<U32>, +s: U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, Ln.cw_put(Ln.two(o, s), i)):
  match h:
    case OA{+t, +q0, +hp, +hr}:
      %q0 : CO(T, e, os, Ln.cw_put(Ln.two(_, s), i))
      cwput(T, e, he, h2, os, Ln.two(Arr.AR.toArr(t), s), i, w, hi, hw, hn, otwo(T, e, os, Arr.AR.toArr(t), s, OA{t, {==}, hp, hr}))


def sn(+p: Nat, +w: Nat, +B: Nat, +hb: {Nat.is_lt(1n+Nat.add(p, w), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(p, 1n+w), B) == True{} : Bool}:
  Nt.lt.rw(Nat.add(p, 1n+w), 1n+Nat.add(p, w), B, Arr.C4.Nat.add_succ(p, w), hb)

def cwloop(n: Nat, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, c: F.Cf, +i: U32, +s: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hb: {Nat.is_lt(Nat.add(n, w), Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: CO(T, e, os, c)) -> CO(T, e, os, Ln.cw_loop(n, c, i, s)):
  match n, c:
    case 0n, F.Cf{o}:
      h
    case 1n+(+p), F.Cf{o}:
      +hb2 = sn(p, w, Arr.AR.P2(e), hb)
      +hs = Nt.lt.k(p, 1n+w, Arr.AR.P2(e), hb2)
      +hw = Nt.lt.k(1n, w, Arr.AR.P2(e), hs)
      cwloop(p, T, e, he, h2, os, Ln.cw_put(Ln.two(o, s), i), (i + 1 : U32), (s + 2 : U32), 1n+w, Fo.UA1(e, h2, i, w, hi, Lc.pb(e, 1n+w, hs)), hb2, Nt.lt.succ(Pk.lenn(os), 2n+Nat.double(w), Nt.lt.succ(Pk.lenn(os), 1n+Nat.double(w), hn)), cwgp(T, e, he, h2, os, o, s, i, w, hi, hw, hn, h))

def ofill(n: Nat, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, c: F.Cf, +i: U32, +v: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +hb: {Nat.is_lt(Nat.add(n, w), Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(w)) == True{} : Bool}, h: CO(T, e, os, c)) -> CO(T, e, os, Ln.fill(n, c, i, v)):
  match n, c:
    case 0n, F.Cf{o}:
      h
    case 1n+(+p), F.Cf{o}:
      +hb2 = sn(p, w, Arr.AR.P2(e), hb)
      +hs = Nt.lt.k(p, 1n+w, Arr.AR.P2(e), hb2)
      +hw = Nt.lt.k(1n, w, Arr.AR.P2(e), hs)
      ofill(p, T, e, he, h2, os, F.Cf{Array.set(U32, o, i, v)}, (i + 1 : U32), v, 1n+w, Fo.UA1(e, h2, i, w, hi, Lc.pb(e, 1n+w, hs)), hb2, Nt.lt.succ(Pk.lenn(os), 2n+Nat.double(w), Nt.lt.succ(Pk.lenn(os), 1n+Nat.double(w), hn)), oset(T, e, he, h2, os, o, i, w, hi, v, hw, hn, h))


def k1w(+K: Nat, +w: Nat, +B: Nat, +hb: {Nat.is_lt(Nat.add(K, 2n+w), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, 1n+w), B) == True{} : Bool}:
  Nt.lt.k(1n, Nat.add(K, 1n+w), B, Nt.lt.rw(1n+Nat.add(K, 1n+w), Nat.add(K, 2n+w), B, Equal.sym(Nat, Nat.add(K, 2n+w), 1n+Nat.add(K, 1n+w), Arr.C4.Nat.add_succ(K, 1n+w)), hb))

def run1f(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(U32.sub(k, 1)) == K : Nat}, +hb: {Nat.is_lt(Nat.add(K, 2n+w), Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GO(T, e, os, r)) -> CO(T, e, os, Ln.run1(r, i, R.ob(b), k)):
  match r:
    case (o, +v):
      +y = U32.or(U32.and(v, 65535), U32.shln(U32.and(v, 65535), 16n))
      +h1 = Nt.lt.k(K, 2n+w, Arr.AR.P2(e), hb)
      +hw = Nt.lt.k(2n, w, Arr.AR.P2(e), h1)
      %Equal.sym(Nat, U32.to_nat(U32.sub(k, 1)), K, hk) : CO(T, e, os, Ln.fill(_, Ln.cw_m1(Array.get(U32, o, i), y, i, R.ob(b)), (i + 1 : U32), y))
      ofill(K, T, e, he, h2, os, Ln.cw_m1(Array.get(U32, o, i), y, i, R.ob(b)), (i + 1 : U32), y, 1n+w, Fo.UA1(e, h2, i, w, hi, Lc.pb(e, 1n+w, Nt.lt.k(1n, 1n+w, Arr.AR.P2(e), h1))), k1w(K, w, Arr.AR.P2(e), hb), hnk(b, Pk.lenn(os), w, hn), cwg1(b, T, e, he, h2, os, o, y, i, w, hi, hw, hn, h))

def cwf(+b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, o: Array<U32>, +s0: U32, +s: U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(U32.sub(k, 1)) == K : Nat}, +hb: {Nat.is_lt(Nat.add(K, 2n+w), Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, Ln.cw_loop(U32.to_nat(U32.sub(k, 1)), Ln.cw_m0(Ln.two(o, s0), i, R.ob(b)), (i + 1 : U32), s)):
  +h1 = Nt.lt.k(K, 2n+w, Arr.AR.P2(e), hb)
  +hw = Nt.lt.k(2n, w, Arr.AR.P2(e), h1)
  %Equal.sym(Nat, U32.to_nat(U32.sub(k, 1)), K, hk) : CO(T, e, os, Ln.cw_loop(_, Ln.cw_m0(Ln.two(o, s0), i, R.ob(b)), (i + 1 : U32), s))
  cwloop(K, T, e, he, h2, os, Ln.cw_m0(Ln.two(o, s0), i, R.ob(b)), (i + 1 : U32), s, 1n+w, Fo.UA1(e, h2, i, w, hi, Lc.pb(e, 1n+w, Nt.lt.k(1n, 1n+w, Arr.AR.P2(e), h1))), k1w(K, w, Arr.AR.P2(e), hb), hnk(b, Pk.lenn(os), w, hn), cwg0(b, T, e, he, h2, os, o, s0, i, w, hi, hw, hn, h))

def nearf(one: Bool, +b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, o: Array<U32>, +pos: U32, +dist: U32, +w: Nat, +hi: {U32.to_nat(U32.shrn(pos, 1n)) == w : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(U32.sub(k, 1)) == K : Nat}, +hb: {Nat.is_lt(Nat.add(K, 2n+w), Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, Ln.near(one, o, pos, R.ob(b), k, dist)):
  match one:
    case True{}:
      run1f(b, T, e, he, h2, os, Ln.two(o, (pos - 1 : U32)), U32.shrn(pos, 1n), w, hi, k, K, hk, hb, hn, otwo(T, e, os, o, (pos - 1 : U32), h))
    case False{}:
      +s = U32.sub(U32.sub(pos, dist), R.ob(b))
      cwf(b, T, e, he, h2, os, o, s, (s + 2 : U32), U32.shrn(pos, 1n), w, hi, k, K, hk, hb, hn, h)

# the copy as Ln.copy makes it, pos's parity apart
def copyb(far: Bool, o: Array<U32>, +pos: U32, +len: U32, +dist: U32, +of: U32) -> F.Cf:
  match far:
    case True{}:
      Ln.cp_head(Array.get(U32, o, U32.shrn(pos, 1n)), U32.shrn(pos, 1n), U32.sub(U32.sub(pos, dist), of), of, U32.sub(U32.add(of, len), 1))
    case False{}:
      Ln.near(U32.is_eq(dist, 1), o, pos, of, U32.shrn(U32.add(U32.add(len, of), 1), 1n), dist)

def copyb.eq(far: Bool, -o: Array<U32>, +pos: U32, +len: U32, +dist: U32) -> {copyb(far, o, pos, len, dist, U32.and(pos, 1)) == Ln.copy(far, o, pos, len, dist) : F.Cf}:
  match far:
    case True{}:
      {==}
    case False{}:
      {==}


def copybf(far: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, o: Array<U32>, +pos: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +len: U32, +l: Nat, +hL: {U32.to_nat(len) == 1n+l : Nat}, +dist: U32, +hb: {Nat.is_lt(8n+Nat.add(l, P), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, copyb(far, o, pos, len, dist, R.ob(R.od(P)))):
  match far:
    case True{}:
      +b = R.od(P)
      +hB = nb(l, P, Arr.AR.P2(e), hb)
      +hi = R.half.ok2(pos, P, hP)
      +hl = Nt.ltB(2n+l, 8n+Nat.add(l, P), Nat.double(Arr.AR.P2(e)), Nt.le.trans(2n+l, 2n+Nat.add(l, P), 8n+Nat.add(l, P), Nt.le.addr(2n+l, P), Nt.le.addl(6n, 2n+Nat.add(l, P))), hb)
      +hw = Nt.lt.k(R.hf(R.up(b, l)), R.hf(P), Arr.AR.P2(e), Nt.lt.k(2n, Nat.add(R.hf(R.up(b, l)), R.hf(P)), Arr.AR.P2(e), Nt.lt.rw(2n+Nat.add(R.hf(R.up(b, l)), R.hf(P)), Nat.add(R.hf(R.up(b, l)), 2n+R.hf(P)), Arr.AR.P2(e), Equal.sym(Nat, Nat.add(R.hf(R.up(b, l)), 2n+R.hf(P)), 2n+Nat.add(R.hf(R.up(b, l)), R.hf(P)), Equal.trans(Nat, Nat.add(R.hf(R.up(b, l)), 2n+R.hf(P)), 1n+Nat.add(R.hf(R.up(b, l)), 1n+R.hf(P)), 2n+Nat.add(R.hf(R.up(b, l)), R.hf(P)), Arr.C4.Nat.add_succ(R.hf(R.up(b, l)), 1n+R.hf(P)), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(R.hf(R.up(b, l)), 1n+R.hf(P)), 1n+Nat.add(R.hf(R.up(b, l)), R.hf(P)), Arr.C4.Nat.add_succ(R.hf(R.up(b, l)), R.hf(P))))), Lc.NB(R.hf(R.up(b, l)), R.up(b, l), R.hf(P), Arr.AR.P2(e), Lc.half.dn(R.up(b, l)), hB))))
      cphead(b, T, e, he, h2, os, Array.get(U32, o, U32.shrn(pos, 1n)), U32.shrn(pos, 1n), R.hf(P), hi, U32.sub(U32.sub(pos, dist), R.ob(b)), U32.sub(U32.add(R.ob(b), len), 1), R.up(b, l), nof(b, e, h2, len, l, hL, hl), hB, hn2(Pk.lenn(os), P, hn), ogetw(T, e, he, h2, os, o, U32.shrn(pos, 1n), R.hf(P), hi, hw, h))
    case False{}:
      +b = R.od(P)
      +hl = Nt.ltB(3n+l, 8n+Nat.add(l, P), Nat.double(Arr.AR.P2(e)), Nt.le.trans(3n+l, 3n+Nat.add(l, P), 8n+Nat.add(l, P), Nt.le.addr(3n+l, P), Nt.le.addl(5n, 3n+Nat.add(l, P))), hb)
      nearf(U32.is_eq(dist, 1), b, T, e, he, h2, os, o, pos, dist, R.hf(P), R.half.ok2(pos, P, hP), U32.shrn(U32.add(U32.add(len, R.ob(b)), 1), 1n), R.hf(R.up(b, l)), nkw(b, e, h2, len, l, hL, hl), Lc.NB(R.hf(R.up(b, l)), R.up(b, l), R.hf(P), Arr.AR.P2(e), Lc.half.dn(R.up(b, l)), nb(l, P, Arr.AR.P2(e), hb)), hn2(Pk.lenn(os), P, hn), h)

# Exported: len lanes (one at least) copied to pos, at or past os's end
def COPYF(+far: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, o: Array<U32>, +pos: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +len: U32, +l: Nat, +hL: {U32.to_nat(len) == 1n+l : Nat}, +dist: U32, +hb: {Nat.is_lt(8n+Nat.add(l, P), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}, h: OA<T, e, os, o>) -> CO(T, e, os, Ln.copy(far, o, pos, len, dist)):
  %copyb.eq(far, o, pos, len, dist) : CO(T, e, os, _)
  %Equal.sym(U32, U32.and(pos, 1), R.ob(R.od(P)), oddp(pos, P, hP)) : CO(T, e, os, copyb(far, o, pos, len, dist, _))
  copybf(far, T, e, he, h2, os, o, pos, P, hP, len, l, hL, dist, hb, hn, h)

# Exported: two lanes at pos
def twoput(b: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, r: Array<U32> & U32, +i: U32, +w: Nat, +hi: {U32.to_nat(i) == w : Nat}, +v: U32, +hb: {Nat.is_lt(1n+w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+R.up(b, Nat.double(w))) == True{} : Bool}, h: GW(T, e, os, w, r)) -> OA<T, e, os, P.two_put(r, i, v, b)>:
  match b, r:
    case True{}, (o, +old):
      +v0 = U32.or(U32.and(old, U32.sub(U32.shln(1, U32.to_nat(16)), 1)), U32.shln(v, U32.to_nat(16)))
      oset(T, e, he, h2, os, Array.set(U32, o, i, v0), (i + 1 : U32), 1n+w, Fo.UA1(e, h2, i, w, hi, Lc.pb(e, 1n+w, hb)), U32.shrn(v, 16n), hb, Nt.lt.succ(Pk.lenn(os), 2n+Nat.double(w), hn), ohead(True{}, T, e, he, h2, os, o, old, i, w, hi, v0, Nt.lt.k(1n, w, Arr.AR.P2(e), hb), hn, x => Lc.put1.lo(old, v), h))
    case False{}, (o, +old):
      ohead(False{}, T, e, he, h2, os, o, old, i, w, hi, v, Nt.lt.k(1n, w, Arr.AR.P2(e), hb), hn, x => Nt.clash.ft({U32.and(v, 65535) == U32.and(old, 65535) : U32}, x), h)

def PUT2F(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, o: Array<U32>, +pos: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +v: U32, +hb: {Nat.is_lt(2n+P, Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}, h: OA<T, e, os, o>) -> OA<T, e, os, P.put2(o, pos, v)>:
  +hb1 = Lc.half.lt(2n+P, Arr.AR.P2(e), hb)
  +hi = R.half.ok2(pos, P, hP)
  +eo = Equal.trans(Bool, U32.is_eq(U32.and(pos, 1), 1), U32.is_eq(R.ob(R.od(P)), 1), R.od(P), Equal.cong(U32, Bool, z => U32.is_eq(z, 1), U32.and(pos, 1), R.ob(R.od(P)), oddp(pos, P, hP)), Ls.ob.is(R.od(P)))
  %Equal.sym(Bool, U32.is_eq(U32.and(pos, 1), 1), R.od(P), eo) : OA<T, e, os, P.two_put(Array.get(U32, o, U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, _)>
  twoput(R.od(P), T, e, he, h2, os, Array.get(U32, o, U32.shrn(pos, 1n)), U32.shrn(pos, 1n), R.hf(P), hi, v, hb1, hn2(Pk.lenn(os), P, hn), ogetw(T, e, he, h2, os, o, U32.shrn(pos, 1n), R.hf(P), hi, Nt.lt.k(1n, R.hf(P), Arr.AR.P2(e), hb1), h))
