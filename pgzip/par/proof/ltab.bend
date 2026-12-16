# resw.bend's tables: entry b below 256 is b, entry 256 + k is byte k of the
# 32 KiB before the region (TW, W newest first). tab makes one from the
# window's words, next one from a region's lanes and the table before it.
# Written by gen_ltab.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/fout.bend as Fo
import ../lane.bend as Ln
import ../resw.bend as Rw
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lloop.bend as Ll
import ./lres.bend as Rs

# What a table holds
# ------------------

# the first j window entries are W's bytes
def ent(c: Bool, +x: U32, +b: U32) -> Bool:
  match c:
    case True{}:
      U32.is_eq(x, U32.and(b, 255))
    case False{}:
      True{}

def TP(+T: Arr.D.BT, W: List<&2, U32>, +j: Nat) -> Bool:
  match W:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      Bool.and(ent(Nat.is_lt(Pk.lenn(r), j), Arr.AR.A.at(16n, T, 256n+Pk.lenn(r)), b), TP(T, r, j))

# a table so far: its shape, its entries bytes, the first n themselves, and
# j of the window
def GT(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat) -> Bool:
  Bool.and(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))))

# a table for the window W
def TW(+T: Arr.D.BT, +W: List<&2, U32>) -> Bool:
  GT(T, 256n, W, Pk.lenn(W))

def gt.p(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat, +h: {GT(T, n, W, j) == True{} : Bool}) -> {Arr.AR.perf(16n, T) == True{} : Bool}:
  Arr.BP.and.l(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), h)

def gt.b(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat, +h: {GT(T, n, W, j) == True{} : Bool}) -> {Rs.tb(T) == True{} : Bool}:
  Arr.BP.and.l(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j)), Arr.BP.and.r(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), h))

def gt.r(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat, +h: {GT(T, n, W, j) == True{} : Bool}) -> {Bool.and(Ll.ids(T, n), TP(T, W, j)) == True{} : Bool}:
  Arr.BP.and.r(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j)), Arr.BP.and.r(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), h))

def gt.i(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat, +h: {GT(T, n, W, j) == True{} : Bool}) -> {Ll.ids(T, n) == True{} : Bool}:
  Arr.BP.and.l(Ll.ids(T, n), TP(T, W, j), gt.r(T, n, W, j, h))

def gt.w(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat, +h: {GT(T, n, W, j) == True{} : Bool}) -> {TP(T, W, j) == True{} : Bool}:
  Arr.BP.and.r(Ll.ids(T, n), TP(T, W, j), gt.r(T, n, W, j, h))

def gt.mk(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +j: Nat, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hb: {Rs.tb(T) == True{} : Bool}, +hi: {Ll.ids(T, n) == True{} : Bool}, +hw: {TP(T, W, j) == True{} : Bool}) -> {GT(T, n, W, j) == True{} : Bool}:
  Arr.BP.and.mk(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), hp, Arr.BP.and.mk(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j)), hb, Arr.BP.and.mk(Ll.ids(T, n), TP(T, W, j), hi, hw)))

# One entry set
# -------------

def tb.p2(c: Bool, l: Arr.D.BT, r: Arr.D.BT, l2: Arr.D.BT, r2: Arr.D.BT, +hl: {Rs.tb(l) == True{} : Bool}, +hr: {Rs.tb(r) == True{} : Bool}, +hl2: {Rs.tb(l2) == True{} : Bool}, +hr2: {Rs.tb(r2) == True{} : Bool}) -> {Rs.tb(Bool.pick(Arr.D.BT, c, Arr.BTN{l2, r}, Arr.BTN{l, r2})) == True{} : Bool}:
  match c:
    case True{}:
      Arr.BP.and.mk(Rs.tb(l2), Rs.tb(r), hl2, hr)
    case False{}:
      Arr.BP.and.mk(Rs.tb(l), Rs.tb(r2), hl, hr2)

def tb.put(d: Nat, T: Arr.D.BT, +k: Nat, +v: U32, +h: {Rs.tb(T) == True{} : Bool}, +hv: {Nat.is_lt(U32.to_nat(v), 256n) == True{} : Bool}) -> {Rs.tb(Arr.AR.A.put(d, T, k, v)) == True{} : Bool}:
  match d T:
    case 0n Arr.BTL{+x}:
      hv
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(Rs.tb(l), Rs.tb(r), h)
      +hr = Arr.BP.and.r(Rs.tb(l), Rs.tb(r), h)
      tb.p2(Nat.is_lt(k, Arr.AR.P2(e)), l, r, Arr.AR.A.put(e, l, k, v), Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v), hl, hr, tb.put(e, l, k, v, hl, hv), tb.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v, hr, hv))
    case 0n Arr.BTN{l, r}:
      h
    case 1n+e Arr.BTL{x}:
      h

def ids.put(+T: Arr.D.BT, n: Nat, +x: Nat, +v: U32, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hx: {Nat.is_lt(x, Arr.AR.P2(16n)) == True{} : Bool}, +hn: {Nat.is_lt(n, 1n+x) == True{} : Bool}, +h: {Ll.ids(T, n) == True{} : Bool}) -> {Ll.ids(Arr.AR.A.put(16n, T, x, v), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(U32, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, x, v), p), Arr.AR.A.at(16n, T, p), Arr.AR.at.put.other(16n, T, x, p, v, hp, hx, Rs.lttr(p, x, Arr.AR.P2(16n), hn, hx), Lk.lt.ne(p, x, hn))) : {Bool.and(Nat.is_eq(U32.to_nat(_), p), Ll.ids(Arr.AR.A.put(16n, T, x, v), p)) == True{} : Bool}
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, T, p)), p), Ll.ids(Arr.AR.A.put(16n, T, x, v), p), Arr.BP.and.l(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, T, p)), p), Ll.ids(T, p), h), ids.put(T, p, x, v, hp, hx, Nt.lt.le1(p, x, hn), Arr.BP.and.r(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, T, p)), p), Ll.ids(T, p), h)))

def eq.to(a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %Equal.sym(Nat, a, b, e) : {Nat.is_eq(_, b) == True{} : Bool}
  Pk.eq.refl(b)

def ltw(+x: Nat, +Y: Nat, +Z: Nat, +e: {Y == Z : Nat}, +h: {Nat.is_lt(x, Z) == True{} : Bool}) -> {Nat.is_lt(x, Y) == True{} : Bool}:
  %Equal.sym(Nat, Y, Z, e) : {Nat.is_lt(x, _) == True{} : Bool}
  h

def lew(+x: Nat, +Y: Nat, +Z: Nat, +e: {Y == Z : Nat}, +h: {Nat.is_lt(x, 1n+Z) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Y) == True{} : Bool}:
  %Equal.sym(Nat, Y, Z, e) : {Nat.is_lt(x, 1n+_) == True{} : Bool}
  h

def lt.eq(+j: Nat, +k: Nat, +e: {j == k : Nat}) -> {Nat.is_lt(k, 1n+j) == True{} : Bool}:
  %e : {Nat.is_lt(_, 1n+j) == True{} : Bool}
  Nt.le.refl(j)

def lt.of(j: Nat, k: Nat, +h: {Nat.is_lt(j, 1n+k) == True{} : Bool}, +ne: {Nat.is_eq(j, k) == False{} : Bool}) -> {Nat.is_lt(j, k) == True{} : Bool}:
  match j k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, ne)
    case 0n 1n+k:
      {==}
    case 1n+j 0n:
      Nt.nolt0({Nat.is_lt(1n+j, 0n) == True{} : Bool}, j, h)
    case 1n+(+j) 1n+(+k):
      lt.of(j, k, h, ne)

def and8(+b: U32) -> {Nat.is_lt(U32.to_nat(U32.and(b, 255)), 256n) == True{} : Bool}:
  Rs.and8(b)

# entry k of the window part, j's just set
def ent.o(+k: Nat, +T: Arr.D.BT, +j: Nat, +v: U32, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hj: {Nat.is_lt(256n+j, Arr.AR.P2(16n)) == True{} : Bool}, +hk: {Nat.is_lt(256n+k, Arr.AR.P2(16n)) == True{} : Bool}, +ne: {Nat.is_eq(k, j) == False{} : Bool}) -> {Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+k) == Arr.AR.A.at(16n, T, 256n+k) : U32}:
  Arr.AR.at.put.other(16n, T, 256n+j, 256n+k, v, hp, hj, hk, ne)

# up to j nothing but j's own entry changes
def TP.keep(W: List<&2, U32>, +T: Arr.D.BT, +j: Nat, +v: U32, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hj: {Nat.is_lt(256n+j, Arr.AR.P2(16n)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(W), 1n+j) == True{} : Bool}, +h: {TP(T, W, j) == True{} : Bool}) -> {TP(Arr.AR.A.put(16n, T, 256n+j, v), W, 1n+j) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +k = Pk.lenn(r)
      +h2 = Equal.cong(Bool, Bool, z => Bool.and(ent(z, Arr.AR.A.at(16n, T, 256n+k), b), TP(T, r, j)), True{}, Nat.is_lt(k, j), Equal.sym(Bool, Nat.is_lt(k, j), True{}, hl))
      +h3 = Equal.trans(Bool, Bool.and(U32.is_eq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255)), TP(T, r, j)), TP(T, Con{b, r}, j), True{}, h2, h)
      %Equal.sym(Bool, Nat.is_lt(k, 1n+j), True{}, Nt.lt.le1(k, j, hl)) : {Bool.and(ent(_, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+k), b), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j)) == True{} : Bool}
      %Equal.sym(U32, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+k), Arr.AR.A.at(16n, T, 256n+k), ent.o(k, T, j, v, hp, hj, Rs.lttr(256n+k, 256n+j, Arr.AR.P2(16n), hl, hj), Lk.lt.ne(k, j, hl))) : {Bool.and(U32.is_eq(_, U32.and(b, 255)), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j)) == True{} : Bool}
      Arr.BP.and.mk(U32.is_eq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255)), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j), Arr.BP.and.l(U32.is_eq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255)), TP(T, r, j), h3),
        TP.keep(r, T, j, v, hp, hj, Nt.lt.le1(k, j, hl), Arr.BP.and.r(U32.is_eq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255)), TP(T, r, j), h3)))

# the head's entry, at j or past it
def TP.hd(q: Bool, +b: U32, +r: List<&2, U32>, +T: Arr.D.BT, +j: Nat, +v: U32, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hj: {Nat.is_lt(256n+j, Arr.AR.P2(16n)) == True{} : Bool}, +hq: {Nat.is_eq(j, Pk.lenn(r)) == q : Bool}, +hl: {Nat.is_lt(j, 1n+Pk.lenn(r)) == True{} : Bool}, +hv: {v == Bool.pick(U32, q, U32.and(b, 255), Pk.Sp(r, j)) : U32}, +h: {TP(T, r, j) == True{} : Bool}, ih: {Nat.is_lt(j, Pk.lenn(r)) == True{} : Bool} -> {v == Pk.Sp(r, j) : U32} -> {TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j) == True{} : Bool}) -> {TP(Arr.AR.A.put(16n, T, 256n+j, v), Con{b, r}, 1n+j) == True{} : Bool}:
  match q:
    case True{}:
      +ej = Pk.eq.true(j, Pk.lenn(r), hq)
      %Equal.sym(Bool, Nat.is_lt(Pk.lenn(r), 1n+j), True{}, lt.eq(j, Pk.lenn(r), ej)) : {Bool.and(ent(_, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+Pk.lenn(r)), b), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j)) == True{} : Bool}
      %Equal.sym(U32, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+Pk.lenn(r)), U32.and(b, 255), Equal.trans(U32, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+Pk.lenn(r)), Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+j), U32.and(b, 255), Equal.cong(Nat, U32, z => Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+z), Pk.lenn(r), j, Equal.sym(Nat, j, Pk.lenn(r), ej)),
    Equal.trans(U32, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+j), v, U32.and(b, 255), Arr.AR.at.put.same(16n, T, 256n+j, v, hp),
    hv))) : {Bool.and(U32.is_eq(_, U32.and(b, 255)), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j)) == True{} : Bool}
      Arr.BP.and.mk(U32.is_eq(U32.and(b, 255), U32.and(b, 255)), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j), Nt.ueqr(U32.and(b, 255)), TP.keep(r, T, j, v, hp, hj, lt.eq(j, Pk.lenn(r), ej), h))
    case False{}:
      +hlt = lt.of(j, Pk.lenn(r), hl, hq)
      %Equal.sym(Bool, Nat.is_lt(Pk.lenn(r), 1n+j), False{}, Nt.le.nlt(1n+j, Pk.lenn(r), hlt)) : {Bool.and(ent(_, Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, 256n+j, v), 256n+Pk.lenn(r)), b), TP(Arr.AR.A.put(16n, T, 256n+j, v), r, 1n+j)) == True{} : Bool}
      ih(hlt, hv)

def TP.set(W: List<&2, U32>, +T: Arr.D.BT, +j: Nat, +v: U32, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hj: {Nat.is_lt(256n+j, Arr.AR.P2(16n)) == True{} : Bool}, +hl: {Nat.is_lt(j, Pk.lenn(W)) == True{} : Bool}, +hv: {v == Pk.Sp(W, j) : U32}, +h: {TP(T, W, j) == True{} : Bool}) -> {TP(Arr.AR.A.put(16n, T, 256n+j, v), W, 1n+j) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hr = Arr.BP.and.r(ent(Nat.is_lt(Pk.lenn(r), j), Arr.AR.A.at(16n, T, 256n+Pk.lenn(r)), b), TP(T, r, j), h)
      TP.hd(Nat.is_eq(j, Pk.lenn(r)), b, r, T, j, v, hp, hj, {==}, hl, hv, hr, hh => hw => TP.set(r, T, j, v, hp, hj, hh, hw, hr))

# W's bytes are bytes
def Sp.lt(W: List<&2, U32>, +j: Nat) -> {Nat.is_lt(U32.to_nat(Pk.Sp(W, j)), 256n) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Rs.tb.pick(Nat.is_eq(j, Pk.lenn(r)), U32.and(b, 255), Pk.Sp(r, j), and8(b), Sp.lt(r, j))

# Exported: the next window entry set
def GSET(+n: Nat, +W: List<&2, U32>, +T: Arr.D.BT, +j: Nat, +v: U32, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hj: {Nat.is_lt(256n+j, Arr.AR.P2(16n)) == True{} : Bool}, +hn: {Nat.is_lt(n, 257n+j) == True{} : Bool}, +hl: {Nat.is_lt(j, Pk.lenn(W)) == True{} : Bool}, +hv: {v == Pk.Sp(W, j) : U32}, +h: {GT(T, n, W, j) == True{} : Bool}) -> {GT(Arr.AR.A.put(16n, T, 256n+j, v), n, W, 1n+j) == True{} : Bool}:
  +hb = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), 256n), Nat.is_lt(U32.to_nat(Pk.Sp(W, j)), 256n), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), 256n), v, Pk.Sp(W, j), hv), Sp.lt(W, j))
  gt.mk(Arr.AR.A.put(16n, T, 256n+j, v), n, W, 1n+j, Arr.AR.perf.put(16n, T, 256n+j, v, hp), tb.put(16n, T, 256n+j, v, gt.b(T, n, W, j, h), hb), ids.put(T, n, 256n+j, v, hp, hj, hn, gt.i(T, n, W, j, h)), TP.set(W, T, j, v, hp, hj, hl, hv, gt.w(T, n, W, j, h)))

# with a name for 2^16, so that it is never computed
def GSETP(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +n: Nat, +W: List<&2, U32>, +T: Arr.D.BT, +j: Nat, +v: U32, +hj: {Nat.is_lt(256n+j, P) == True{} : Bool}, +hn: {Nat.is_lt(n, 257n) == True{} : Bool}, +hl: {Nat.is_lt(j, Pk.lenn(W)) == True{} : Bool}, +hv: {v == Pk.Sp(W, j) : U32}, +h: {GT(T, n, W, j) == True{} : Bool}) -> {GT(Arr.AR.A.put(16n, T, 256n+j, v), n, W, 1n+j) == True{} : Bool}:
  GSET(n, W, T, j, v, gt.p(T, n, W, j, h), ltw(256n+j, Arr.AR.P2(16n), P, hP, hj), Nt.le.trans(n, 256n, 256n+j, hn, {==}), hl, hv, h)

def SETE(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +x: U32, +k: Nat, +hx: {U32.to_nat(x) == k : Nat}, +hk: {Nat.is_lt(k, P) == True{} : Bool}, +v: U32) -> {Array.set(U32, Arr.AR.toArr(T), x, v) == Arr.AR.toArr(Arr.AR.A.put(16n, T, k, v)) : Array<U32>}:
  Fo.SET(16n, {==}, T, hp, x, k, v, hx, ltw(k, Arr.AR.P2(16n), P, hP, hk))

# tab: the window's words
# -----------------------

def dd(+i: Nat) -> Nat:
  Nat.double(Nat.double(i))

# (P a name, as 2^16 must not be computed)
def prd2(+j: Nat, +P: Nat, +h: {Nat.is_lt(259n+j, P) == True{} : Bool}) -> {Nat.is_lt(258n+j, P) == True{} : Bool}:
  Pk.lt.pred(258n+j, P, h)

def prd1(+j: Nat, +P: Nat, +h: {Nat.is_lt(258n+j, P) == True{} : Bool}) -> {Nat.is_lt(257n+j, P) == True{} : Bool}:
  Pk.lt.pred(257n+j, P, h)

def prd0(+j: Nat, +P: Nat, +h: {Nat.is_lt(257n+j, P) == True{} : Bool}) -> {Nat.is_lt(256n+j, P) == True{} : Bool}:
  Pk.lt.pred(256n+j, P, h)

def ltm(+k: Nat, +i: Nat, +m: Nat, +hn: {Nat.add(1n+k, i) == m : Nat}) -> {Nat.is_lt(i, m) == True{} : Bool}:
  %hn : {Nat.is_lt(i, _) == True{} : Bool}
  Rs.leadd(i, k)

def le.eq(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  %e : {Nat.is_lt(a, 1n+_) == True{} : Bool}
  Nt.le.refl(a)

def le.bd(+e: Nat, +x: Nat, +h: {Nat.is_lt(x, 1n+Arr.AR.P2(e)) == True{} : Bool}) -> {Nat.is_lt(x, Lk.Bd(e)) == True{} : Bool}:
  Nt.ltB(x, Arr.AR.P2(e), Lk.Bd(e), h, Lc.bdp(e))

def ua1(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +x: U32, +j: Nat, +hx: {U32.to_nat(x) == 256n+j : Nat}, +h: {Nat.is_lt(257n+j, Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat((x + 1 : U32)) == 257n+j : Nat}:
  Fo.UA1(e, h2, x, 256n+j, hx, Lc.pb(e, 257n+j, h))

def ua2(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +x: U32, +j: Nat, +hx: {U32.to_nat(x) == 256n+j : Nat}, +h: {Nat.is_lt(258n+j, Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat((x + 2 : U32)) == 258n+j : Nat}:
  Fo.UA2(e, h2, x, 256n+j, hx, Lc.pb(e, 258n+j, h))

def ua3(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +x: U32, +j: Nat, +hx: {U32.to_nat(x) == 256n+j : Nat}, +h: {Nat.is_lt(259n+j, Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat((x + 3 : U32)) == 259n+j : Nat}:
  Fo.UA3(e, h2, x, 256n+j, hx, Lc.pb(e, 259n+j, h))

def ua4(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +x: U32, +j: Nat, +hx: {U32.to_nat(x) == 256n+j : Nat}, +h: {Nat.is_lt(260n+j, 1n+Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat((x + 4 : U32)) == 260n+j : Nat}:
  Fo.UA4(e, h2, x, 256n+j, hx, le.bd(e, 260n+j, h))

# the four entries of word v
def put4(+T: Arr.D.BT, +j: Nat, +v: U32) -> Arr.D.BT:
  Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255)), 259n+j, U32.shrn(v, 24n))

def PUT4(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +hp: {Arr.AR.perf(16n, T) == True{} : Bool}, +w: Arr.D.BT, +x: U32, +j: Nat, +hx: {U32.to_nat(x) == 256n+j : Nat}, +hj: {Nat.is_lt(259n+j, P) == True{} : Bool}, +v: U32) -> {Rw.tb_put((Arr.AR.toArr(w), v), Arr.AR.toArr(T), x) == Rw.Tb{Arr.AR.toArr(put4(T, j, v)), Arr.AR.toArr(w)} : Rw.Tb}:
  +h2 = prd2(j, P, hj)
  +h1 = prd1(j, P, h2)
  +h0 = prd0(j, P, h1)
  +p1 = Arr.AR.perf.put(16n, T, 256n+j, U32.and(v, 255), hp)
  +p2 = Arr.AR.perf.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255), p1)
  +p3 = Arr.AR.perf.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255), p2)
  Equal.trans(Rw.Tb, Rw.Tb{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Arr.AR.toArr(T), x, U32.and(v, 255)), (x + 1 : U32), U32.and(U32.shrn(v, 8n), 255)), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Rw.Tb{Array.set(U32, Array.set(U32, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255))), (x + 1 : U32), U32.and(U32.shrn(v, 8n), 255)), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Rw.Tb{Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255)), 259n+j, U32.shrn(v, 24n))), Arr.AR.toArr(w)}, Equal.cong(Array<U32>, Rw.Tb, z => Rw.Tb{Array.set(U32, Array.set(U32, Array.set(U32, z, (x + 1 : U32), U32.and(U32.shrn(v, 8n), 255)), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Array.set(U32, Arr.AR.toArr(T), x, U32.and(v, 255)), Arr.AR.toArr(Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255))), SETE(P, hP, T, hp, x, 256n+j, hx, h0, U32.and(v, 255))),
    Equal.trans(Rw.Tb, Rw.Tb{Array.set(U32, Array.set(U32, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255))), (x + 1 : U32), U32.and(U32.shrn(v, 8n), 255)), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Rw.Tb{Array.set(U32, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255))), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Rw.Tb{Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255)), 259n+j, U32.shrn(v, 24n))), Arr.AR.toArr(w)}, Equal.cong(Array<U32>, Rw.Tb, z => Rw.Tb{Array.set(U32, Array.set(U32, z, (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255))), (x + 1 : U32), U32.and(U32.shrn(v, 8n), 255)), Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255))), SETE(P, hP, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), p1, (x + 1 : U32), 257n+j, ua1(16n, {==}, x, j, hx, ltw(257n+j, Arr.AR.P2(16n), P, hP, h1)), h1, U32.and(U32.shrn(v, 8n), 255))),
    Equal.trans(Rw.Tb, Rw.Tb{Array.set(U32, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255))), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Rw.Tb{Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255))), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Rw.Tb{Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255)), 259n+j, U32.shrn(v, 24n))), Arr.AR.toArr(w)}, Equal.cong(Array<U32>, Rw.Tb, z => Rw.Tb{Array.set(U32, z, (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(w)}, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255))), (x + 2 : U32), U32.and(U32.shrn(v, 16n), 255)), Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255))), SETE(P, hP, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), p2, (x + 2 : U32), 258n+j, ua2(16n, {==}, x, j, hx, ltw(258n+j, Arr.AR.P2(16n), P, hP, h2)), h2, U32.and(U32.shrn(v, 16n), 255))),
    Equal.cong(Array<U32>, Rw.Tb, z => Rw.Tb{z, Arr.AR.toArr(w)}, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255))), (x + 3 : U32), U32.shrn(v, 24n)), Arr.AR.toArr(Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255)), 259n+j, U32.shrn(v, 24n))), SETE(P, hP, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+j, U32.and(v, 255)), 257n+j, U32.and(U32.shrn(v, 8n), 255)), 258n+j, U32.and(U32.shrn(v, 16n), 255)), p3, (x + 3 : U32), 259n+j, ua3(16n, {==}, x, j, hx, ltw(259n+j, Arr.AR.P2(16n), P, hP, hj)), hj, U32.shrn(v, 24n))))))

def s24(+x: U32) -> {U32.shrn(x, 24n) == U32.and(U32.shrn(x, 24n), 255) : U32}:
  %Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), R.b4.of(x)) : {U32.shrn(_, 24n) == U32.and(U32.shrn(_, 24n), 255) : U32}
  Equal.trans(U32, U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 24n), By.b4(By.byte3(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 24n), 255), By.shr24(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 24n), 255), By.b4(By.byte3(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get3(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x))))

# byte k of an array that holds os
def BA.hd(q: Bool, +e: Nat, +y: Arr.D.BT, +b: U32, +r: List<&2, U32>, +k: Nat, +hq: {Nat.is_eq(k, Pk.lenn(r)) == q : Bool}, +hk: {Nat.is_lt(k, 1n+Pk.lenn(r)) == True{} : Bool}, +h: {Rs.BA(e, y, Con{b, r}) == True{} : Bool}, ih: {Nat.is_lt(k, Pk.lenn(r)) == True{} : Bool} -> {Pk.M.byte(e, y, k) == Pk.Sp(r, k) : U32}) -> {Pk.M.byte(e, y, k) == Bool.pick(U32, q, U32.and(b, 255), Pk.Sp(r, k)) : U32}:
  match q:
    case True{}:
      %Equal.sym(Nat, k, Pk.lenn(r), Pk.eq.true(k, Pk.lenn(r), hq)) : {Pk.M.byte(e, y, _) == U32.and(b, 255) : U32}
      Nt.ueq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255), Arr.BP.and.l(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), Rs.BA(e, y, r), h))
    case False{}:
      ih(lt.of(k, Pk.lenn(r), hk, hq))

def BA.at(+e: Nat, +y: Arr.D.BT, os: List<&2, U32>, +h: {Rs.BA(e, y, os) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Pk.lenn(os)) == True{} : Bool}) -> {Pk.M.byte(e, y, k) == Pk.Sp(os, k) : U32}:
  match os:
    case Nil{}:
      Nt.nolt0({Pk.M.byte(e, y, k) == 0 : U32}, k, hk)
    case Con{+b, +r}:
      BA.hd(Nat.is_eq(k, Pk.lenn(r)), e, y, b, r, k, {==}, hk, h, hh => BA.at(e, y, r, Arr.BP.and.r(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), Rs.BA(e, y, r), h), k, hh))

def wb0(+e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +i: Nat, +hk: {Nat.is_lt(dd(i), Pk.lenn(W)) == True{} : Bool}) -> {U32.and(Arr.AR.A.at(e, w, i), 255) == Pk.Sp(W, dd(i)) : U32}:
  Equal.trans(U32, U32.and(Arr.AR.A.at(e, w, i), 255), Pk.M.byte(e, w, dd(i)), Pk.Sp(W, dd(i)), Equal.sym(U32, Pk.M.byte(e, w, dd(i)), U32.and(Arr.AR.A.at(e, w, i), 255), Rs.qr(e, w, dd(i), i, 0n, Pk.q4.c0(i), Pk.r4.c0(i))),
    BA.at(e, w, W, hw, dd(i), hk))

def wb1(+e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +i: Nat, +hk: {Nat.is_lt(1n+dd(i), Pk.lenn(W)) == True{} : Bool}) -> {U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 8n), 255) == Pk.Sp(W, 1n+dd(i)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 8n), 255), Pk.M.byte(e, w, 1n+dd(i)), Pk.Sp(W, 1n+dd(i)), Equal.sym(U32, Pk.M.byte(e, w, 1n+dd(i)), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 8n), 255), Rs.qr(e, w, 1n+dd(i), i, 1n, Pk.q4.c1(i), Pk.r4.c1(i))),
    BA.at(e, w, W, hw, 1n+dd(i), hk))

def wb2(+e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +i: Nat, +hk: {Nat.is_lt(2n+dd(i), Pk.lenn(W)) == True{} : Bool}) -> {U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 16n), 255) == Pk.Sp(W, 2n+dd(i)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 16n), 255), Pk.M.byte(e, w, 2n+dd(i)), Pk.Sp(W, 2n+dd(i)), Equal.sym(U32, Pk.M.byte(e, w, 2n+dd(i)), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 16n), 255), Rs.qr(e, w, 2n+dd(i), i, 2n, Pk.q4.c2(i), Pk.r4.c2(i))),
    BA.at(e, w, W, hw, 2n+dd(i), hk))

def wb3(+e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +i: Nat, +hk: {Nat.is_lt(3n+dd(i), Pk.lenn(W)) == True{} : Bool}) -> {U32.shrn(Arr.AR.A.at(e, w, i), 24n) == Pk.Sp(W, 3n+dd(i)) : U32}:
  Equal.trans(U32, U32.shrn(Arr.AR.A.at(e, w, i), 24n), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 24n), 255), Pk.Sp(W, 3n+dd(i)), s24(Arr.AR.A.at(e, w, i)),
    Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 24n), 255), Pk.M.byte(e, w, 3n+dd(i)), Pk.Sp(W, 3n+dd(i)), Equal.sym(U32, Pk.M.byte(e, w, 3n+dd(i)), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 24n), 255), Rs.qr(e, w, 3n+dd(i), i, 3n, Pk.q4.c3(i), Pk.r4.c3(i))),
    BA.at(e, w, W, hw, 3n+dd(i), hk)))

def G4(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +n: Nat, +hn: {Nat.is_lt(n, 257n) == True{} : Bool}, +e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +T: Arr.D.BT, +i: Nat, +hj: {Nat.is_lt(259n+dd(i), P) == True{} : Bool}, +hl: {Nat.is_lt(3n+dd(i), Pk.lenn(W)) == True{} : Bool}, +h: {GT(T, n, W, dd(i)) == True{} : Bool}) -> {GT(put4(T, dd(i), Arr.AR.A.at(e, w, i)), n, W, dd(1n+i)) == True{} : Bool}:
  +h2 = prd2(dd(i), P, hj)
  +h1 = prd1(dd(i), P, h2)
  +h0 = prd0(dd(i), P, h1)
  +l2 = Pk.lt.pred(2n+dd(i), Pk.lenn(W), hl)
  +l1 = Pk.lt.pred(1n+dd(i), Pk.lenn(W), l2)
  +l0 = Pk.lt.pred(dd(i), Pk.lenn(W), l1)
  +g1 = GSETP(P, hP, n, W, T, dd(i), U32.and(Arr.AR.A.at(e, w, i), 255), h0, hn, l0, wb0(e, w, W, hw, i, l0), h)
  +g2 = GSETP(P, hP, n, W, Arr.AR.A.put(16n, T, 256n+dd(i), U32.and(Arr.AR.A.at(e, w, i), 255)), 1n+dd(i), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 8n), 255), h1, hn, l1, wb1(e, w, W, hw, i, l1), g1)
  +g3 = GSETP(P, hP, n, W, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+dd(i), U32.and(Arr.AR.A.at(e, w, i), 255)), 257n+dd(i), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 8n), 255)), 2n+dd(i), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 16n), 255), h2, hn, l2, wb2(e, w, W, hw, i, l2), g2)
  +g4 = GSETP(P, hP, n, W, Arr.AR.A.put(16n, Arr.AR.A.put(16n, Arr.AR.A.put(16n, T, 256n+dd(i), U32.and(Arr.AR.A.at(e, w, i), 255)), 257n+dd(i), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 8n), 255)), 258n+dd(i), U32.and(U32.shrn(Arr.AR.A.at(e, w, i), 16n), 255)), 3n+dd(i), U32.shrn(Arr.AR.A.at(e, w, i), 24n), hj, hn, hl, wb3(e, w, W, hw, i, hl), g3)
  g4

# what a table loop leaves
def TR(+n: Nat, +W: List<&2, U32>, +w: Arr.D.BT, +j: Nat, -r: Rw.Tb) -> Data:
  Sigma<&2, &2, Arr.D.BT, T => +Sigma<{r == Rw.Tb{Arr.AR.toArr(T), Arr.AR.toArr(w)} : Rw.Tb}, _ => {GT(T, n, W, j) == True{} : Bool}>>

def TR.tr(+n: Nat, +W: List<&2, U32>, +w: Arr.D.BT, +j: Nat, -r: Rw.Tb, -r2: Rw.Tb, +er: {r == r2 : Rw.Tb}, s: TR(n, W, w, j, r2)) -> TR(n, W, w, j, r):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.trans(Rw.Tb, r, r2, Rw.Tb{Arr.AR.toArr(T), Arr.AR.toArr(w)}, er, q), h))

def TR.at(+n: Nat, +W: List<&2, U32>, +w: Arr.D.BT, +T: Arr.D.BT, +i: Nat, +m: Nat, +hn: {i == m : Nat}, +h: {GT(T, n, W, dd(i)) == True{} : Bool}) -> {GT(T, n, W, dd(m)) == True{} : Bool}:
  %hn : {GT(T, n, W, dd(_)) == True{} : Bool}
  h

# 4 (i + 1) is inside when i is below m
def in4m(+k: Nat, +i: Nat, +m: Nat, +hn: {Nat.add(1n+k, i) == m : Nat}) -> {Nat.is_lt(3n+dd(i), dd(m)) == True{} : Bool}:
  %hn : {Nat.is_lt(3n+dd(i), dd(_)) == True{} : Bool}
  Nt.DM(Nat.double(i), Nat.double(Nat.add(k, i)), Nt.DM(i, Nat.add(k, i), Rs.leadd(i, k)))

def WIN(N: Nat, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +n: Nat, +hn0: {Nat.is_lt(n, 257n) == True{} : Bool}, +e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hwp: {Arr.AR.perf(e, w) == True{} : Bool}, +m: Nat, +hm: {dd(m) == Pk.lenn(W) : Nat}, +hme: {Nat.is_lt(m, 1n+Arr.AR.P2(e)) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hq: {Nat.is_lt(256n+dd(m), 1n+P) == True{} : Bool}, +T: Arr.D.BT, +x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +y: U32, +hy: {U32.to_nat(y) == 256n+dd(i) : Nat}, +hn: {Nat.add(N, i) == m : Nat}, +h: {GT(T, n, W, dd(i)) == True{} : Bool}) -> TR(n, W, w, dd(m), Rw.tb_win(N, Rw.Tb{Arr.AR.toArr(T), Arr.AR.toArr(w)}, x, y)):
  match N:
    case 0n:
      (T, ({==}, TR.at(n, W, w, T, i, m, hn, h)))
    case 1n+(+k):
      +hi = Nt.lt.le2(i, m, Arr.AR.P2(e), ltm(k, i, m, hn), hme)
      +v = Arr.AR.A.at(e, w, i)
      +T2 = put4(T, dd(i), v)
      +hj = Nt.lt.le2(259n+dd(i), 256n+dd(m), P, in4m(k, i, m, hn), hq)
      +hl = Nt.lt.le2(3n+dd(i), dd(m), Pk.lenn(W), in4m(k, i, m, hn), le.eq(dd(m), Pk.lenn(W), hm))
      +hp = gt.p(T, n, W, dd(i), h)
      TR.tr(n, W, w, dd(m), Rw.tb_win(k, Rw.tb_put(Array.get(U32, Arr.AR.toArr(w), x), Arr.AR.toArr(T), y), (x + 1 : U32), (y + 4 : U32)), Rw.tb_win(k, Rw.Tb{Arr.AR.toArr(T2), Arr.AR.toArr(w)}, (x + 1 : U32), (y + 4 : U32)),
        Equal.cong(Rw.Tb, Rw.Tb, z => Rw.tb_win(k, z, (x + 1 : U32), (y + 4 : U32)), Rw.tb_put(Array.get(U32, Arr.AR.toArr(w), x), Arr.AR.toArr(T), y), Rw.Tb{Arr.AR.toArr(T2), Arr.AR.toArr(w)}, Equal.trans(Rw.Tb, Rw.tb_put(Array.get(U32, Arr.AR.toArr(w), x), Arr.AR.toArr(T), y), Rw.tb_put((Arr.AR.toArr(w), v), Arr.AR.toArr(T), y), Rw.Tb{Arr.AR.toArr(T2), Arr.AR.toArr(w)}, Equal.cong(Array<U32> & U32, Rw.Tb, z => Rw.tb_put(z, Arr.AR.toArr(T), y), Array.get(U32, Arr.AR.toArr(w), x), (Arr.AR.toArr(w), v), Fo.GET(e, he, w, hwp, x, i, hx, hi)), PUT4(P, hP, T, hp, w, y, dd(i), hy, hj, v))),
        WIN(k, P, hP, n, hn0, e, w, W, hw, he, hwp, m, hm, hme, h2, hq, T2, (x + 1 : U32), 1n+i, Lk.succ.ok(e, h2, x, i, hx, le.bd(e, 1n+i, Nt.le.trans(1n+i, m, Arr.AR.P2(e), ltm(k, i, m, hn), hme))), (y + 4 : U32), ua4(16n, {==}, y, dd(i), hy, lew(260n+dd(i), Arr.AR.P2(16n), P, hP, Nt.le.trans(260n+dd(i), 256n+dd(m), P, in4m(k, i, m, hn), hq))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), G4(P, hP, n, hn0, e, w, W, hw, T, i, hj, hl, h)))

# blank: the entries below 256
# ----------------------------

def TP0(+T: Arr.D.BT, W: List<&2, U32>) -> {TP(T, W, 0n) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      %Equal.sym(Bool, Nat.is_lt(Pk.lenn(r), 0n), False{}, Pk.lt0(Pk.lenn(r))) : {Bool.and(ent(_, Arr.AR.A.at(16n, T, 256n+Pk.lenn(r)), b), TP(T, r, 0n)) == True{} : Bool}
      TP0(T, r)

def tb.Z(d: Nat) -> {Rs.tb(Pk.Zt(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      Arr.BP.and.mk(Rs.tb(Pk.Zt(e)), Rs.tb(Pk.Zt(e)), tb.Z(e), tb.Z(e))

# a table with its first n entries themselves
def IT(+n: Nat, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, T => +Sigma<{r == Arr.AR.toArr(T) : Array<U32>}, _ => {GT(T, n, [], 0n) == True{} : Bool}>>

def IT.tr(+n: Nat, -r: Array<U32>, -r2: Array<U32>, +er: {r == r2 : Array<U32>}, s: IT(n, r2)) -> IT(n, r):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.trans(Array<U32>, r, r2, Arr.AR.toArr(T), er, q), h))

def IT.at(+T: Arr.D.BT, +i: Nat, +m: Nat, +hn: {i == m : Nat}, +h: {GT(T, i, [], 0n) == True{} : Bool}) -> {GT(T, m, [], 0n) == True{} : Bool}:
  %hn : {GT(T, _, [], 0n) == True{} : Bool}
  h

def ids.new(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +hi: {Nat.is_lt(i, 256n) == True{} : Bool}, +hiP: {Nat.is_lt(i, P) == True{} : Bool}, +h: {GT(T, i, [], 0n) == True{} : Bool}) -> {GT(Arr.AR.A.put(16n, T, i, x), 1n+i, [], 0n) == True{} : Bool}:
  +hp = gt.p(T, i, [], 0n, h)
  +hi2 = ltw(i, Arr.AR.P2(16n), P, hP, hiP)
  gt.mk(Arr.AR.A.put(16n, T, i, x), 1n+i, [], 0n, Arr.AR.perf.put(16n, T, i, x, hp), tb.put(16n, T, i, x, gt.b(T, i, [], 0n, h), Nt.lt.rw(U32.to_nat(x), i, 256n, hx, hi)),
    Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, i, x), i)), i), Ll.ids(Arr.AR.A.put(16n, T, i, x), i), eq.to(U32.to_nat(Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, i, x), i)), i, Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, i, x), i)), U32.to_nat(x), i, Equal.cong(U32, Nat, z => U32.to_nat(z), Arr.AR.A.at(16n, Arr.AR.A.put(16n, T, i, x), i), x, Arr.AR.at.put.same(16n, T, i, x, hp)), hx)), ids.put(T, i, i, x, hp, hi2, Nt.le.refl(i), gt.i(T, i, [], 0n, h))), {==})

def BYTES(N: Nat, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +m: Nat, +hm: {Nat.is_lt(m, 257n) == True{} : Bool}, +hmP: {Nat.is_lt(m, 1n+P) == True{} : Bool}, +T: Arr.D.BT, +x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +hn: {Nat.add(N, i) == m : Nat}, +h: {GT(T, i, [], 0n) == True{} : Bool}) -> IT(m, Rw.tb_bytes(N, Arr.AR.toArr(T), x)):
  match N:
    case 0n:
      (T, ({==}, IT.at(T, i, m, hn, h)))
    case 1n+(+k):
      +him = ltm(k, i, m, hn)
      +hiP = Nt.lt.le2(i, m, P, him, hmP)
      +T2 = Arr.AR.A.put(16n, T, i, x)
      IT.tr(m, Rw.tb_bytes(k, Array.set(U32, Arr.AR.toArr(T), x, x), (x + 1 : U32)), Rw.tb_bytes(k, Arr.AR.toArr(T2), (x + 1 : U32)), Equal.cong(Array<U32>, Array<U32>, z => Rw.tb_bytes(k, z, (x + 1 : U32)), Array.set(U32, Arr.AR.toArr(T), x, x), Arr.AR.toArr(T2), SETE(P, hP, T, gt.p(T, i, [], 0n, h), x, i, hx, hiP, x)),
        BYTES(k, P, hP, m, hm, hmP, T2, (x + 1 : U32), 1n+i, Lk.succ.ok(16n, {==}, x, i, hx, le.bd(16n, 1n+i, lew(1n+i, Arr.AR.P2(16n), P, hP, Nt.le.trans(1n+i, m, P, him, hmP)))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), ids.new(P, hP, T, x, i, hx, Nt.lt.le2(i, m, 256n, him, hm), hiP, h)))

# Exported: a table but for its window
def BLANK(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +hPb: {Nat.is_lt(256n, 1n+P) == True{} : Bool}) -> IT(256n, Rw.blank()):
  IT.tr(256n, Rw.tb_bytes(256n, Array.new(U32, 16n, 0), 0), Rw.tb_bytes(256n, Arr.AR.toArr(Pk.Zt(16n)), 0), Equal.cong(Array<U32>, Array<U32>, z => Rw.tb_bytes(256n, z, 0), Array.new(U32, 16n, 0), Arr.AR.toArr(Pk.Zt(16n)), Pk.Zt.new(16n)),
    BYTES(256n, P, hP, 256n, {==}, hPb, Pk.Zt(16n), 0, 0n, {==}, {==}, gt.mk(Pk.Zt(16n), 0n, [], 0n, Pk.Zt.perf(16n), tb.Z(16n), {==}, {==})))

# any window's first 0 bytes
def GT0(+T: Arr.D.BT, +n: Nat, +W: List<&2, U32>, +h: {GT(T, n, [], 0n) == True{} : Bool}) -> {GT(T, n, W, 0n) == True{} : Bool}:
  gt.mk(T, n, W, 0n, gt.p(T, n, [], 0n, h), gt.b(T, n, [], 0n, h), gt.i(T, n, [], 0n, h), TP0(T, W))

# an array that is a table for W
def AT(+W: List<&2, U32>, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, T => +Sigma<{r == Arr.AR.toArr(T) : Array<U32>}, _ => {TW(T, W) == True{} : Bool}>>

def AT.tr(+W: List<&2, U32>, -r: Array<U32>, -r2: Array<U32>, +er: {r == r2 : Array<U32>}, s: AT(W, r2)) -> AT(W, r):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.trans(Array<U32>, r, r2, Arr.AR.toArr(T), er, q), h))

def AT.w(+T: Arr.D.BT, +W: List<&2, U32>, +j: Nat, +hj: {j == Pk.lenn(W) : Nat}, +h: {GT(T, 256n, W, j) == True{} : Bool}) -> {TW(T, W) == True{} : Bool}:
  %hj : {GT(T, 256n, W, _) == True{} : Bool}
  h

def AT.of(+W: List<&2, U32>, +w: Arr.D.BT, +j: Nat, +hj: {j == Pk.lenn(W) : Nat}, -r: Rw.Tb, s: TR(256n, W, w, j, r)) -> AT(W, Rw.tb_out(r)):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.cong(Rw.Tb, Array<U32>, z => Rw.tb_out(z), r, Rw.Tb{Arr.AR.toArr(T), Arr.AR.toArr(w)}, q), AT.w(T, W, j, hj, h)))

def TAB.b(+e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hwp: {Arr.AR.perf(e, w) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +m: Nat, +hm: {dd(m) == Pk.lenn(W) : Nat}, +hme: {Nat.is_lt(m, 1n+Arr.AR.P2(e)) == True{} : Bool}, +hq: {Nat.is_lt(256n+dd(m), 1n+P) == True{} : Bool}, -b: Array<U32>, s: IT(256n, b)) -> AT(W, Rw.tb_out(Rw.tb_win(m, Rw.Tb{b, Arr.AR.toArr(w)}, 0, 256))):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          AT.tr(W, Rw.tb_out(Rw.tb_win(m, Rw.Tb{b, Arr.AR.toArr(w)}, 0, 256)), Rw.tb_out(Rw.tb_win(m, Rw.Tb{Arr.AR.toArr(T), Arr.AR.toArr(w)}, 0, 256)), Equal.cong(Array<U32>, Array<U32>, z => Rw.tb_out(Rw.tb_win(m, Rw.Tb{z, Arr.AR.toArr(w)}, 0, 256)), b, Arr.AR.toArr(T), q),
            AT.of(W, w, dd(m), hm, Rw.tb_win(m, Rw.Tb{Arr.AR.toArr(T), Arr.AR.toArr(w)}, 0, 256), WIN(m, P, hP, 256n, {==}, e, w, W, hw, he, hwp, m, hm, hme, h2, hq, T, 0, 0n, {==}, 256, {==}, Rs.ad0(m), GT0(T, 256n, W, h))))

# Exported: the table made from the window's words
def TAB(+e: Nat, +w: Arr.D.BT, +W: List<&2, U32>, +hw: {Rs.BA(e, w, W) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hwp: {Arr.AR.perf(e, w) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +hm: {dd(8192n) == Pk.lenn(W) : Nat}, +hme: {Nat.is_lt(8192n, 1n+Arr.AR.P2(e)) == True{} : Bool}, +hq: {Nat.is_lt(256n+dd(8192n), 1n+P) == True{} : Bool}, +hPb: {Nat.is_lt(256n, 1n+P) == True{} : Bool}) -> AT(W, Rw.tab(Arr.AR.toArr(w))):
  TAB.b(e, w, W, hw, he, hwp, h2, P, hP, 8192n, hm, hme, hq, Rw.blank(), BLANK(P, hP, hPb))
