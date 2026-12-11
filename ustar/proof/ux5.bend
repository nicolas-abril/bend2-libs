# complete, part 5: the pax-aware walk over any archive SPEC accepts. WX
# goes down the Tar derivation (a fuel fu with it, the walk's own fuels f
# and g beside): an End reads as the end (WEND), an Entry as its member
# (WE, WENT), a PaxX names the entry after it (WPX, WPXE), a PaxG is
# skipped (WPG). CMPd is the law at pack_sized's depth.
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../LAWS.bend as Laws
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./sl.bend as SL
import ./cf2.bend as CF2
import ./tar5.bend as T5
import ./hx.bend as HX
import ./ux1.bend as X1
import ./ux2.bend as X2
import ./ux3.bend as X3
import ./ux4.bend as X4
import ./ux2s.bend as X2s
import ./sz.bend as SZ
import ./dec.bend as DC
import ../../u64/PROOF.bend as UP
import ../../u64/proof/nat.bend as Nx

def LA3(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>) -> {List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))) == BL.app(a, BL.app(b, BL.app(c, d))) : List<&2, U32>}:
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, b, List.append(&2, U32, c, d)), List.append(&2, U32, b, BL.app(c, d)), BL.app(b, BL.app(c, d)), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, b, l), List.append(&2, U32, c, d), BL.app(c, d), SL.LA(c, d)), SL.LA(b, BL.app(c, d)))
  Equal.trans(List<&2, U32>, List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))), List.append(&2, U32, a, BL.app(b, BL.app(c, d))), BL.app(a, BL.app(b, BL.app(c, d))), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, a, l), List.append(&2, U32, b, List.append(&2, U32, c, d)), BL.app(b, BL.app(c, d)), e2), SL.LA(a, BL.app(b, BL.app(c, d))))

# the packed archive
def AA(d: Nat, xs: List<&2, U32>) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))

# Fuel and lengths
# ----------------

# a block of 512 and more before lr in LR: a fuel step
def FU(+lr: Nat, +LR: Nat, +p: Nat, +h1: {Nat.is_lt(Nat.add(512n, lr), 1n+LR) == True{} : Bool}, +h2: {Nat.is_lt(LR, Nat.mul(1n+p, 512n)) == True{} : Bool}) -> {Nat.is_lt(lr, Nat.mul(p, 512n)) == True{} : Bool}:
  Nt.lt.addl.inv(512n, lr, Nat.mul(p, 512n), Nt.ltB(Nat.add(512n, lr), LR, Nat.add(512n, Nat.mul(p, 512n)), h1, h2))

def FL(+lr: Nat, +LR: Nat, +M: Nat, +h1: {Nat.is_lt(Nat.add(512n, lr), 1n+LR) == True{} : Bool}, +h2: {Nat.is_lt(LR, M) == True{} : Bool}) -> {Nat.is_lt(lr, M) == True{} : Bool}:
  Nt.ltB(lr, LR, M, Nt.le.trans(lr, Nat.add(512n, lr), LR, Nt.le.addl(512n, lr), h1), h2)

def LRC(+R: List<&2, U32>, +R2: List<&2, U32>, +e: {R == R2 : List<&2, U32>}, +M: Nat, +h: {Nat.is_lt(Pk.lenn(R), M) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(R2), M) == True{} : Bool}:
  Nt.lt.sub(Pk.lenn(R2), Pk.lenn(R), M, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), R2, R, Equal.sym(List<&2, U32>, R, R2, e)), h)

def IBC(+R: List<&2, U32>, +R2: List<&2, U32>, +e: {R == R2 : List<&2, U32>}, +h: {U.is_bytes(R) == True{} : Bool}) -> {U.is_bytes(R2) == True{} : Bool}:
  Equal.trans(Bool, U.is_bytes(R2), U.is_bytes(R), True{}, Equal.cong(List<&2, U32>, Bool, l => U.is_bytes(l), R2, R, Equal.sym(List<&2, U32>, R, R2, e)), h)

def SH(+xs: List<&2, U32>, +P: List<&2, U32>, +a: List<&2, U32>, +Y: List<&2, U32>, +h: {xs == BL.app(P, BL.app(a, Y)) : List<&2, U32>}) -> {xs == BL.app(BL.app(P, a), Y) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, xs, BL.app(P, BL.app(a, Y)), BL.app(BL.app(P, a), Y), h, Equal.sym(List<&2, U32>, BL.app(BL.app(P, a), Y), BL.app(P, BL.app(a, Y)), Lk.app.assoc(P, a, Y)))

def AS4(+P: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +q: List<&2, U32>, +r: List<&2, U32>) -> {BL.app(P, BL.app(b, BL.app(c, BL.app(q, r)))) == BL.app(BL.app(P, BL.app(b, BL.app(c, q))), r) : List<&2, U32>}:
  +M = BL.app(b, BL.app(c, q))
  +e2 = Equal.trans(List<&2, U32>, BL.app(M, r), BL.app(b, BL.app(BL.app(c, q), r)), BL.app(b, BL.app(c, BL.app(q, r))), Lk.app.assoc(b, BL.app(c, q), r), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(b, l), BL.app(BL.app(c, q), r), BL.app(c, BL.app(q, r)), Lk.app.assoc(c, q, r)))
  +e3 = Equal.trans(List<&2, U32>, BL.app(BL.app(P, M), r), BL.app(P, BL.app(M, r)), BL.app(P, BL.app(b, BL.app(c, BL.app(q, r)))), Lk.app.assoc(P, M, r), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(P, l), BL.app(M, r), BL.app(b, BL.app(c, BL.app(q, r))), e2))
  Equal.sym(List<&2, U32>, BL.app(BL.app(P, M), r), BL.app(P, BL.app(b, BL.app(c, BL.app(q, r)))), e3)

def LEN4(+P: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +q: List<&2, U32>) -> {Pk.lenn(BL.app(P, BL.app(b, BL.app(c, q)))) == Nat.add(Pk.lenn(P), Nat.add(Pk.lenn(b), Nat.add(Pk.lenn(c), Pk.lenn(q)))) : Nat}:
  +e2 = Equal.trans(Nat, Pk.lenn(BL.app(b, BL.app(c, q))), Nat.add(Pk.lenn(b), Pk.lenn(BL.app(c, q))), Nat.add(Pk.lenn(b), Nat.add(Pk.lenn(c), Pk.lenn(q))), Lk.lenn.app(b, BL.app(c, q)), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(b), z), Pk.lenn(BL.app(c, q)), Nat.add(Pk.lenn(c), Pk.lenn(q)), Lk.lenn.app(c, q)))
  Equal.trans(Nat, Pk.lenn(BL.app(P, BL.app(b, BL.app(c, q)))), Nat.add(Pk.lenn(P), Pk.lenn(BL.app(b, BL.app(c, q)))), Nat.add(Pk.lenn(P), Nat.add(Pk.lenn(b), Nat.add(Pk.lenn(c), Pk.lenn(q)))), Lk.lenn.app(P, BL.app(b, BL.app(c, q))), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(P), z), Pk.lenn(BL.app(b, BL.app(c, q))), Nat.add(Pk.lenn(b), Nat.add(Pk.lenn(c), Pk.lenn(q))), e2))

def PLE(+xs: List<&2, U32>, +P: List<&2, U32>, +Z: List<&2, U32>, +h: {xs == BL.app(P, Z) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(P), 1n+Pk.lenn(xs)) == True{} : Bool}:
  Nt.lt.sub2(Pk.lenn(P), 1n+Pk.lenn(xs), 1n+Nat.add(Pk.lenn(P), Pk.lenn(Z)), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(Pk.lenn(P), Pk.lenn(Z)), Lk.lenx(xs, P, Z, h)), Nt.le.addr(Pk.lenn(P), Pk.lenn(Z)))

def SLE(+xs: List<&2, U32>, +P: List<&2, U32>, +Z: List<&2, U32>, +h: {xs == BL.app(P, Z) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(Z), 1n+Pk.lenn(xs)) == True{} : Bool}:
  Nt.lt.sub2(Pk.lenn(Z), 1n+Pk.lenn(xs), 1n+Nat.add(Pk.lenn(P), Pk.lenn(Z)), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(Pk.lenn(P), Pk.lenn(Z)), Lk.lenx(xs, P, Z, h)), Nt.le.addl(Pk.lenn(P), Pk.lenn(Z)))

def PBD(+d: Nat, +xs: List<&2, U32>, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +P: List<&2, U32>, +Z: List<&2, U32>, +h: {xs == BL.app(P, Z) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(P), Lk.Bd(d)) == True{} : Bool}:
  Nt.pref.lt(Pk.lenn(xs), Pk.lenn(P), Pk.lenn(Z), Lk.Bd(d), Lk.lenx(xs, P, Z, h), hN)

# A member's layout
# -----------------
# xs is pre, then a header block blk, its data, its padding pad, then rest

def L.l2(+pre: List<&2, U32>, +blk: List<&2, U32>, +lb: {Pk.lenn(blk) == 512n : Nat}) -> {Pk.lenn(BL.app(pre, blk)) == Nat.add(Pk.lenn(pre), 512n) : Nat}:
  Equal.trans(Nat, Pk.lenn(BL.app(pre, blk)), Nat.add(Pk.lenn(pre), Pk.lenn(blk)), Nat.add(Pk.lenn(pre), 512n), Lk.lenn.app(pre, blk), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(blk), 512n, lb))

def L.b3(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, blk)), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}:
  +P2 = BL.app(pre, blk)
  +x3 = SH(xs, P2, data, BL.app(pad, rest), SH(xs, pre, blk, BL.app(data, BL.app(pad, rest)), eX))
  Nt.lt.sub(Nat.add(Pk.lenn(P2), Pk.lenn(data)), Pk.lenn(BL.app(P2, data)), Lk.Bd(d), Equal.sym(Nat, Pk.lenn(BL.app(P2, data)), Nat.add(Pk.lenn(P2), Pk.lenn(data)), Lk.lenn.app(P2, data)), PBD(d, xs, hN, BL.app(P2, data), BL.app(pad, rest), x3))

def L.sb(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {Nat.is_lt(Pk.lenn(data), Lk.Bd(d)) == True{} : Bool}:
  SL.LTR(Pk.lenn(BL.app(pre, blk)), Pk.lenn(data), Lk.Bd(d), L.b3(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))

def L.vd(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {U32.to_nat(BL.len(data)) == Pk.lenn(data) : Nat}:
  Lk.len.vd(data, d, h2, L.sb(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))

def L.ld(+data: List<&2, U32>, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}) -> {Pk.lenn(data) == size : Nat}:
  Equal.trans(Nat, Pk.lenn(data), List.length(&2, U32, data), size, Equal.sym(Nat, List.length(&2, U32, data), Pk.lenn(data), SL.LEN(data)), eD)

def L.sz(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {U32.to_nat(BL.len(data)) == size : Nat}:
  Equal.trans(Nat, U32.to_nat(BL.len(data)), Pk.lenn(data), size, L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), L.ld(data, size, eD))

def L.hsb(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {Nat.is_lt(size, Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.sub(size, Pk.lenn(data), Lk.Bd(d), Equal.sym(Nat, Pk.lenn(data), size, L.ld(data, size, eD)), L.sb(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))

def L.M(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}:
  Nt.lt.sub(Nat.add(Pk.lenn(pre), 512n), Pk.lenn(BL.app(pre, blk)), 1n+Pk.lenn(xs), Equal.sym(Nat, Pk.lenn(BL.app(pre, blk)), Nat.add(Pk.lenn(pre), 512n), L.l2(pre, blk, lb)), PLE(xs, BL.app(pre, blk), BL.app(data, BL.app(pad, rest)), SH(xs, pre, blk, BL.app(data, BL.app(pad, rest)), eX)))

def L.st(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {U32.to_nat((off + 512 : U32)) == Pk.lenn(BL.app(pre, blk)) : Nat}:
  +L = Pk.lenn(pre)
  +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), L.M(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
  Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(L, 512n), Pk.lenn(BL.app(pre, blk)), Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB), Equal.sym(Nat, Pk.lenn(BL.app(pre, blk)), Nat.add(L, 512n), L.l2(pre, blk, lb)))

def L.bd(+blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hR: {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}) -> {U.is_bytes(data) == True{} : Bool}:
  X1.IB.l(data, BL.app(pad, rest), X1.IB.r(blk, BL.app(data, BL.app(pad, rest)), hR))

# the data range
def L.rng(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +hR: {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}) -> {T.range(AA(d, xs), (off + 512 : U32), BL.len(data)) == (AA(d, xs), data) : Array<U32> & List<&2, U32>}:
  T5.RNG(d, hd, h2, xs, hl, BL.app(pre, blk), data, BL.app(pad, rest), SH(xs, pre, blk, BL.app(data, BL.app(pad, rest)), eX), (off + 512 : U32), L.st(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), BL.len(data), L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), X1.IB.ok(data, L.bd(blk, data, pad, rest, hR)), L.b3(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))

# the data as a string (a pax header's records)
def L.rds(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +hR: {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}) -> {Ustar.bytes_str(AA(d, xs), (off + 512 : U32), BL.len(data)) == (AA(d, xs), X1.bs(data)) : Array<U32> & String}:
  +P2 = BL.app(pre, blk)
  +W = BL.app(pad, rest)
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(P2, BL.app(data, W)), BL.app(P2, BL.app(BL.str_bytes(X1.bs(data)), W)), SH(xs, pre, blk, BL.app(data, W), eX), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(P2, BL.app(l, W)), data, BL.str_bytes(X1.bs(data)), Equal.sym(List<&2, U32>, BL.str_bytes(X1.bs(data)), data, X1.SBB(data))))
  +hk = Equal.trans(Nat, U32.to_nat(BL.len(data)), Pk.lenn(data), String.length(X1.bs(data)), L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), Equal.sym(Nat, String.length(X1.bs(data)), Pk.lenn(data), X1.BSL(data)))
  +hb = Nt.lt.sub(Nat.add(Pk.lenn(P2), String.length(X1.bs(data))), Nat.add(Pk.lenn(P2), Pk.lenn(data)), Lk.Bd(d), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(P2), z), String.length(X1.bs(data)), Pk.lenn(data), X1.BSL(data)), L.b3(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))
  HX.RDS(d, hd, h2, xs, hl, P2, X1.bs(data), W, hx2, (off + 512 : U32), L.st(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), BL.len(data), hk, X1.BSC(data, L.bd(blk, data, pad, rest, hR)), hb)

# the data is within the n bytes read
def L.le(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {U32.is_le(BL.len(data), n) == True{} : Bool}:
  +P2 = BL.app(pre, blk)
  +P3 = BL.app(P2, data)
  +x3 = SH(xs, P2, data, BL.app(pad, rest), SH(xs, pre, blk, BL.app(data, BL.app(pad, rest)), eX))
  +h3 = Nt.lt.sub(Nat.add(Pk.lenn(P2), Pk.lenn(data)), Pk.lenn(P3), 1n+Pk.lenn(xs), Equal.sym(Nat, Pk.lenn(P3), Nat.add(Pk.lenn(P2), Pk.lenn(data)), Lk.lenn.app(P2, data)), PLE(xs, P3, BL.app(pad, rest), x3))
  HX.ULE(BL.len(data), n, Pk.lenn(data), Pk.lenn(xs), L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), hn, Nt.le.trans(Pk.lenn(data), Nat.add(Pk.lenn(P2), Pk.lenn(data)), Pk.lenn(xs), Nt.le.addl(Pk.lenn(P2), Pk.lenn(data)), h3))

# a <= b from their values
def NLE(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(A, 1n+B) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)), Nat.is_lt(A, 1n+B), True{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)), Nat.is_lt(A, 1n+U32.to_nat(b)), Nat.is_lt(A, 1n+B), Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat(b)), U32.to_nat(a), A, ha), Equal.cong(Nat, Bool, z => Nat.is_lt(A, 1n+z), U32.to_nat(b), B, hb)), h)

def L.leN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {Nat.is_lt(U32.to_nat(BL.len(data)), 1n+U32.to_nat(n)) == True{} : Bool}:
  +P2 = BL.app(pre, blk)
  +P3 = BL.app(P2, data)
  +x3 = SH(xs, P2, data, BL.app(pad, rest), SH(xs, pre, blk, BL.app(data, BL.app(pad, rest)), eX))
  +h3 = Nt.lt.sub(Nat.add(Pk.lenn(P2), Pk.lenn(data)), Pk.lenn(P3), 1n+Pk.lenn(xs), Equal.sym(Nat, Pk.lenn(P3), Nat.add(Pk.lenn(P2), Pk.lenn(data)), Lk.lenn.app(P2, data)), PLE(xs, P3, BL.app(pad, rest), x3))
  NLE(BL.len(data), n, Pk.lenn(data), Pk.lenn(xs), L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), hn, Nt.le.trans(Pk.lenn(data), Nat.add(Pk.lenn(P2), Pk.lenn(data)), Pk.lenn(xs), Nt.le.addl(Pk.lenn(P2), Pk.lenn(data)), h3))

# The next header
# ---------------
# after the member: xs is pre1 (pre, blk, data, pad), then rest

def N.x(+xs: List<&2, U32>, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}) -> {xs == BL.app(BL.app(pre, BL.app(blk, BL.app(data, pad))), rest) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))), BL.app(BL.app(pre, BL.app(blk, BL.app(data, pad))), rest), eX, AS4(pre, blk, data, pad, rest))

def N.len(+pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +lb: {Pk.lenn(blk) == 512n : Nat}) -> {Pk.lenn(BL.app(pre, BL.app(blk, BL.app(data, pad)))) == Nat.add(Pk.lenn(pre), Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(pad)))) : Nat}:
  Equal.trans(Nat, Pk.lenn(BL.app(pre, BL.app(blk, BL.app(data, pad)))), Nat.add(Pk.lenn(pre), Nat.add(Pk.lenn(blk), Nat.add(Pk.lenn(data), Pk.lenn(pad)))), Nat.add(Pk.lenn(pre), Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(pad)))), LEN4(pre, blk, data, pad), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), Nat.add(z, Nat.add(Pk.lenn(data), Pk.lenn(pad)))), Pk.lenn(blk), 512n, lb))

def N.pd(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {U32.to_nat(Ustar.pad32(BL.len(data))) == Pk.lenn(pad) : Nat}:
  Equal.trans(Nat, U32.to_nat(Ustar.pad32(BL.len(data))), U.pad512(U32.to_nat(BL.len(data))), Pk.lenn(pad), CF2.PADN(BL.len(data)),
    Equal.trans(Nat, U.pad512(U32.to_nat(BL.len(data))), U.pad512(size), Pk.lenn(pad), Equal.cong(Nat, Nat, z => U.pad512(z), U32.to_nat(BL.len(data)), size, L.sz(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP)),
      Equal.trans(Nat, U.pad512(size), List.length(&2, U32, pad), Pk.lenn(pad), Equal.sym(Nat, List.length(&2, U32, pad), U.pad512(size), eP), SL.LEN(pad))))

def N.off(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}) -> {U32.to_nat((off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32)) == Pk.lenn(BL.app(pre, BL.app(blk, BL.app(data, pad)))) : Nat}:
  +L = Pk.lenn(pre)
  +ld = Pk.lenn(data)
  +lp = Pk.lenn(pad)
  +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
  +S1 = Nat.add(L, 512n)
  +S2 = Nat.add(S1, ld)
  +S3 = Nat.add(S2, lp)
  +e3 = Equal.trans(Nat, S3, Nat.add(S1, Nat.add(ld, lp)), Nat.add(L, Nat.add(512n, Nat.add(ld, lp))), Arr.C4.Nat.add_assoc(S1, ld, lp), Arr.C4.Nat.add_assoc(L, 512n, Nat.add(ld, lp)))
  +e3p = Equal.trans(Nat, S3, Nat.add(L, Nat.add(512n, Nat.add(ld, lp))), Pk.lenn(P1), e3, Equal.sym(Nat, Pk.lenn(P1), Nat.add(L, Nat.add(512n, Nat.add(ld, lp))), N.len(pre, blk, data, pad, lb)))
  +hS3 = Nt.lt.sub(S3, Pk.lenn(P1), Lk.Bd(d), e3p, PBD(d, xs, hN, P1, rest, N.x(xs, pre, blk, data, pad, rest, eX)))
  +hS2 = Nt.ltB(S2, S3, Lk.Bd(d), Nt.le.addr(S2, lp), hS3)
  +hS1 = Nt.ltB(S1, S2, Lk.Bd(d), Nt.le.addr(S1, ld), hS2)
  +u1 = Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hS1)
  +u2 = Lk.uadd(d, h2, (off + 512 : U32), BL.len(data), S1, ld, u1, L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), hS2)
  +u3 = Lk.uadd(d, h2, (off + 512 + BL.len(data) : U32), Ustar.pad32(BL.len(data)), S2, lp, u2, N.pd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), hS3)
  Equal.trans(Nat, U32.to_nat((off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32)), S3, Pk.lenn(P1), u3, e3p)

def N.q(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}) -> {Nat.double(Nat.double(Nat.add(Q, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data)), U32.to_nat(Ustar.pad32(BL.len(data))))))))) == Pk.lenn(BL.app(pre, BL.app(blk, BL.app(data, pad)))) : Nat}:
  +sz = BL.len(data)
  +L = Pk.lenn(pre)
  +Y = Nat.add(Pk.lenn(data), Pk.lenn(pad))
  +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.pad32(sz)))
  +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
  +eXp = Nt.uaeq(sz, Ustar.pad32(sz), Pk.lenn(data), Pk.lenn(pad), L.vd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), N.pd(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))
  +K4 = Nat.add(128n, Pk.q4(Xp))
  Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, K4))), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(K4))), Pk.lenn(P1), Nt.DDA(Q, K4),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(K4))), Nat.add(L, Nat.double(Nat.double(K4))), Pk.lenn(P1), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(K4))), Nat.double(Nat.double(Q)), L, hQ),
      Equal.trans(Nat, Nat.add(L, Nat.double(Nat.double(K4))), Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Pk.lenn(P1), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(K4)), Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp)))), Nt.DDA(128n, Pk.q4(Xp))),
        Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Y)), Pk.lenn(P1), Equal.cong(Nat, Nat, z => Nat.add(L, Nat.add(512n, z)), Nat.double(Nat.double(Pk.q4(Xp))), Y, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Y, T5.PADq(sz), eXp)),
          Equal.sym(Nat, Pk.lenn(P1), Nat.add(L, Nat.add(512n, Y)), N.len(pre, blk, data, pad, lb))))))

def N.ib(+blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hR: {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}) -> {U.is_bytes(rest) == True{} : Bool}:
  X1.IB.r(pad, rest, X1.IB.r(data, BL.app(pad, rest), X1.IB.r(blk, BL.app(data, BL.app(pad, rest)), hR)))

# the rest is at least a block shorter
def N.lt(+blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +lb: {Pk.lenn(blk) == 512n : Nat}) -> {Nat.is_lt(Nat.add(512n, Pk.lenn(rest)), 1n+Pk.lenn(BL.app(blk, BL.app(data, BL.app(pad, rest))))) == True{} : Bool}:
  +lr = Pk.lenn(rest)
  +X = Nat.add(Pk.lenn(data), Nat.add(Pk.lenn(pad), lr))
  +R2 = BL.app(blk, BL.app(data, BL.app(pad, rest)))
  +eR = Equal.trans(Nat, Pk.lenn(R2), Nat.add(Pk.lenn(blk), X), Nat.add(512n, X), LEN4(blk, data, pad, rest), Equal.cong(Nat, Nat, z => Nat.add(z, X), Pk.lenn(blk), 512n, lb))
  +h0 = Nt.le.trans(lr, Nat.add(Pk.lenn(pad), lr), X, Nt.le.addl(Pk.lenn(pad), lr), Nt.le.addl(Pk.lenn(data), Nat.add(Pk.lenn(pad), lr)))
  +h1 = Nt.lt.addl(512n, lr, 1n+X, h0)
  +h3 = Nt.lt.sub2(Nat.add(512n, lr), 1n+Nat.add(512n, X), Nat.add(512n, 1n+X), Equal.sym(Nat, Nat.add(512n, 1n+X), 1n+Nat.add(512n, X), Arr.C4.Nat.add_succ(512n, X)), h1)
  Nt.lt.sub2(Nat.add(512n, lr), 1n+Pk.lenn(R2), 1n+Nat.add(512n, X), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(R2), Nat.add(512n, X), eR), h3)

# Headers
# -------

def HL(+blk: List<&2, U32>, +kind: U32, +path: List<&2, U32>, +size: Nat, h: U.Header<blk, kind, path, size>) -> {Pk.lenn(blk) == 512n : Nat}:
  match h:
    case U.Header{+hl0, +hm, +hv, +sd, +szo, +hs, +cd, +cko, +hc, +hk, +hp}:
      Equal.trans(Nat, Pk.lenn(blk), List.length(&2, U32, blk), 512n, Equal.sym(Nat, List.length(&2, U32, blk), Pk.lenn(blk), SL.LEN(blk)), hl0)

def HLP(+blk: List<&2, U32>, +kind: U32, +path: List<&2, U32>, h: U.HeaderP<blk, kind, path>) -> {Pk.lenn(blk) == 512n : Nat}:
  match h:
    case U.HeaderP{+hl0, +hm, +hv, +cd, +cko, +hc, +hk, +hp}:
      Equal.trans(Nat, Pk.lenn(blk), List.length(&2, U32, blk), 512n, Equal.sym(Nat, List.length(&2, U32, blk), Pk.lenn(blk), SL.LEN(blk)), hl0)

# header_at on the member's header
def HDRL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hG: {Nat.is_lt(Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +hR: {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +kind: U32, +path: List<&2, U32>, +h: U.Header<blk, kind, path, size>) -> {Ustar.header_at(AA(d, xs), off, n) == Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), kind, off, False{}} : Ustar.Hdr}:
  X3.HDR(d, hd, h2, xs, hl, pre, blk, BL.app(data, BL.app(pad, rest)), eX, off, hoff, Q, hQ, n, hn, hN, L.M(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), X1.IB.l(blk, BL.app(data, BL.app(pad, rest)), hR), kind, path, size, h, BL.len(data), L.sz(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), d, h2, L.hsb(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), Lb, hLb, Dc, h2c, hQc)

# ... on a HeaderP's: the size its field reads as (a pax size record
# overrides it)
def HDRLP(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hG: {Nat.is_lt(Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +eX: {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +size: Nat, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +hR: {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +kind: U32, +path: List<&2, U32>, +h: U.HeaderP<blk, kind, path>) -> {Ustar.header_at(AA(d, xs), off, n) == Ustar.Hdr{AA(d, xs), X1.bs(path), X3.zs(blk), kind, off, False{}} : Ustar.Hdr}:
  X3.HDRP(d, hd, h2, xs, hl, pre, blk, BL.app(data, BL.app(pad, rest)), eX, off, hoff, Q, hQ, n, hn, hN, L.M(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), X1.IB.l(blk, BL.app(data, BL.app(pad, rest)), hR), kind, path, h, Lb, hLb, Dc, h2c, hQc)

# a pax x header before anything but an entry: its Ov clashes
def isP(o: U.Ov) -> Bool:
  match o:
    case U.NoPax{}:
      False{}
    case U.Pax{m, z}:
      True{}

def OVC(-A: Type, +m: Maybe<&2, List<&2, U32>>, +z: Maybe<&2, Nat>, e: {U.Pax{m, z} == U.NoPax{} : U.Ov}) -> A:
  Arr.C1.Bool.clash.tf(A, Equal.cong(U.Ov, Bool, o => isP(o), U.Pax{m, z}, U.NoPax{}, e))

# None is not Some
def isS(o: Maybe<&2, Nat>) -> Bool:
  match o:
    case None{}:
      False{}
    case Some{x}:
      True{}

def MAYC(-A: Type, +x: Nat, e: {None{} == Some{x} : Maybe<&2, Nat>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, Nat>, Bool, o => isS(o), None{}, Some{x}, e))

def mget(o: Maybe<&2, Nat>) -> Nat:
  match o:
    case None{}:
      0n
    case Some{x}:
      x

# no size record (or an empty one): the reader's size string is ""
def MDN(m: Maybe<&2, List<&2, U32>>, +e: {U.size_val(U.nonempty(m)) == None{} : Maybe<&2, Nat>}) -> {X2.mdef(m, "") == "" : String}:
  match m:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case Nil{}:
          {==}
        case Con{+c, +t}:
          Arr.C1.Bool.clash.tf({X2.mdef(Some{Con{c, t}}, "") == "" : String}, Equal.cong(Maybe<&2, Nat>, Bool, o => isS(o), Some{U.decn(Con{c, t})}, None{}, e))

# x below 2^32: below W (2^64, a variable)
# x below 2^k: below W = 2^(k + k) (k symbolic: no closed power is met)
def LTkW(+k: Nat, +x: Nat, +h: {Nat.is_lt(x, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, +W: Nat, +hW: {U64.up(k, U64.up(k, 1n)) == W : Nat}) -> {Nat.is_lt(x, W) == True{} : Bool}:
  DC.RWR(x, W, U64.up(k, U64.up(k, 1n)), True{}, Equal.sym(Nat, U64.up(k, U64.up(k, 1n)), W, hW), Nt.lt.sub(x, Nat.add(U64.up(k, 0n), x), U64.up(k, U64.up(k, 1n)), Equal.cong(Nat, Nat, z => Nat.add(z, x), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, Nx.up0(k))), Nx.LT2(k, 0n, x, U64.up(k, 1n), Equal.trans(Bool, Nat.is_lt(x, U64.up(k, 1n)), Nat.is_lt(x, Arr.C4.Nat.up(k, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), U64.up(k, 1n), Arr.C4.Nat.up(k, 1n), Nx.upE(k, 1n)), h), Nx.pos0(k))))

def LT32W(+x: Nat, +h: {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}) -> {Nat.is_lt(x, W) == True{} : Bool}:
  LTkW(32n, x, h, W, Equal.trans(Nat, U64.up(32n, U64.up(32n, 1n)), U64.up(64n, 1n), W, Nx.e64(1n), hW))

# a size record (decimal digits, the last one's value size2, below 2^32):
# the reader's size is size2
# the Con case, the digits' undec given (eU)
def OVSc(+c: U32, +t: List<&2, U32>, +size2: Nat, +ho: {U.size_val(U.nonempty(Some{Con{c, t}})) == Some{size2} : Maybe<&2, Nat>}, +L2: U32, +eL: {U32.to_nat(L2) == size2 : Nat}, -a: Array<U32>, +nm: String, +Z: U64.U64, +k: U32, +o: U32, +eU: {Ustar.undec(X1.bs(Con{c, t}), U64.zero(), False{}, Ustar.head_digit_dec(X1.bs(Con{c, t}))) == (U64.from_nat(U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n)), False{}) : U64.U64 & Bool}) -> {Ustar.hx_size(X2.mdef(Some{Con{c, t}}, ""), Ustar.Hdr{a, nm, Z, k, o, False{}}) == Ustar.Hdr{a, nm, U64.from_u32(L2), k, o, False{}} : Ustar.Hdr}:
  +ev = Equal.cong(Maybe<&2, Nat>, Nat, q => mget(q), Some{U.decn(Con{c, t})}, Some{size2}, ho)
  +eB = Equal.cong(List<&2, U32>, Nat, l => U.decn.go(l, 0n), BL.str_bytes(X1.bs(Con{c, t})), Con{c, t}, X1.SBB(Con{c, t}))
  +eN = Equal.trans(Nat, U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n), size2, U64.to_nat(U64.from_u32(L2)), Equal.trans(Nat, U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n), U.decn(Con{c, t}), size2, eB, ev), Equal.sym(Nat, U64.to_nat(U64.from_u32(L2)), size2, eL))
  +eF = Equal.trans(U64.U64, U64.from_nat(U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n)), U64.from_nat(U64.to_nat(U64.from_u32(L2))), U64.from_u32(L2), Equal.cong(Nat, U64.U64, z => U64.from_nat(z), U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n), U64.to_nat(U64.from_u32(L2)), eN), UP.FROMTO(U64.from_u32(L2)))
  %Equal.sym(U64.U64 & Bool, Ustar.undec(X1.bs(Con{c, t}), U64.zero(), False{}, Ustar.head_digit_dec(X1.bs(Con{c, t}))), (U64.from_nat(U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n)), False{}), eU) : {Ustar.hx_resize(_, Ustar.Hdr{a, nm, Z, k, o, False{}}) == Ustar.Hdr{a, nm, U64.from_u32(L2), k, o, False{}} : Ustar.Hdr}
  Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.Hdr{a, nm, z, k, o, False{}}, U64.from_nat(U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n)), U64.from_u32(L2), eF)

def OVS(m: Maybe<&2, List<&2, U32>>, +size2: Nat, +ho: {U.size_val(U.nonempty(m)) == Some{size2} : Maybe<&2, Nat>}, +hz: {U.size_ok.go(U.nonempty(m)) == True{} : Bool}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hsb: {Nat.is_lt(size2, Lk.Bd(D)) == True{} : Bool}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +L2: U32, +eL: {U32.to_nat(L2) == size2 : Nat}, -a: Array<U32>, +nm: String, +Z: U64.U64, +k: U32, +o: U32) -> {Ustar.hx_size(X2.mdef(m, ""), Ustar.Hdr{a, nm, Z, k, o, False{}}) == Ustar.Hdr{a, nm, U64.from_u32(L2), k, o, False{}} : Ustar.Hdr}:
  match m:
    case None{}:
      MAYC({Ustar.hx_size(X2.mdef(None{}, ""), Ustar.Hdr{a, nm, Z, k, o, False{}}) == Ustar.Hdr{a, nm, U64.from_u32(L2), k, o, False{}} : Ustar.Hdr}, size2, ho)
    case Some{v}:
      match v:
        case Nil{}:
          MAYC({Ustar.hx_size(X2.mdef(Some{[]}, ""), Ustar.Hdr{a, nm, Z, k, o, False{}}) == Ustar.Hdr{a, nm, U64.from_u32(L2), k, o, False{}} : Ustar.Hdr}, size2, ho)
        case Con{+c, +t}:
          OVSc(c, t, size2, ho, L2, eL, a, nm, Z, k, o, DC.UDS(X1.bs(Con{c, t}), U64.zero(), 0n, {==}, X2.ALD(Con{c, t}, hz), W, hW, Nt.lt.sub(U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n), size2, W, Equal.trans(Nat, U.decn.go(BL.str_bytes(X1.bs(Con{c, t})), 0n), U.decn(Con{c, t}), size2, Equal.cong(List<&2, U32>, Nat, l => U.decn.go(l, 0n), BL.str_bytes(X1.bs(Con{c, t})), Con{c, t}, X1.SBB(Con{c, t})), Equal.cong(Maybe<&2, Nat>, Nat, q => mget(q), Some{U.decn(Con{c, t})}, Some{size2}, ho)), LT32W(size2, Arr.BP.lt.trans(size2, Lk.Bd(D), Arr.C4.Nat.up(32n, 1n), hsb, Lk.Bd.lt(D, h2)), W, hW))))

# The end
# -------

def REP(K: Nat) -> {List.replicate(U32, K, 0) == BL.zeros(K) : List<&2, U32>}:
  match K:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, List.replicate(U32, p, 0), BL.zeros(p), REP(p))

def K512(k: Nat, +hk: {Nat.is_le(2n, k) == True{} : Bool}) -> {Nat.is_lt(512n, 1n+Nat.mul(512n, k)) == True{} : Bool}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(512n, 1n+Nat.mul(512n, 0n)) == True{} : Bool}, hk)
    case 1n+(+k1):
      Lk.le.mul(512n, k1)

def XW0(f: Nat, +n: U32) -> {Laws.ents(T.xwalk_go(f, T.WEnd{}, n)) == [] : List<&2, U.Ent>}:
  match f:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def WEND(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +es: List<&2, U.Ent>, +k: Nat, +hk: {Nat.is_le(2n, k) == True{} : Bool}, +hb: {R == List.replicate(U32, Nat.mul(512n, k), 0) : List<&2, U32>}, +he: {es == [] : List<&2, U.Ent>}, +hx: {xs == BL.app(pre, R) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +f: Nat, +g: Nat) -> {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}:
  +K = Nat.mul(512n, k)
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, R), BL.app(pre, BL.zeros(K)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), R, BL.zeros(K), Equal.trans(List<&2, U32>, R, List.replicate(U32, K, 0), BL.zeros(K), hb, REP(K))))
  +e1 = X4.HDR0g(d, hd, h2, xs, hl, pre, K, K512(k, hk), hx2, off, hoff, Q, hQ, n, hn, hN)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(AA(d, xs), off, n), Ustar.Hdr{AA(d, xs), SNil{}, U64.zero(), 0, off, True{}}, e1) : {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(_), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(T.Ws, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.Hdr{AA(d, xs), SNil{}, U64.zero(), 0, off, True{}}), n)), T.WEnd{}, X4.END(g, AA(d, xs), off, n)) : {Laws.ents(T.xwalk_go(f, _, n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(List<&2, U.Ent>, es, [], he) : {Laws.ents(T.xwalk_go(f, T.WEnd{}, n)) == Laws.files(_) : List<&2, U.Ent>}
  XW0(f, n)

# An entry
# --------

# the step at an entry's header (NM its name as read, P its path): its
# member unless a directory, then the walk on
def ESTEP.k(+p: Nat, -A: Array<U32>, +NM: String, +sz: U32, +off: U32, +n: U32, +P: List<&2, U32>, +eNM: {BL.str_bytes(NM) == P : List<&2, U32>}, +data: List<&2, U32>, +er: {T.range(A, (off + 512 : U32), sz) == (A, data) : Array<U32> & List<&2, U32>}, +es1: List<&2, U.Ent>, +IH: {Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.header_at_x(A, (off + 512 + sz + Ustar.pad32(sz) : U32), n)), n)) == Laws.files(es1) : List<&2, U.Ent>}, b: Bool) -> {Laws.ents(T.xwalk_go(1n+p, T.step(A, NM, off, sz, (off + 512 + sz + Ustar.pad32(sz) : U32), b), n)) == Laws.file_if(b, P, data, Laws.files(es1)) : List<&2, U.Ent>}:
  match b:
    case True{}:
      IH
    case False{}:
      %Equal.sym(Array<U32> & List<&2, U32>, T.range(A, (off + 512 : U32), sz), (A, data), er) : {Laws.ents(T.xwalk_go(1n+p, T.step_put(_, NM, (off + 512 + sz + Ustar.pad32(sz) : U32)), n)) == Laws.file_if(False{}, P, data, Laws.files(es1)) : List<&2, U.Ent>}
      %Equal.sym(List<&2, U32>, BL.str_bytes(NM), P, eNM) : {Con{U.Ent{48, _, data}, Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.header_at_x(A, (off + 512 + sz + Ustar.pad32(sz) : U32), n)), n))} == Con{U.Ent{48, P, data}, Laws.files(es1)} : List<&2, U.Ent>}
      Equal.cong(List<&2, U.Ent>, List<&2, U.Ent>, l => Con{U.Ent{48, P, data}, l}, Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.header_at_x(A, (off + 512 + sz + Ustar.pad32(sz) : U32), n)), n)), Laws.files(es1), IH)

# a member in SPEC's form (List.append) as BL.app
def C.eR(+R: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}) -> {R == BL.app(blk, BL.app(data, BL.app(pad, rest))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R, List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))), BL.app(blk, BL.app(data, BL.app(pad, rest))), hb, LA3(blk, data, pad, rest))

def C.eX(+xs: List<&2, U32>, +pre: List<&2, U32>, +R: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +hx: {xs == BL.app(pre, R) : List<&2, U32>}) -> {xs == BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, xs, BL.app(pre, R), BL.app(pre, BL.app(blk, BL.app(data, BL.app(pad, rest)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), R, BL.app(blk, BL.app(data, BL.app(pad, rest))), C.eR(R, blk, data, pad, rest, hb)))

def C.hR(+R: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +hR: {U.is_bytes(R) == True{} : Bool}) -> {U.is_bytes(BL.app(blk, BL.app(data, BL.app(pad, rest)))) == True{} : Bool}:
  IBC(R, BL.app(blk, BL.app(data, BL.app(pad, rest))), C.eR(R, blk, data, pad, rest, hb), hR)

# the rest after a member: a fuel step less
def C.f(+R: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +p: Nat, +hf: {Nat.is_lt(Pk.lenn(R), Nat.mul(1n+p, 512n)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rest), Nat.mul(p, 512n)) == True{} : Bool}:
  FU(Pk.lenn(rest), Pk.lenn(BL.app(blk, BL.app(data, BL.app(pad, rest)))), p, N.lt(blk, data, pad, rest, lb), LRC(R, BL.app(blk, BL.app(data, BL.app(pad, rest))), C.eR(R, blk, data, pad, rest, hb), Nat.mul(1n+p, 512n), hf))

# ... and below any bound on R
def C.l(+R: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +lb: {Pk.lenn(blk) == 512n : Nat}, +M: Nat, +hf: {Nat.is_lt(Pk.lenn(R), M) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rest), M) == True{} : Bool}:
  FL(Pk.lenn(rest), Pk.lenn(BL.app(blk, BL.app(data, BL.app(pad, rest)))), M, N.lt(blk, data, pad, rest, lb), LRC(R, BL.app(blk, BL.app(data, BL.app(pad, rest))), C.eR(R, blk, data, pad, rest, hb), M, hf))

# an Entry (no pax header before it): its header read, hx_kind leaves it,
# then the step; IH is the walk after it
def WE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hG: {Nat.is_lt(Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +es: List<&2, U.Ent>, +blk: List<&2, U32>, +kind: U32, +path: List<&2, U32>, +size: Nat, +h: U.Header<blk, kind, path, size>, +hk: {Bool.or(U32.is_eq(kind, 120), U32.is_eq(kind, 103)) == False{} : Bool}, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +es1: List<&2, U.Ent>, +he: {es == U.Ent{kind, U.pick_path(U.NoPax{}, path), data} <> es1 : List<&2, U.Ent>}, +hx: {xs == BL.app(pre, R) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hR: {U.is_bytes(R) == True{} : Bool}, +p: Nat, +g: Nat, +IH: {Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.hx_kind(1n+U32.to_nat((n / 512 : U32)), Ustar.hx_class(Ustar.header_at(AA(d, xs), (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), n)), n)), n)) == Laws.files(es1) : List<&2, U.Ent>}) -> {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}:
  +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
  +hR2 = C.hR(R, blk, data, pad, rest, hb, hR)
  +lb = HL(blk, kind, path, size, h)
  +eH = HDRL(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, hR2, Q, hQ, kind, path, h)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(AA(d, xs), off, n), Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), kind, off, False{}}, eH) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(_), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(Ustar.Hdr, Ustar.hx_kind(g, Ustar.hx_class(Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), kind, off, False{}}), n), Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), kind, off, False{}}, X4.HXE(g, AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), kind, off, n, hk)) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(_), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(List<&2, U.Ent>, es, U.Ent{kind, U.pick_path(U.NoPax{}, path), data} <> es1, he) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), kind, off, False{}}), n)) == Laws.files(_) : List<&2, U.Ent>}
  ESTEP.k(p, AA(d, xs), X1.bs(path), BL.len(data), off, n, path, X1.SBB(path), data, L.rng(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, hR2), es1, IH, U32.is_eq(kind, 53))

# A pax g header: skipped (hx_kind's fuel step); IH is the walk from the
# header after it
# A Tar's bytes hold at least a block (so a g header's next header is in
# the array: hx_gnext reads it)
def NLS(y: Nat, x: Nat, h: {Nat.is_lt(y, x) == False{} : Bool}) -> {Nat.is_lt(1n+y, x) == False{} : Bool}:
  match y x:
    case y 0n:
      Arr.V.Lt.no0(1n+y)
    case 0n 1n+x2:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+x2) == False{} : Bool}, h)
    case 1n+y2 1n+x2:
      NLS(y2, x2, h)

def NLA(k: Nat, +a: Nat, +x: Nat, +h: {Nat.is_lt(a, x) == False{} : Bool}) -> {Nat.is_lt(Nat.add(k, a), x) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+k2):
      NLS(Nat.add(k2, a), x, NLA(k2, a, x, h))

def MULGE(m: Nat, +k1: Nat) -> {Nat.is_lt(Nat.mul(m, 1n+k1), m) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      NLA(k1, Nat.mul(p, 1n+k1), p, MULGE(p, k1))

def MK(k: Nat, +hk: {Nat.is_le(2n, k) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(512n, k), 512n) == False{} : Bool}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.mul(512n, 0n), 512n) == False{} : Bool}, hk)
    case 1n+k1:
      MULGE(512n, k1)

def TEND(+bytes: List<&2, U32>, +k: Nat, +hk: {Nat.is_le(2n, k) == True{} : Bool}, +hb: {bytes == List.replicate(U32, Nat.mul(512n, k), 0) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(bytes), 512n) == False{} : Bool}:
  +K = Nat.mul(512n, k)
  +EL = Equal.trans(Nat, Pk.lenn(bytes), Pk.lenn(BL.zeros(K)), K, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), bytes, BL.zeros(K), Equal.trans(List<&2, U32>, bytes, List.replicate(U32, K, 0), BL.zeros(K), hb, REP(K))), Lk.lenn.zeros(K))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(bytes), 512n), Nat.is_lt(K, 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), Pk.lenn(bytes), K, EL), MK(k, hk))

def ML(+blk: List<&2, U32>, +Y: List<&2, U32>, +h: {Pk.lenn(blk) == 512n : Nat}) -> {Nat.is_lt(Pk.lenn(BL.app(blk, Y)), 512n) == False{} : Bool}:
  +y = Pk.lenn(Y)
  +e = Equal.trans(Nat, Pk.lenn(BL.app(blk, Y)), Nat.add(Pk.lenn(blk), y), Nat.add(y, 512n), Lk.lenn.app(blk, Y), Equal.trans(Nat, Nat.add(Pk.lenn(blk), y), Nat.add(512n, y), Nat.add(y, 512n), Equal.cong(Nat, Nat, z => Nat.add(z, y), Pk.lenn(blk), 512n, h), Arr.C4.Nat.add_comm(512n, y)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(BL.app(blk, Y)), 512n), Nat.is_lt(Nat.add(y, 512n), 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), Pk.lenn(BL.app(blk, Y)), Nat.add(y, 512n), e), NLA(y, 512n, 512n, {==}))

def MB(+bytes: List<&2, U32>, +blk: List<&2, U32>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +h: {Pk.lenn(blk) == 512n : Nat}) -> {Nat.is_lt(Pk.lenn(bytes), 512n) == False{} : Bool}:
  +Y = BL.app(data, BL.app(pad, rest))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(bytes), 512n), Nat.is_lt(Pk.lenn(BL.app(blk, Y)), 512n), False{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), 512n), bytes, BL.app(blk, Y), C.eR(bytes, blk, data, pad, rest, hb)), ML(blk, Y, h))

def EHL(-ov: U.Ov, +blk: List<&2, U32>, +kind: U32, +path: List<&2, U32>, +size: Nat, h: U.EHdr<ov, blk, kind, path, size>) -> {Pk.lenn(blk) == 512n : Nat}:
  match h:
    case U.Own{+ho, +hh}:
      HL(blk, kind, path, size, hh)
    case U.Over{+ho, +hh}:
      match hh:
        case U.HeaderP{+hl0, +hm, +hv, +cd, +cko, +hc, +hk, +hp}:
          Equal.trans(Nat, Pk.lenn(blk), List.length(&2, U32, blk), 512n, Equal.sym(Nat, List.length(&2, U32, blk), Pk.lenn(blk), SL.LEN(blk)), hl0)

def TL(-ov: U.Ov, +bytes: List<&2, U32>, -es: List<&2, U.Ent>, t: U.Tar<ov, bytes, es>) -> {Nat.is_lt(Pk.lenn(bytes), 512n) == False{} : Bool}:
  match t:
    case U.End{+hv, +k, +hk, +hb, +he}:
      TEND(bytes, k, hk, hb)
    case U.Entry{+blk, +kind, +path, +size, +eh, +hk, +data, +pad, +rest, +hb, +eD, +eP, +es1, +r, +he}:
      MB(bytes, blk, data, pad, rest, hb, EHL(ov, blk, kind, path, size, eh))
    case U.PaxX{+hv, +blk, +path, +size, +h, +data, +pad, +rest, +hb, +eD, +eP, +kvs, +rs, +hz, +r}:
      MB(bytes, blk, data, pad, rest, hb, HL(blk, 120, path, size, h))
    case U.PaxG{+hv, +blk, +path, +size, +h, +data, +pad, +rest, +hb, +eD, +eP, +kvs, +rs, +r}:
      MB(bytes, blk, data, pad, rest, hb, HL(blk, 103, path, size, h))

# the next header's block is in xs: P1 then rest, rest at least a block
def HM(+xs: List<&2, U32>, +P1: List<&2, U32>, +rest: List<&2, U32>, +hx1: {xs == BL.app(P1, rest) : List<&2, U32>}, +ht: {Nat.is_lt(Pk.lenn(rest), 512n) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(P1), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}:
  +r = Pk.lenn(rest)
  +L = Pk.lenn(P1)
  +a = Nt.lt.addl(L, 512n, 1n+r, Nt.ge.lt(r, 512n, ht))
  +b = Nt.lt.sub2(Nat.add(L, 512n), 1n+Nat.add(L, r), Nat.add(L, 1n+r), Equal.sym(Nat, Nat.add(L, 1n+r), 1n+Nat.add(L, r), Arr.C4.Nat.add_succ(L, r)), a)
  Nt.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), 1n+Nat.add(L, r), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, r), Equal.trans(Nat, Pk.lenn(xs), Pk.lenn(BL.app(P1, rest)), Nat.add(L, r), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), xs, BL.app(P1, rest), hx1), Lk.lenn.app(P1, rest))), b)

def WPG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hG: {Nat.is_lt(Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +es: List<&2, U.Ent>, +blk: List<&2, U32>, +path: List<&2, U32>, +size: Nat, +h: U.Header<blk, 103, path, size>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +hx: {xs == BL.app(pre, R) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hR: {U.is_bytes(R) == True{} : Bool}, +hge: {U32.is_ge((Ustar.hx_next(off, BL.len(data)) + 512 : U32), (n + 1 : U32)) == False{} : Bool}, +f: Nat, +q: Nat, +IH: {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(q, Ustar.hx_class(Ustar.header_at(AA(d, xs), (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}) -> {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(1n+q, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}:
  +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
  +hR2 = C.hR(R, blk, data, pad, rest, hb, hR)
  +lb = HL(blk, 103, path, size, h)
  +eH = HDRL(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, hR2, Q, hQ, 103, path, h)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(AA(d, xs), off, n), Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), 103, off, False{}}, eH) : {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(1n+q, Ustar.hx_class(_), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
  +CL = U64.clamp(U64.from_u32(BL.len(data)), n)
  +eM = SZ.MINU(BL.len(data), n, L.leN(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))
  +hg2 = Equal.trans(Bool, U32.is_ge((Ustar.hx_next(off, CL) + 512 : U32), (n + 1 : U32)), U32.is_ge((Ustar.hx_next(off, BL.len(data)) + 512 : U32), (n + 1 : U32)), False{}, Equal.cong(U32, Bool, z => U32.is_ge((Ustar.hx_next(off, z) + 512 : U32), (n + 1 : U32)), CL, BL.len(data), eM), hge)
  %Equal.sym(Bool, U32.is_ge((Ustar.hx_next(off, CL) + 512 : U32), (n + 1 : U32)), False{}, hg2) : {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(q, Ustar.hx_gnext(_, AA(d, xs), Ustar.hx_next(off, CL), off, n), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(U32, U64.clamp(U64.from_u32(BL.len(data)), n), BL.len(data), eM) : {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(q, Ustar.hx_class(Ustar.header_at(AA(d, xs), Ustar.hx_next(off, _), n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
  IH

# A pax x header, then its entry: the records read as the entry's path;
# IH is the walk after the entry
def WPXE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hG: {Nat.is_lt(Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +es: List<&2, U.Ent>, +blk: List<&2, U32>, +path: List<&2, U32>, +size: Nat, +h: U.Header<blk, 120, path, size>, +data: List<&2, U32>, +pad: List<&2, U32>, +rest: List<&2, U32>, +hb: {R == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, +eD: {List.length(&2, U32, data) == size : Nat}, +eP: {List.length(&2, U32, pad) == U.pad512(size) : Nat}, +kvs: List<&2, U.Kv>, +rs: U.Recs<data, kvs>, +hx: {xs == BL.app(pre, R) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hR: {U.is_bytes(R) == True{} : Bool}, +p: Nat, +q: Nat, +blk2: List<&2, U32>, +kind2: U32, +hk2: {Bool.or(U32.is_eq(kind2, 120), U32.is_eq(kind2, 103)) == False{} : Bool}, +path2: List<&2, U32>, +size2: Nat, +lb2: {Pk.lenn(blk2) == 512n : Nat}, +Z2: U64.U64, +data2: List<&2, U32>, +pad2: List<&2, U32>, +rest2: List<&2, U32>, +hb2: {rest == List.append(&2, U32, blk2, List.append(&2, U32, data2, List.append(&2, U32, pad2, rest2))) : List<&2, U32>}, +eD2: {List.length(&2, U32, data2) == size2 : Nat}, +eP2: {List.length(&2, U32, pad2) == U.pad512(size2) : Nat}, +es1: List<&2, U.Ent>, +he2: {es == U.Ent{kind2, U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, path2), data2} <> es1 : List<&2, U.Ent>}, +eH2: {Ustar.header_at(AA(d, xs), (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), n) == Ustar.Hdr{AA(d, xs), X1.bs(path2), Z2, kind2, (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), False{}} : Ustar.Hdr}, +eZ: {Ustar.hx_size(Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), Z2, kind2, (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), False{}}) == Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), U64.from_u32(BL.len(data2)), kind2, (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), False{}} : Ustar.Hdr}, +IH: {Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.hx_kind(1n+U32.to_nat((n / 512 : U32)), Ustar.hx_class(Ustar.header_at(AA(d, xs), ((off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32) + 512 + BL.len(data2) + Ustar.pad32(BL.len(data2)) : U32), n)), n)), n)) == Laws.files(es1) : List<&2, U.Ent>}) -> {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_kind(1n+q, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}:
  +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
  +hR2 = C.hR(R, blk, data, pad, rest, hb, hR)
  +lb = HL(blk, 120, path, size, h)
  +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
  +hx1 = N.x(xs, pre, blk, data, pad, rest, eX)
  +eX3 = C.eX(xs, P1, rest, blk2, data2, pad2, rest2, hb2, hx1)
  +hR3 = C.hR(rest, blk2, data2, pad2, rest2, hb2, N.ib(blk, data, pad, rest, hR2))
  +nx = (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32)
  +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data)), U32.to_nat(Ustar.pad32(BL.len(data)))))))
  +hoff1 = N.off(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP)
  +hQ1 = N.q(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, Q, hQ)
  +eH = HDRL(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, hR2, Q, hQ, 120, path, h)
  +hbl = Nt.lt.sub(List.length(&2, U32, data), Pk.lenn(data), Lk.Bd(d), SL.LEN(data), L.sb(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))
  +eNM = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""))), U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, BL.str_bytes(X1.bs(path2))), U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, path2), X2.PXN(data, kvs, rs, X1.bs(path2), d, h2, hbl), Equal.cong(List<&2, U32>, List<&2, U32>, l => U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, l), BL.str_bytes(X1.bs(path2)), path2, X1.SBB(path2)))
  %Equal.sym(Ustar.Hdr, Ustar.header_at(AA(d, xs), off, n), Ustar.Hdr{AA(d, xs), X1.bs(path), U64.from_u32(BL.len(data)), 120, off, False{}}, eH) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_kind(1n+q, Ustar.hx_class(_), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(U32, U64.clamp(U64.from_u32(BL.len(data)), n), BL.len(data), SZ.MINU(BL.len(data), n, L.leN(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_post(off, Ustar.hx_name(Ustar.bytes_str(AA(d, xs), (off + 512 : U32), Ustar.pick(U64.le(U64.from_u32(BL.len(data)), U64.from_u32(n)), _, 0)), Ustar.hx_next(off, _), n))), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(Bool, U32.is_le(BL.len(data), n), True{}, L.le(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP)) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_post(off, Ustar.hx_name(Ustar.bytes_str(AA(d, xs), (off + 512 : U32), Ustar.pick(_, BL.len(data), 0)), nx, n))), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(AA(d, xs), (off + 512 : U32), BL.len(data)), (AA(d, xs), X1.bs(data)), L.rds(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, hR2)) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_post(off, Ustar.hx_name(_, nx, n))), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(Ustar.Hdr, Ustar.header_at(AA(d, xs), nx, n), Ustar.Hdr{AA(d, xs), X1.bs(path2), Z2, kind2, nx, False{}}, eH2) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), Ustar.hx_rename(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), _)))), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), Z2, kind2, nx, False{}}), Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), U64.from_u32(BL.len(data2)), kind2, nx, False{}}, eZ) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_post(off, _)), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(Bool, Bool.or(U32.is_eq(kind2, 120), U32.is_eq(kind2, 103)), False{}, hk2) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_cut(_, AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), U64.from_u32(BL.len(data2)), kind2, nx, False{}, off)), n)) == Laws.files(es) : List<&2, U.Ent>}
  %Equal.sym(List<&2, U.Ent>, es, U.Ent{kind2, U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, path2), data2} <> es1, he2) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), U64.from_u32(BL.len(data2)), kind2, nx, False{}}), n)) == Laws.files(_) : List<&2, U.Ent>}
  ESTEP.k(p, AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), BL.len(data2), nx, n, U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, path2), eNM, data2, L.rng(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2, hR3), es1, IH, U32.is_eq(kind2, 53))

# a fuel with a bound below it is a successor
def SUC(+f: Nat, +X: Nat, +h: {Nat.is_lt(X, Nat.mul(f, 512n)) == True{} : Bool}) -> {f == 1n+X2.pr(f) : Nat}:
  match f:
    case 0n:
      Nt.lt0.no({0n == 1n+X2.pr(0n) : Nat}, X, h)
    case 1n+(+p):
      {==}

# The walk
# --------
# WX: the walk from the header at off, with xs == pre ++ R and R an
# archive SPEC accepts (no pax header just before), is files(es); fuel fu
# goes down with t, f is the walk's fuel and g hx_kind's, each more than
# R's blocks. (Bend has no forward references: the cases' work is in the
# lemmas above, each given its recursive call as IH.)
def WX(fu: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hG: {Nat.is_lt(Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +es: List<&2, U.Ent>, t: U.Tar<U.NoPax{}, R, es>, +hx: {xs == BL.app(pre, R) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hR: {U.is_bytes(R) == True{} : Bool}, +hu: {Nat.is_lt(Pk.lenn(R), Nat.mul(fu, 512n)) == True{} : Bool}, +f: Nat, +hf: {Nat.is_lt(Pk.lenn(R), Nat.mul(f, 512n)) == True{} : Bool}, +g: Nat, +hg: {Nat.is_lt(Pk.lenn(R), Nat.mul(g, 512n)) == True{} : Bool}) -> {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}:
  match fu t:
    case 0n t:
      Nt.lt0.no({Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, Pk.lenn(R), hu)
    case 1n+(+u) U.End{+hv, +k, +hk, +hb, +he}:
      WEND(d, hd, h2, xs, hl, n, hn, hN, pre, R, es, k, hk, hb, he, hx, off, hoff, Q, hQ, f, g)
    case 1n+(+u) U.Entry{+blk, +kind, +path, +size, +eh, +hk, +data, +pad, +rest, +hb, +eD, +eP, +es1, +r, +he}:
      match eh:
        case U.Over{+ho, +h}:
          MAYC({Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, size, ho)
        case U.Own{+ho, +h}:
            match f:
              case 0n:
                Nt.lt0.no({Laws.ents(T.xwalk_go(0n, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, Pk.lenn(R), hf)
              case 1n+(+p):
                +lb = HL(blk, kind, path, size, h)
                +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
                +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
                +hx1 = N.x(xs, pre, blk, data, pad, rest, eX)
                +IH : {Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.hx_kind(1n+U32.to_nat((n / 512 : U32)), Ustar.hx_class(Ustar.header_at(AA(d, xs), (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), n)), n)), n)) == Laws.files(es1) : List<&2, U.Ent>} = WX(u, d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, P1, rest, es1, r, hx1, (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), N.off(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), Nat.add(Q, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data)), U32.to_nat(Ustar.pad32(BL.len(data))))))), N.q(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, Q, hQ), N.ib(blk, data, pad, rest, C.hR(R, blk, data, pad, rest, hb, hR)), C.f(R, blk, data, pad, rest, hb, lb, u, hu), p, C.f(R, blk, data, pad, rest, hb, lb, p, hf), 1n+U32.to_nat((n / 512 : U32)), Nt.ltB(Pk.lenn(rest), Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n), SLE(xs, P1, rest, hx1), hG))
                WE(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, R, es, blk, kind, path, size, h, hk, data, pad, rest, hb, eD, eP, es1, he, hx, off, hoff, Q, hQ, hR, p, g, IH)
    case 1n+(+u) U.PaxX{+hv, +blk, +path, +size, +h, +data, +pad, +rest, +hb, +eD, +eP, +kvs, +rs, +hz, +r}:
      match r:
        case U.End{+hv2, +k2, +hk2, +hb2, +he2}:
          OVC({Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, U.pax_path(kvs), U.pax_size(kvs), hv2)
        case U.Entry{+blk2, +kind2, +path2, +size2, +eh2, +hk2, +data2, +pad2, +rest2, +hb2, +eD2, +eP2, +es1, +r2, +he2}:
          match eh2:
            case U.Own{+ho, +hh}:
              +ef = SUC(f, Pk.lenn(R), hf)
              +eg = SUC(g, Pk.lenn(R), hg)
              +p = X2.pr(f)
              +q = X2.pr(g)
              +hf1 = Nt.lt.sub2(Pk.lenn(R), Nat.mul(1n+p, 512n), Nat.mul(f, 512n), Equal.cong(Nat, Nat, z => Nat.mul(z, 512n), 1n+p, f, Equal.sym(Nat, f, 1n+p, ef)), hf)
              +lb = HL(blk, 120, path, size, h)
              +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
              +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
              +hx1 = N.x(xs, pre, blk, data, pad, rest, eX)
              +eX3 = C.eX(xs, P1, rest, blk2, data2, pad2, rest2, hb2, hx1)
              +nx = (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32)
              +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data)), U32.to_nat(Ustar.pad32(BL.len(data)))))))
              +hoff1 = N.off(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP)
              +hQ1 = N.q(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, Q, hQ)
              +P2 = BL.app(P1, BL.app(blk2, BL.app(data2, pad2)))
              +hx2 = N.x(xs, P1, blk2, data2, pad2, rest2, eX3)
              +hR3 = C.hR(rest, blk2, data2, pad2, rest2, hb2, N.ib(blk, data, pad, rest, C.hR(R, blk, data, pad, rest, hb, hR)))
              +lb2 = HL(blk2, kind2, path2, size2, hh)
              +IH : {Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.hx_kind(1n+U32.to_nat((n / 512 : U32)), Ustar.hx_class(Ustar.header_at(AA(d, xs), ((off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32) + 512 + BL.len(data2) + Ustar.pad32(BL.len(data2)) : U32), n)), n)), n)) == Laws.files(es1) : List<&2, U.Ent>} = WX(u, d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, P2, rest2, es1, r2, hx2, (nx + 512 + BL.len(data2) + Ustar.pad32(BL.len(data2)) : U32), N.off(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2), Nat.add(Q1, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data2)), U32.to_nat(Ustar.pad32(BL.len(data2))))))), N.q(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2, Q1, hQ1), N.ib(blk2, data2, pad2, rest2, hR3), C.l(rest, blk2, data2, pad2, rest2, hb2, lb2, Nat.mul(u, 512n), C.f(R, blk, data, pad, rest, hb, lb, u, hu)), p, C.l(rest, blk2, data2, pad2, rest2, hb2, lb2, Nat.mul(p, 512n), C.f(R, blk, data, pad, rest, hb, lb, p, hf1)), 1n+U32.to_nat((n / 512 : U32)), Nt.ltB(Pk.lenn(rest2), Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n), SLE(xs, P2, rest2, hx2), hG))
              %Equal.sym(Nat, f, 1n+p, ef) : {Laws.ents(T.xwalk_go(_, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
              %Equal.sym(Nat, g, 1n+q, eg) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_kind(_, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
              +eH2 = HDRL(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2, hR3, Q1, hQ1, kind2, path2, hh)
              +hbl = Nt.lt.sub(List.length(&2, U32, data), Pk.lenn(data), Lk.Bd(d), SL.LEN(data), L.sb(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))
              +ePS = Equal.trans(String, Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), X2.mdef(U.last_size(kvs), ""), "", X2s.PXS(data, kvs, rs, d, h2, hbl), MDN(U.last_size(kvs), ho))
              +eZ = Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(z, Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), U64.from_u32(BL.len(data2)), kind2, nx, False{}}), Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), "", ePS)
              WPXE(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, R, es, blk, path, size, h, data, pad, rest, hb, eD, eP, kvs, rs, hx, off, hoff, Q, hQ, hR, p, q, blk2, kind2, hk2, path2, size2, lb2, U64.from_u32(BL.len(data2)), data2, pad2, rest2, hb2, eD2, eP2, es1, he2, eH2, eZ, IH)
            case U.Over{+ho, +hh}:
              +ef = SUC(f, Pk.lenn(R), hf)
              +eg = SUC(g, Pk.lenn(R), hg)
              +p = X2.pr(f)
              +q = X2.pr(g)
              +hf1 = Nt.lt.sub2(Pk.lenn(R), Nat.mul(1n+p, 512n), Nat.mul(f, 512n), Equal.cong(Nat, Nat, z => Nat.mul(z, 512n), 1n+p, f, Equal.sym(Nat, f, 1n+p, ef)), hf)
              +lb = HL(blk, 120, path, size, h)
              +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
              +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
              +hx1 = N.x(xs, pre, blk, data, pad, rest, eX)
              +eX3 = C.eX(xs, P1, rest, blk2, data2, pad2, rest2, hb2, hx1)
              +nx = (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32)
              +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data)), U32.to_nat(Ustar.pad32(BL.len(data)))))))
              +hoff1 = N.off(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP)
              +hQ1 = N.q(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, Q, hQ)
              +P2 = BL.app(P1, BL.app(blk2, BL.app(data2, pad2)))
              +hx2 = N.x(xs, P1, blk2, data2, pad2, rest2, eX3)
              +hR3 = C.hR(rest, blk2, data2, pad2, rest2, hb2, N.ib(blk, data, pad, rest, C.hR(R, blk, data, pad, rest, hb, hR)))
              +lb2 = HLP(blk2, kind2, path2, hh)
              +IH : {Laws.ents(T.xwalk_go(p, T.hdr_step(Ustar.hx_kind(1n+U32.to_nat((n / 512 : U32)), Ustar.hx_class(Ustar.header_at(AA(d, xs), ((off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32) + 512 + BL.len(data2) + Ustar.pad32(BL.len(data2)) : U32), n)), n)), n)) == Laws.files(es1) : List<&2, U.Ent>} = WX(u, d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, P2, rest2, es1, r2, hx2, (nx + 512 + BL.len(data2) + Ustar.pad32(BL.len(data2)) : U32), N.off(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2), Nat.add(Q1, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data2)), U32.to_nat(Ustar.pad32(BL.len(data2))))))), N.q(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2, Q1, hQ1), N.ib(blk2, data2, pad2, rest2, hR3), C.l(rest, blk2, data2, pad2, rest2, hb2, lb2, Nat.mul(u, 512n), C.f(R, blk, data, pad, rest, hb, lb, u, hu)), p, C.l(rest, blk2, data2, pad2, rest2, hb2, lb2, Nat.mul(p, 512n), C.f(R, blk, data, pad, rest, hb, lb, p, hf1)), 1n+U32.to_nat((n / 512 : U32)), Nt.ltB(Pk.lenn(rest2), Pk.lenn(xs), Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n), SLE(xs, P2, rest2, hx2), hG))
              %Equal.sym(Nat, f, 1n+p, ef) : {Laws.ents(T.xwalk_go(_, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
              %Equal.sym(Nat, g, 1n+q, eg) : {Laws.ents(T.xwalk_go(1n+p, T.hdr_step(Ustar.hx_kind(_, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}
              +eH2 = HDRLP(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2, hR3, Q1, hQ1, kind2, path2, hh)
              +hbl = Nt.lt.sub(List.length(&2, U32, data), Pk.lenn(data), Lk.Bd(d), SL.LEN(data), L.sb(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP))
              +eZ = Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), X3.zs(blk2), kind2, nx, False{}}), Ustar.hx_size(X2.mdef(U.last_size(kvs), ""), Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), X3.zs(blk2), kind2, nx, False{}}), Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), U64.from_u32(BL.len(data2)), kind2, nx, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(z, Ustar.Hdr{AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), X3.zs(blk2), kind2, nx, False{}}), Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), X2.mdef(U.last_size(kvs), ""), X2s.PXS(data, kvs, rs, d, h2, hbl)), OVS(U.last_size(kvs), size2, ho, hz, d, h2, Nt.lt.sub(size2, Pk.lenn(data2), Lk.Bd(d), Equal.trans(Nat, size2, List.length(&2, U32, data2), Pk.lenn(data2), Equal.sym(Nat, List.length(&2, U32, data2), size2, eD2), SL.LEN(data2)), L.sb(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2)), U64.up(64n, 1n), {==}, BL.len(data2), L.sz(d, hd, h2, xs, hl, n, hn, hN, P1, blk2, data2, pad2, rest2, eX3, lb2, nx, hoff1, size2, eD2, eP2), AA(d, xs), Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), X1.bs(path2), Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), "")), X3.zs(blk2), kind2, nx))
              WPXE(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, R, es, blk, path, size, h, data, pad, rest, hb, eD, eP, kvs, rs, hx, off, hoff, Q, hQ, hR, p, q, blk2, kind2, hk2, path2, size2, lb2, X3.zs(blk2), data2, pad2, rest2, hb2, eD2, eP2, es1, he2, eH2, eZ, IH)
        case U.PaxX{+hv2, +blk2, +path2, +size2, +h2e, +data2, +pad2, +rest2, +hb2, +eD2, +eP2, +kvs2, +rs2, +hz2, +r2}:
          OVC({Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, U.pax_path(kvs), U.pax_size(kvs), hv2)
        case U.PaxG{+hv2, +blk2, +path2, +size2, +h2e, +data2, +pad2, +rest2, +hb2, +eD2, +eP2, +kvs2, +rs2, +r2}:
          OVC({Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, U.pax_path(kvs), U.pax_size(kvs), hv2)
    case 1n+(+u) U.PaxG{+hv, +blk, +path, +size, +h, +data, +pad, +rest, +hb, +eD, +eP, +kvs, +rs, +r}:
      match g:
        case 0n:
          Nt.lt0.no({Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(0n, Ustar.hx_class(Ustar.header_at(AA(d, xs), off, n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>}, Pk.lenn(R), hg)
        case 1n+(+q):
          +lb = HL(blk, 103, path, size, h)
          +eX = C.eX(xs, pre, R, blk, data, pad, rest, hb, hx)
          +IH : {Laws.ents(T.xwalk_go(f, T.hdr_step(Ustar.hx_kind(q, Ustar.hx_class(Ustar.header_at(AA(d, xs), (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), n)), n)), n)) == Laws.files(es) : List<&2, U.Ent>} = WX(u, d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, BL.app(pre, BL.app(blk, BL.app(data, pad))), rest, es, r, N.x(xs, pre, blk, data, pad, rest, eX), (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), N.off(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), Nat.add(Q, Nat.add(128n, Pk.q4(Nat.add(U32.to_nat(BL.len(data)), U32.to_nat(Ustar.pad32(BL.len(data))))))), N.q(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP, Q, hQ), N.ib(blk, data, pad, rest, C.hR(R, blk, data, pad, rest, hb, hR)), C.f(R, blk, data, pad, rest, hb, lb, u, hu), f, C.l(R, blk, data, pad, rest, hb, lb, Nat.mul(f, 512n), hf), q, C.f(R, blk, data, pad, rest, hb, lb, q, hg))
          +P1 = BL.app(pre, BL.app(blk, BL.app(data, pad)))
          +hM1 = HM(xs, P1, rest, N.x(xs, pre, blk, data, pad, rest, eX), TL(U.NoPax{}, rest, es, r))
          +hge = T5.geb(d, h2, (off + 512 + BL.len(data) + Ustar.pad32(BL.len(data)) : U32), n, Pk.lenn(P1), Pk.lenn(xs), N.off(d, hd, h2, xs, hl, n, hn, hN, pre, blk, data, pad, rest, eX, lb, off, hoff, size, eD, eP), hn, hN, hM1)
          WPG(d, hd, h2, xs, hl, n, hn, hN, hG, Lb, hLb, Dc, h2c, hQc, pre, R, es, blk, path, size, h, data, pad, rest, hb, eD, eP, hx, off, hoff, Q, hQ, hR, hge, f, q, IH)

# The law
# -------

# hx_go's fuel: more than n's blocks
def FUELG(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}) -> {Nat.is_lt(N, Nat.mul(1n+U32.to_nat((n / 512 : U32)), 512n)) == True{} : Bool}:
  +Qd = U32.to_nat((n / 512 : U32))
  +Rm = U32.to_nat((n % 512 : U32))
  +M = Nat.mul(Qd, 512n)
  +eN = Equal.trans(Nat, Nat.add(M, Rm), U32.to_nat(n), N, Nt.d512.eq(n), hn)
  +h1 = Nt.lt.addl(M, Rm, 512n, Nt.d512.lt(n))
  +h2b = Nt.lt.sub2(Nat.add(M, Rm), Nat.add(512n, M), Nat.add(M, 512n), Nt.add.comm(512n, M), h1)
  Nt.lt.sub(N, Nat.add(M, Rm), Nat.add(512n, M), Equal.sym(Nat, Nat.add(M, Rm), N, eN), h2b)

# complete at the depth pack_sized picks, for a K with 2^(1 + K) the
# large bound; Lb, Dc: the header checksum's bound (closed, given by CMPu)
def CMPd(+K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +xs: List<&2, U32>, +es: List<&2, U.Ent>, v: U.Archive<xs, es>, +big: {BL.large(xs) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}) -> {Laws.ents(T.xunarchive(xs)) == Laws.files(es) : List<&2, U.Ent>}:
  match v:
    case U.Archive{+hb, +t}:
      +hM0 = Lk.M1024(K, Pk.lenn(xs), Lk.large.bd(K, hK1, hq, hK2, xs, big), h1023)
      +hB = Nt.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(K), {==}, hM0)
      +D = Lk.DZ(xs)
      +hd = Lk.DZ.e(xs, K, hK2, hB)
      +h2 = Lk.DZ.e2(xs, K, hK2, hB)
      +room = Lk.DZ.room(xs, K, hK2, hB)
      +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(xs, [])), 16n, Lk.Bd(D), room)
      +hN = Nt.lt.sub(1n+Pk.lenn(xs), 1n+Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(D), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Pk.lenn(Lk.rev_onto(xs, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.ro.len0(xs))), Nt.ab.s(Pk.lenn(Lk.rev_onto(xs, [])), 15n, Lk.Bd(D), room))
      +hn = Lk.len.vd(xs, D, h2, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(D), hN))
      +hG = FUELG(BL.len(xs), Pk.lenn(xs), hn)
      %Equal.sym(Words.Sink, BL.pack_sized(xs), Words.Sink{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), U32.shln(1, D), Lk.posn(xs, 0)}, Lk.PS.eq(xs, K, hK2, hB)) : {Laws.ents(T.xwalk_of(_, BL.len(xs))) == Laws.files(es) : List<&2, U.Ent>}
      WX(1n+U32.to_nat((BL.len(xs) / 512 : U32)), D, hd, h2, xs, hl, BL.len(xs), hn, hN, hG, Lb, hLb, Dc, h2c, hQc, [], xs, es, t, {==}, 0, {==}, 0n, {==}, hb, hG, U32.to_nat((BL.len(xs) / 512 + 1 : U32)), Lk.FUEL0(D, h2, BL.len(xs), Pk.lenn(xs), hn, hN), 1n+U32.to_nat((BL.len(xs) / 512 : U32)), hG)

def CMPu(+xs: List<&2, U32>, +es: List<&2, U.Ent>, v: U.Archive<xs, es>, +big: {BL.large(xs) == True{} : Bool}) -> {Laws.ents(T.xunarchive(xs)) == Laws.files(es) : List<&2, U.Ent>}:
  CMPd(29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), xs, es, v, big, 512n, {==}, 15n, {==}, {==})
