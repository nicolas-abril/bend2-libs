# Huffman layer, the decoder: huf_fast_at and huf_decode decode a live
# symbol, by the fast table's entry or by the canonical walk.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./htab.bend as T
import ./hft.bend as Ft
import ./rbits.bend as RB
import ./wbits.bend as Wb
import ./reader.bend as Rd
import ./packed.bend as Pk
import ../deflate.bend as D

# The entry's fields
# ------------------

# x << k for x below 2^j, j + k < 31
def SHLV(+k: Nat, +x: U32, +j: Nat, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(j)) == True{} : Bool}, +hj: {Nat.is_lt(Nat.add(k, j), 31n) == True{} : Bool}) -> {U32.to_nat(U32.shln(x, k)) == W.U(k, U32.to_nat(x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      +hq = Arr.BP.lt.trans(Nat.add(q, j), 1n+Nat.add(q, j), 31n, H.lt.self0(Nat.add(q, j)), hj)
      +ih = SHLV(q, x, j, hx, hq)
      +lt = Equal.trans(Bool, Nat.is_lt(W.U(q, U32.to_nat(x)), S.p2(Nat.add(q, j))), Nat.is_lt(W.U(q, U32.to_nat(x)), Arr.C4.Nat.up(q, S.p2(j))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(W.U(q, U32.to_nat(x)), z), S.p2(Nat.add(q, j)), Arr.C4.Nat.up(q, S.p2(j)), Equal.sym(Nat, Arr.C4.Nat.up(q, S.p2(j)), S.p2(Nat.add(q, j)), H.up.p2(q, j))),
        H.up.lt(q, U32.to_nat(x), S.p2(j), hx))
      +hH = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shln(x, q)), Arr.AR.H(32n)), Nat.is_lt(W.U(q, U32.to_nat(x)), Arr.AR.H(32n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.H(32n)), U32.to_nat(U32.shln(x, q)), W.U(q, U32.to_nat(x)), ih), B.toH(W.U(q, U32.to_nat(x)), Nat.add(q, j), lt, hq))
      Equal.trans(Nat, U32.to_nat(U32.shl(U32.shln(x, q))), Nat.double(U32.to_nat(U32.shln(x, q))), Nat.double(W.U(q, U32.to_nat(x))), Arr.AR.u32.shl(U32.shln(x, q), hH), Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(U32.shln(x, q)), W.U(q, U32.to_nat(x)), ih))

def HJU(+k: Nat, +x: Nat) -> {W.hj(k, W.U(k, x)) == x : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, B.half(W.hj(q, Nat.double(W.U(q, x)))), W.hj(q, B.half(Nat.double(W.U(q, x)))), x, Equal.sym(Nat, W.hj(q, B.half(Nat.double(W.U(q, x)))), B.half(W.hj(q, Nat.double(W.U(q, x)))), W.hj.half(q, Nat.double(W.U(q, x)))),
        Equal.trans(Nat, W.hj(q, B.half(Nat.double(W.U(q, x)))), W.hj(q, W.U(q, x)), x, Equal.cong(Nat, Nat, z => W.hj(q, z), B.half(Nat.double(W.U(q, x))), W.U(q, x), B.half.dbl(W.U(q, x))), HJU(q, x)))

def hj0(+L: Nat) -> {W.hj(L, 0n) == 0n : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => B.half(z), W.hj(q, 0n), 0n, hj0(q))

# x below 2^j, j <= L: x >> L is 0
def HJZ(+L: Nat, +x: Nat, +j: Nat, +hx: {Nat.is_lt(x, S.p2(j)) == True{} : Bool}, +hj: {Nat.is_lt(L, j) == False{} : Bool}) -> {W.hj(L, x) == 0n : Nat}:
  match L j:
    case L 0n:
      +e = W.lt1.z(x, hx)
      Equal.trans(Nat, W.hj(L, x), W.hj(L, 0n), 0n, Equal.cong(Nat, Nat, z => W.hj(L, z), x, 0n, Equal.sym(Nat, 0n, x, e)), hj0(L))
    case 0n 1n+(+i):
      Arr.C1.Bool.clash.tf({W.hj(0n, x) == 0n : Nat}, hj)
    case 1n+(+q) 1n+(+i):
      Equal.trans(Nat, B.half(W.hj(q, x)), W.hj(q, B.half(x)), 0n, Equal.sym(Nat, W.hj(q, B.half(x)), B.half(W.hj(q, x)), W.hj.half(q, x)), HJZ(q, B.half(x), i, B.half.lt(x, S.p2(i), hx), hj))

def m16() -> {65535 == Rd.mask(16n) : U32}:
  {==}

# (l << 16 | s) >> 16 is l
def FV.len(+lU: U32, +sU: U32, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}, +hs: {Nat.is_lt(U32.to_nat(sU), S.p2(9n)) == True{} : Bool}) -> {U32.shrn(Ft.fv(lU, sU), 16n) == lU : U32}:
  +a = U32.shln(lU, 16n)
  +e2 = Ft.uinj(U32.shrn(a, 16n), lU, Equal.trans(Nat, U32.to_nat(U32.shrn(a, 16n)), W.hj(16n, U32.to_nat(a)), U32.to_nat(lU), W.shrn.hj(a, 16n),
    Equal.trans(Nat, W.hj(16n, U32.to_nat(a)), W.hj(16n, W.U(16n, U32.to_nat(lU))), U32.to_nat(lU), Equal.cong(Nat, Nat, z => W.hj(16n, z), U32.to_nat(a), W.U(16n, U32.to_nat(lU)), SHLV(16n, lU, 4n, hl, {==})), HJU(16n, U32.to_nat(lU)))))
  +e3 = Ft.uinj(U32.shrn(sU, 16n), 0, Equal.trans(Nat, U32.to_nat(U32.shrn(sU, 16n)), W.hj(16n, U32.to_nat(sU)), 0n, W.shrn.hj(sU, 16n), HJZ(16n, U32.to_nat(sU), 9n, hs, {==})))
  Equal.trans(U32, U32.shrn(U32.or(a, sU), 16n), U32.or(U32.shrn(a, 16n), U32.shrn(sU, 16n)), lU, Wb.shrn.or(a, sU, 16n),
    Equal.trans(U32, U32.or(U32.shrn(a, 16n), U32.shrn(sU, 16n)), U32.or(lU, 0), lU,
      Equal.trans(U32, U32.or(U32.shrn(a, 16n), U32.shrn(sU, 16n)), U32.or(lU, U32.shrn(sU, 16n)), U32.or(lU, 0), Equal.cong(U32, U32, u => U32.or(u, U32.shrn(sU, 16n)), U32.shrn(a, 16n), lU, e2), Equal.cong(U32, U32, u => U32.or(lU, u), U32.shrn(sU, 16n), 0, e3)),
      Wb.or0r(lU)))

# (l << 16 | s) & 65535 is s
def FV.sym(+lU: U32, +sU: U32, +hs: {Nat.is_lt(U32.to_nat(sU), S.p2(9n)) == True{} : Bool}) -> {U32.and(Ft.fv(lU, sU), 65535) == sU : U32}:
  +a = U32.shln(lU, 16n)
  +M = Rd.mask(16n)
  +z1 = Equal.trans(Nat, U32.to_nat(U32.and(a, M)), S.val(S.bitsn(16n, a)), 0n, Rd.tk.val(16n, a, {==}),
    Equal.trans(Nat, S.val(S.bitsn(16n, a)), S.val(S.app(S.zeros(16n), S.bitsn(0n, lU))), 0n, Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(16n, a), S.app(S.zeros(16n), S.bitsn(0n, lU)), RB.shln.bits(16n, 0n, lU, {==})), {==}))
  +e2 = Ft.uinj(U32.and(a, M), 0, z1)
  +s16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(sU), S.p2(16n)), Nat.is_lt(U32.to_nat(sU), Arr.AR.P2(16n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(sU), z), S.p2(16n), Arr.AR.P2(16n), B.p2.P2(16n)), B.toP2(U32.to_nat(sU), 9n, 16n, hs, {==}))
  +s1 = Equal.trans(Nat, U32.to_nat(U32.and(sU, M)), S.val(S.bitsn(16n, sU)), U32.to_nat(sU), Rd.tk.val(16n, sU, {==}),
    Equal.trans(Nat, S.val(S.bitsn(16n, sU)), S.val(B.lsb(16n, U32.to_nat(sU))), U32.to_nat(sU), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(16n, sU), B.lsb(16n, U32.to_nat(sU)), B.bitsn.lsb(16n, sU)), Ft.VL(16n, U32.to_nat(sU), s16)))
  +e3 = Ft.uinj(U32.and(sU, M), sU, s1)
  Equal.trans(U32, U32.and(U32.or(a, sU), 65535), U32.and(U32.or(a, sU), M), sU, Equal.cong(U32, U32, m => U32.and(U32.or(a, sU), m), 65535, M, m16()),
    Equal.trans(U32, U32.and(U32.or(a, sU), M), U32.or(U32.and(a, M), U32.and(sU, M)), sU, Wb.and.or(a, sU, M),
      Equal.trans(U32, U32.or(U32.and(a, M), U32.and(sU, M)), U32.or(0, sU), sU,
        Equal.trans(U32, U32.or(U32.and(a, M), U32.and(sU, M)), U32.or(0, U32.and(sU, M)), U32.or(0, sU), Equal.cong(U32, U32, u => U32.or(u, U32.and(sU, M)), U32.and(a, M), 0, e2), Equal.cong(U32, U32, u => U32.or(0, u), U32.and(sU, M), sU, e3)),
        Wb.or0l(sU))))

# an entry whose length field is 1 + K is nonzero
def fvne(hN: Nat, +v: U32, +K: Nat, +ev: {U32.to_nat(v) == hN : Nat}, +hl: {U32.to_nat(U32.shrn(v, 16n)) == 1n+K : Nat}) -> {U32.is_ne(v, 0) == True{} : Bool}:
  match hN:
    case 0n:
      +z = Equal.trans(Nat, 0n, W.hj(16n, 0n), 1n+K, Equal.sym(Nat, W.hj(16n, 0n), 0n, hj0(16n)),
        Equal.trans(Nat, W.hj(16n, 0n), W.hj(16n, U32.to_nat(v)), 1n+K, Equal.cong(Nat, Nat, z => W.hj(16n, z), 0n, U32.to_nat(v), Equal.sym(Nat, U32.to_nat(v), 0n, ev)), Equal.trans(Nat, W.hj(16n, U32.to_nat(v)), U32.to_nat(U32.shrn(v, 16n)), 1n+K, Equal.sym(Nat, U32.to_nat(U32.shrn(v, 16n)), W.hj(16n, U32.to_nat(v)), W.shrn.hj(v, 16n)), hl)))
      Ft.clash0({U32.is_ne(v, 0) == True{} : Bool}, K, z)
    case 1n+(+m):
      Equal.trans(Bool, U32.is_ne(v, 0), Bool.not(Cmp.is_eq(Nat.cmp(1n+m, 0n))), True{}, E.une(v, 1n+m, ev), {==})
