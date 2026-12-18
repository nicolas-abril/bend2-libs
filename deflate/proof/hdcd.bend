# Huffman layer, the decoder: huf_fast_at and huf_decode decode a live
# symbol, by the fast table's entry or by the canonical walk.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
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
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./ubits.bend as Ub
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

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
def FV.len(+lU: U32, +sU: U32, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}, +hs: {Nat.is_lt(U32.to_nat(sU), S.p2(9n)) == True{} : Bool}) -> {U32.shrn(Ft.fv(D.KP{}, lU, sU), 16n) == lU : U32}:
  +a = U32.shln(lU, 16n)
  +e2 = Nt.uinj(U32.shrn(a, 16n), lU, Equal.trans(Nat, U32.to_nat(U32.shrn(a, 16n)), W.hj(16n, U32.to_nat(a)), U32.to_nat(lU), W.shrn.hj(a, 16n),
    Equal.trans(Nat, W.hj(16n, U32.to_nat(a)), W.hj(16n, W.U(16n, U32.to_nat(lU))), U32.to_nat(lU), Equal.cong(Nat, Nat, z => W.hj(16n, z), U32.to_nat(a), W.U(16n, U32.to_nat(lU)), SHLV(16n, lU, 4n, hl, {==})), HJU(16n, U32.to_nat(lU)))))
  +e3 = Nt.uinj(U32.shrn(sU, 16n), 0, Equal.trans(Nat, U32.to_nat(U32.shrn(sU, 16n)), W.hj(16n, U32.to_nat(sU)), 0n, W.shrn.hj(sU, 16n), HJZ(16n, U32.to_nat(sU), 9n, hs, {==})))
  Equal.trans(U32, U32.shrn(U32.or(a, sU), 16n), U32.or(U32.shrn(a, 16n), U32.shrn(sU, 16n)), lU, Wb.shrn.or(a, sU, 16n),
    Equal.trans(U32, U32.or(U32.shrn(a, 16n), U32.shrn(sU, 16n)), U32.or(lU, 0), lU,
      Equal.trans(U32, U32.or(U32.shrn(a, 16n), U32.shrn(sU, 16n)), U32.or(lU, U32.shrn(sU, 16n)), U32.or(lU, 0), Equal.cong(U32, U32, u => U32.or(u, U32.shrn(sU, 16n)), U32.shrn(a, 16n), lU, e2), Equal.cong(U32, U32, u => U32.or(lU, u), U32.shrn(sU, 16n), 0, e3)),
      Wb.or0r(lU)))

# (l << 16 | s) & 65535 is s
def FV.sym(+lU: U32, +sU: U32, +hs: {Nat.is_lt(U32.to_nat(sU), S.p2(9n)) == True{} : Bool}) -> {U32.and(Ft.fv(D.KP{}, lU, sU), 65535) == sU : U32}:
  +a = U32.shln(lU, 16n)
  +M = Rd.mask(16n)
  +z1 = Equal.trans(Nat, U32.to_nat(U32.and(a, M)), S.val(S.bitsn(16n, a)), 0n, Rd.tk.val(16n, a, {==}),
    Equal.trans(Nat, S.val(S.bitsn(16n, a)), S.val(S.app(S.zeros(16n), S.bitsn(0n, lU))), 0n, Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(16n, a), S.app(S.zeros(16n), S.bitsn(0n, lU)), RB.shln.bits(16n, 0n, lU, {==})), {==}))
  +e2 = Nt.uinj(U32.and(a, M), 0, z1)
  +s16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(sU), S.p2(16n)), Nat.is_lt(U32.to_nat(sU), Arr.AR.P2(16n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(sU), z), S.p2(16n), Arr.AR.P2(16n), B.p2.P2(16n)), B.toP2(U32.to_nat(sU), 9n, 16n, hs, {==}))
  +s1 = Equal.trans(Nat, U32.to_nat(U32.and(sU, M)), S.val(S.bitsn(16n, sU)), U32.to_nat(sU), Rd.tk.val(16n, sU, {==}),
    Equal.trans(Nat, S.val(S.bitsn(16n, sU)), S.val(B.lsb(16n, U32.to_nat(sU))), U32.to_nat(sU), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(16n, sU), B.lsb(16n, U32.to_nat(sU)), B.bitsn.lsb(16n, sU)), Ft.VL(16n, U32.to_nat(sU), s16)))
  +e3 = Nt.uinj(U32.and(sU, M), sU, s1)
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
      Nt.clash0({U32.is_ne(v, 0) == True{} : Bool}, K, z)
    case 1n+(+m):
      Equal.trans(Bool, U32.is_ne(v, 0), Bool.not(Cmp.is_eq(Nat.cmp(1n+m, 0n))), True{}, E.une(v, 1n+m, ev), {==})

# Reading the table at buf & 511
# ------------------------------

def VLT(+L: Nat, +x: Nat) -> {Nat.is_lt(S.val(B.lsb(L, x)), S.p2(L)) == True{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(S.val(Con{B.odd(x), B.lsb(q, B.half(x))}), S.p2(1n+q)), Nat.is_lt(B.bup(B.odd(x), S.val(B.lsb(q, B.half(x)))), S.p2(1n+q)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(1n+q)), S.val(Con{B.odd(x), B.lsb(q, B.half(x))}), B.bup(B.odd(x), S.val(B.lsb(q, B.half(x)))), Ft.vcon(B.odd(x), B.lsb(q, B.half(x)))),
        B.bup.lt(B.odd(x), S.val(B.lsb(q, B.half(x))), S.p2(q), VLT(q, B.half(x))))

def LVL(+L: Nat, +x: Nat) -> {B.lsb(L, S.val(B.lsb(L, x))) == B.lsb(L, x) : List<&2, Bool>}:
  match L:
    case 0n:
      {==}
    case 1n+(+q):
      +t = B.lsb(q, B.half(x))
      Equal.trans(List<&2, Bool>, B.lsb(1n+q, S.val(Con{B.odd(x), t})), B.lsb(1n+q, B.bup(B.odd(x), S.val(t))), Con{B.odd(x), t},
        Equal.cong(Nat, List<&2, Bool>, z => B.lsb(1n+q, z), S.val(Con{B.odd(x), t}), B.bup(B.odd(x), S.val(t)), Ft.vcon(B.odd(x), t)),
        Equal.trans(List<&2, Bool>, B.lsb(1n+q, B.bup(B.odd(x), S.val(t))), Con{B.odd(x), B.lsb(q, S.val(t))}, Con{B.odd(x), t}, B.lsb.bup(q, B.odd(x), S.val(t)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{B.odd(x), z}, B.lsb(q, S.val(t)), t, LVL(q, B.half(x)))))

def m9() -> {511 == Rd.mask(9n) : U32}:
  {==}

# buf & 511 is the low nine bits of buf
def IDX(+buf: U32) -> {U32.to_nat(U32.and(buf, 511)) == S.val(B.lsb(9n, U32.to_nat(buf))) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.and(buf, 511)), U32.to_nat(U32.and(buf, Rd.mask(9n))), S.val(B.lsb(9n, U32.to_nat(buf))), Equal.cong(U32, Nat, m => U32.to_nat(U32.and(buf, m)), 511, Rd.mask(9n), m9()),
    Equal.trans(Nat, U32.to_nat(U32.and(buf, Rd.mask(9n))), S.val(S.bitsn(9n, buf)), S.val(B.lsb(9n, U32.to_nat(buf))), Rd.tk.val(9n, buf, {==}), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(9n, buf), B.lsb(9n, U32.to_nat(buf)), B.bitsn.lsb(9n, buf))))

def IDX.lt(+buf: U32) -> {Nat.is_lt(U32.to_nat(U32.and(buf, 511)), Arr.AR.P2(9n)) == True{} : Bool}:
  +x = S.val(B.lsb(9n, U32.to_nat(buf)))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(buf, 511)), Arr.AR.P2(9n)), Nat.is_lt(x, S.p2(9n)), True{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(buf, 511)), Arr.AR.P2(9n)), Nat.is_lt(x, Arr.AR.P2(9n)), Nat.is_lt(x, S.p2(9n)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(U32.and(buf, 511)), x, IDX(buf)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Arr.AR.P2(9n), S.p2(9n), Equal.sym(Nat, S.p2(9n), Arr.AR.P2(9n), B.p2.P2(9n)))),
    VLT(9n, U32.to_nat(buf)))

def IDX.lsb(+buf: U32) -> {B.lsb(9n, U32.to_nat(U32.and(buf, 511))) == B.lsb(9n, U32.to_nat(buf)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, B.lsb(9n, U32.to_nat(U32.and(buf, 511))), B.lsb(9n, S.val(B.lsb(9n, U32.to_nat(buf)))), B.lsb(9n, U32.to_nat(buf)), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(9n, z), U32.to_nat(U32.and(buf, 511)), S.val(B.lsb(9n, U32.to_nat(buf))), IDX(buf)), LVL(9n, U32.to_nat(buf)))

def flF.perf(+m: Nat, +i: Nat, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +NN: Arr.D.BT, +F: Arr.D.BT, +iU: U32, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}) -> {Arr.AR.perf(9n, Ft.flF(D.KP{}, m, i, l, dl, Lt, NN, F, iU)) == True{} : Bool}:
  match m:
    case 0n:
      hF
    case 1n+(+p):
      flF.perf(p, 1n+i, l, dl, Lt, Ft.stN9(D.KP{}, NN, S.nth(l, i)), Ft.stF(D.KP{}, F, NN, S.nth(l, i), Ft.fv(D.KP{}, Arr.AR.A.at(dl, Lt, i), iU)), (iU + 1 : U32), Ft.stF.perf(D.KP{}, F, NN, S.nth(l, i), Ft.fv(D.KP{}, Arr.AR.A.at(dl, Lt, i), iU), hF))

# huf_fast_at
# -----------

def hdf.b(c: Bool, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +ec: {Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511))) == Bool.pick(U32, c, Ft.fv(D.KP{}, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 0) : U32}, +hc: {c == Ft.lv9(D.KP{}, 1n+K) : Bool}) -> {D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511))), U32.is_ne(Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511))), 0)) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  match c:
    case True{}:
      +E = Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511)))
      +v = Ft.fv(D.KP{}, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))
      +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
      +hK10 = Equal.trans(Bool, Nat.is_lt(K, 9n), Ft.lv9(D.KP{}, 1n+K), True{}, Equal.sym(Bool, Ft.lv9(D.KP{}, 1n+K), Nat.is_lt(K, 9n), Ft.LV1(D.KP{}, K)), Equal.sym(Bool, True{}, Ft.lv9(D.KP{}, 1n+K), hc))
      +hl4 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.p2(4n)), Nat.is_lt(1n+K, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU), Arr.BP.lt.trans(1n+K, 10n, 16n, hK10, {==}))
      +hsU = T.HW.sym(l, H.hv.le15(l, P, hv), h9, s, hs, K, hL)
      +hs9 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), S.p2(9n)), Nat.is_lt(s, Arr.AR.P2(9n)), True{},
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), S.p2(9n)), Nat.is_lt(s, S.p2(9n)), Nat.is_lt(s, Arr.AR.P2(9n)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(9n)), U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), s, hsU), Equal.cong(Nat, Bool, z => Nat.is_lt(s, z), S.p2(9n), Arr.AR.P2(9n), B.p2.P2(9n))),
        E.lt.le1(s, S.lenl(l), Arr.AR.P2(9n), hs, h9))
      +fl = FV.len(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hl4, hs9)
      +fs = FV.sym(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hs9)
      +ne = fvne(U32.to_nat(v), v, K, {==}, Equal.trans(Nat, U32.to_nat(U32.shrn(v, 16n)), U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, Equal.cong(U32, Nat, u => U32.to_nat(u), U32.shrn(v, 16n), Arr.AR.A.at(dl, Lt, s), fl), hlU))
      Equal.trans(D.Hd, D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), E, U32.is_ne(E, 0)), D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), v, U32.is_ne(v, 0)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
        Equal.cong(U32, D.Hd, u => D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), u, U32.is_ne(u, 0)), E, v, ec),
        Equal.trans(D.Hd, D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), v, U32.is_ne(v, 0)), D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), v, True{}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
          Equal.cong(Bool, D.Hd, b => D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), v, b), U32.is_ne(v, 0), True{}, ne),
          Equal.trans(D.Hd, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(U32.shrn(v, 16n))), (cnt - U32.shrn(v, 16n) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, U32.and(v, 65535)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(Arr.AR.A.at(dl, Lt, s))), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
            Equal.trans(D.Hd, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(U32.shrn(v, 16n))), (cnt - U32.shrn(v, 16n) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, U32.and(v, 65535)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(Arr.AR.A.at(dl, Lt, s))), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, U32.and(v, 65535)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(Arr.AR.A.at(dl, Lt, s))), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
              Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(u)), (cnt - u : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, U32.and(v, 65535)}, U32.shrn(v, 16n), Arr.AR.A.at(dl, Lt, s), fl),
              Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(Arr.AR.A.at(dl, Lt, s))), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, u}, U32.and(v, 65535), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), fs)),
            Equal.cong(Nat, D.Hd, z => D.Hd{D.Br{a, pos, n, U32.shrn(buf, z), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU))))
    case False{}:
      +E = Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511)))
      +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
      +hw = T.HW(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)))
      +wl = Nt.uinj(T.wlen(T.WF(l, 15n, buf)), Arr.AR.A.at(dl, Lt, s), Equal.trans(Nat, U32.to_nat(T.wlen(T.WF(l, 15n, buf))), 1n+K, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), T.WLEN.ok(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb), Equal.sym(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU)))
      Equal.trans(D.Hd, D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), E, U32.is_ne(E, 0)), D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), 0, False{}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
        Equal.cong(U32, D.Hd, u => D.huf_fast_run(Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), u, U32.is_ne(u, 0)), E, 0, ec),
        Equal.trans(D.Hd, D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - T.wlen(T.WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, hw,
          Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - u : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, T.wlen(T.WF(l, 15n, buf)), Arr.AR.A.at(dl, Lt, s), wl)))

# huf_fast_at decodes a live symbol s whose code starts buf: s, with
# 1 + K = nth(l, s) bits consumed, by the fast entry or the walk
def HDF(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32) -> {D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  +X = U32.to_nat(buf)
  +idx = U32.to_nat(U32.and(buf, 511))
  +hl15 = H.hv.le15(l, P, hv)
  +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, hl15, s))
  +X9 = W.WALK.bits(l, P, hP, hv, s, hs, K, Nat.sub(14n, K), hL, hK15, T.g15(K, hK15), buf, rest, hb)
  +hsU = T.HW.sym(l, hl15, h9, s, hs, K, hL)
  +fe = Ft.FAST(D.KP{}, l, P, hP, hv, dl, Lt, s, hs, K, hL, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hsU, X, X9, idx, IDX.lt(buf), Equal.trans(List<&2, Bool>, B.lsb(9n, idx), B.lsb(9n, X), B.lsb(9n, X), IDX.lsb(buf), {==}), h9)
  +g = Arr.AR.get.ok(9n, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), Ft.FTt(D.KP{}, l, dl, Lt), {==}, flF.perf(S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ft.Ct(9n, 0), 0, Ft.Ct.perf(9n, 0)), {==}, U32.and(buf, 511), IDX.lt(buf))
  +r = hdf.b(Ft.lv9(D.KP{}, 1n+K), dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, fe, {==})
  Equal.trans(D.Hd, D.huf_fast_pick(Array.get(U32, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), U32.and(buf, 511)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l))), D.huf_fast_pick((Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), idx)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l))), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
    Equal.cong(Array<U32> & U32, D.Hd, x => D.huf_fast_pick(x, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l))), Array.get(U32, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), U32.and(buf, 511)), (Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), idx)), g),
    r)

# with the table as huf_build makes it
def HDH(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32) -> {D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  +e = Ft.FT.eq(D.KP{}, dl, hd, Lt, hp, l, hm, hdl, nU, hnU)
  +r = HDF(dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt)
  Equal.trans(D.Hd, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}), D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
    Equal.cong(Array<U32>, D.Hd, x => D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{}), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), e),
    Equal.trans(D.Hd, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, r,
      Equal.cong(Array<U32>, D.Hd, x => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{}), Equal.sym(Array<U32>, D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{}), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), e))))

# huf_decode on the reader
# ------------------------

# huf_decode on the reader
# ------------------------
# the reader holds the stream's bits Rd.VW(rs, Eb, Pp, Cc, buf), which start
# with s's code then R; st is the reader br_ready(.., 15) leaves

# after s's code, the reader's view is R
def HD.viewg(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(dE)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K)) == R : List<&2, Bool>}:
  +hl15 = H.hv.le15(l, P, hv)
  +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, hl15, s))
  +ge = Rd.rr.ge(rs, pos, buf, cnt, 15n, Pp, Cc, {==})
  +hKC = H.lt.le.trans(K, 15n, Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), hK15, ge)
  +vS = Equal.trans(List<&2, Bool>, Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), Rd.VW(rs, Eb, Pp, Cc, buf), S.app(S.hbits(l, s), R), Rd.rr.view(rs, Eb, pos, buf, cnt, 15n, Pp, Cc, hz, {==}, hE), hV)
  +tL = Rd.tk.view(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), hKC)
  +e = Equal.trans(List<&2, Bool>, S.app(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K))), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.app(S.hbits(l, s), R), Equal.sym(List<&2, Bool>, Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.app(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K))), tL), vS)
  +hl = Equal.trans(Nat, S.blen(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), 1n+K, S.blen(S.hbits(l, s)),
    Equal.trans(Nat, S.blen(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), S.blen(B.lsb(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))), 1n+K, Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), B.lsb(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), B.bitsn.lsb(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), W.blen.lsb(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))),
    Equal.trans(Nat, 1n+K, S.nth(l, s), S.blen(S.hbits(l, s)), Equal.sym(Nat, S.nth(l, s), 1n+K, hL), Equal.sym(Nat, S.blen(S.hbits(l, s)), S.nth(l, s), W.blen.msb(S.nth(l, s), S.hcode(l, s)))))
  W.ai2(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.hbits(l, s), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K)), R, hl, e)

def HD.view(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(d)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K)) == R : List<&2, Bool>}:
  HD.viewg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, d, h2, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)

# the 15 bits br_ready leaves start with s's code
def HD.bitsg(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(dE)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {S.bitsn(15n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))) == S.app(S.hbits(l, s), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))) : List<&2, Bool>}:
  +hl15 = H.hv.le15(l, P, hv)
  +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, hl15, s))
  +ge = Rd.rr.ge(rs, pos, buf, cnt, 15n, Pp, Cc, {==})
  +hKC = H.lt.le.trans(K, 15n, Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), hK15, ge)
  +vS = Equal.trans(List<&2, Bool>, Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), Rd.VW(rs, Eb, Pp, Cc, buf), S.app(S.hbits(l, s), R), Rd.rr.view(rs, Eb, pos, buf, cnt, 15n, Pp, Cc, hz, {==}, hE), hV)
  +tL = Rd.tk.view(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), hKC)
  +e = Equal.trans(List<&2, Bool>, S.app(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K))), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.app(S.hbits(l, s), R), Equal.sym(List<&2, Bool>, Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.app(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K))), tL), vS)
  +hl = Equal.trans(Nat, S.blen(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), 1n+K, S.blen(S.hbits(l, s)),
    Equal.trans(Nat, S.blen(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), S.blen(B.lsb(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))), 1n+K, Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), B.lsb(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), B.bitsn.lsb(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), W.blen.lsb(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))),
    Equal.trans(Nat, 1n+K, S.nth(l, s), S.blen(S.hbits(l, s)), Equal.sym(Nat, S.nth(l, s), 1n+K, hL), Equal.sym(Nat, S.blen(S.hbits(l, s)), S.nth(l, s), W.blen.msb(S.nth(l, s), S.hcode(l, s)))))
  +eA = Ft.ai1(S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.hbits(l, s), Rd.VW(rs, Eb, Rd.mP(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K)), R, hl, e)
  +X = U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))
  +k = Nat.sub(14n, K)
  Equal.trans(List<&2, Bool>, S.bitsn(15n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), B.lsb(15n, X), S.app(S.hbits(l, s), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))), B.bitsn.lsb(15n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))),
    Equal.trans(List<&2, Bool>, B.lsb(15n, X), B.lsb(Nat.add(1n+K, k), X), S.app(S.hbits(l, s), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), 15n, Nat.add(1n+K, k), Equal.sym(Nat, Nat.add(1n+K, k), 15n, T.g15(K, hK15))),
      Equal.trans(List<&2, Bool>, B.lsb(Nat.add(1n+K, k), X), S.app(B.lsb(1n+K, X), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))), S.app(S.hbits(l, s), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))), W.lsb.split(1n+K, k, X),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))), B.lsb(1n+K, X), S.hbits(l, s), Equal.trans(List<&2, Bool>, B.lsb(1n+K, X), S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), S.hbits(l, s), Equal.sym(List<&2, Bool>, S.bitsn(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))), B.lsb(1n+K, X), B.bitsn.lsb(1n+K, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))), eA)))))

def HD.bits(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(d)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {S.bitsn(15n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))) == S.app(S.hbits(l, s), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))))) : List<&2, Bool>}:
  HD.bitsg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, d, h2, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)

# huf_decode returns s, the reader past its 1 + K bits, the table unchanged
def HDg(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(dE)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {D.huf_decode(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}) == D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  +r0 = Rd.ready.okg(d, hdd, dE, hdE, rs, hrl, n, hn, pos, buf, cnt, 15, Pp, Cc, 15n, hPp, hCc, {==}, {==}, hbd)
  +r1 = Rd.MBr.flat(d, rs, n, Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))
  +hb = HD.bitsg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, dE, hdE, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)
  +h = HDH(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))), hb, Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)))
  Equal.trans(D.Hd, D.huf_fast_at(D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}), D.huf_fast_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}), D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
    Equal.cong(D.Br, D.Hd, b => D.huf_fast_at(b, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}), D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, Equal.trans(D.Br, D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), Rd.MBr(d, rs, n, Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, r0, r1)),
    h)

def HD(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(d)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {D.huf_decode(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}) == D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  HDg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, d, h2, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)

# the count after: mC - (1 + K)
def HD.cntg(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(dE)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {U32.to_nat((Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)) == Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K) : Nat}:
  +hl15 = H.hv.le15(l, P, hv)
  +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, hl15, s))
  +hKC = H.lt.le.trans(K, 15n, Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), hK15, Rd.rr.ge(rs, pos, buf, cnt, 15n, Pp, Cc, {==}))
  +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
  Rd.tk.cnt(Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Arr.AR.A.at(dl, Lt, s), Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K, Rd.rr.cnt(dE, hdE, rs, pos, buf, cnt, 15n, Pp, Cc, hPp, hCc, hC33, {==}, hbd), hlU, H.lt.le(K, Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), hKC))

def HD.cnt(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(d)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}) -> {U32.to_nat((Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)) == Nat.sub(Rd.mC(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K) : Nat}:
  HD.cntg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, d, h2, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)
