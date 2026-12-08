# The BD lists as sent (PROOF-PLAN.md, "Encoder dispatch"): huff_lens'
# 286 / 30 lengths are the first HLIT / HDIST of them followed by zeros
# (header's USEDZ), so encblock's block on the full lists has the bits of
# the block carrying only the lengths sent (btrunc's encb.app).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ./header.bend as H
import ./hufflens.bend as HF
import ../../proof-kit/divmod.bend as DM
import ./btrunc.bend as BT
import ./encblock.bend as E
import ./hdyn.bend as Hy
import ../deflate.bend as D

# hufflens' atl is header's seg
def atl.seg(k: Nat, +d: Nat, +t: Arr.D.BT, +j: Nat) -> {HF.atl(k, d, t, j) == H.seg(d, t, j, k) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Arr.AR.A.at(d, t, j), z}, HF.atl(p, d, t, 1n+j), H.seg(d, t, 1n+j, p), atl.seg(p, d, t, 1n+j))

# mt of an append
def mt.app(+a: List<&2, U32>, +b: List<&2, U32>) -> {HF.mt(H.napp(a, b)) == BT.lapp(HF.mt(a), HF.mt(b)) : List<&2, Nat>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{U32.to_nat(x), z}, HF.mt(H.napp(r, b)), BT.lapp(HF.mt(r), HF.mt(b)), mt.app(r, b))

# U32 zeros are Nat zeros
def zl.allz(+xs: List<&2, U32>, +h: {H.allz(xs) == True{} : Bool}) -> {BT.zl(HF.mt(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +h1 = Arr.BP.and.l(U32.is_eq(x, 0), H.allz(r), h)
      +h2 = Arr.BP.and.r(U32.is_eq(x, 0), H.allz(r), h)
      +ex = H.ueq(x, 0, h1)
      +e0 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), 0n), Nat.is_eq(U32.to_nat(0), 0n), True{}, Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), 0n), x, 0, ex), {==})
      Equal.trans(Bool, Bool.and(Nat.is_eq(U32.to_nat(x), 0n), BT.zl(HF.mt(r))), Bool.and(True{}, BT.zl(HF.mt(r))), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, BT.zl(HF.mt(r))), Nat.is_eq(U32.to_nat(x), 0n), True{}, e0), zl.allz(r, h2))

def lt0(x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

# L < 1 + I gives !(I < L)
def le.nlt(L: Nat, I: Nat, h: {Nat.is_lt(L, 1n+I) == True{} : Bool}) -> {Nat.is_lt(I, L) == False{} : Bool}:
  match L I:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      {==}
    case 1n+l 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+l) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(l, 0n), True{}, Equal.sym(Bool, Nat.is_lt(l, 0n), False{}, lt0(l)), h))
    case 1n+l 1n+i:
      le.nlt(l, i, h)

# the first N lengths: the first L, then zeros (J of header's USEDZ)
def SPL(+d: Nat, +t: Arr.D.BT, +L: Nat, +N: Nat, +hj: {H.J(d, t, L, N) == True{} : Bool}) -> {HF.mt(HF.atl(N, d, t, 0n)) == BT.lapp(HF.mt(H.seg(d, t, 0n, L)), HF.mt(H.seg(d, t, L, Nat.sub(N, L)))) : List<&2, Nat>}:
  +hl = Arr.BP.and.l(Nat.is_lt(L, 1n+N), H.allz(H.seg(d, t, L, Nat.sub(N, L))), hj)
  +eN = DM.add_sub(L, N, le.nlt(L, N, hl))
  +e1 = Equal.trans(List<&2, U32>, HF.atl(N, d, t, 0n), H.seg(d, t, 0n, N), H.seg(d, t, 0n, Nat.add(L, Nat.sub(N, L))), atl.seg(N, d, t, 0n), Equal.cong(Nat, List<&2, U32>, z => H.seg(d, t, 0n, z), N, Nat.add(L, Nat.sub(N, L)), Equal.sym(Nat, Nat.add(L, Nat.sub(N, L)), N, eN)))
  +e2 = Equal.trans(List<&2, U32>, HF.atl(N, d, t, 0n), H.seg(d, t, 0n, Nat.add(L, Nat.sub(N, L))), H.napp(H.seg(d, t, 0n, L), H.seg(d, t, L, Nat.sub(N, L))), e1, H.seg.app(d, t, L, 0n, Nat.sub(N, L)))
  Equal.trans(List<&2, Nat>, HF.mt(HF.atl(N, d, t, 0n)), HF.mt(H.napp(H.seg(d, t, 0n, L), H.seg(d, t, L, Nat.sub(N, L)))), BT.lapp(HF.mt(H.seg(d, t, 0n, L)), HF.mt(H.seg(d, t, L, Nat.sub(N, L)))), Equal.cong(List<&2, U32>, List<&2, Nat>, z => HF.mt(z), HF.atl(N, d, t, 0n), H.napp(H.seg(d, t, 0n, L), H.seg(d, t, L, Nat.sub(N, L))), e2), mt.app(H.seg(d, t, 0n, L), H.seg(d, t, L, Nat.sub(N, L))))

def SPL.z(+d: Nat, +t: Arr.D.BT, +L: Nat, +N: Nat, +hj: {H.J(d, t, L, N) == True{} : Bool}) -> {BT.zl(HF.mt(H.seg(d, t, L, Nat.sub(N, L)))) == True{} : Bool}:
  zl.allz(H.seg(d, t, L, Nat.sub(N, L)), Arr.BP.and.r(Nat.is_lt(L, 1n+N), H.allz(H.seg(d, t, L, Nat.sub(N, L))), hj))

# rld reads only a token's symbol and extra value: rts / rtks keep them
def rld.rt(+T: List<&2, D.Tok>, +p: U32) -> {H.rld(Hy.rtks(E.rts(T)), p) == H.rld(T, p) : List<&2, U32>}:
  match T:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          Equal.trans(List<&2, U32>, Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(Hy.rtks(E.rts(r)), s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(Hy.rtks(E.rts(r)), p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0))))), Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(Hy.rtks(E.rts(r)), p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0))))), Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(r, p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(r, 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(r, 0))))), Equal.cong(List<&2, U32>, List<&2, U32>, x => Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, x}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(Hy.rtks(E.rts(r)), p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0))))), H.rld(Hy.rtks(E.rts(r)), s), H.rld(r, s), rld.rt(r, s)), Equal.trans(List<&2, U32>, Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(Hy.rtks(E.rts(r)), p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0))))), Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(r, p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0))))), Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(r, p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(r, 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(r, 0))))), Equal.cong(List<&2, U32>, List<&2, U32>, x => Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), x), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(Hy.rtks(E.rts(r)), 0))))), H.rld(Hy.rtks(E.rts(r)), p), H.rld(r, p), rld.rt(r, p)), Equal.cong(List<&2, U32>, List<&2, U32>, x => Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, H.rld(r, s)}, Bool.pick(List<&2, U32>, U32.is_eq(s, 16), H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(r, p)), Bool.pick(List<&2, U32>, U32.is_eq(s, 17), H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), x), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), x)))), H.rld(Hy.rtks(E.rts(r)), 0), H.rld(r, 0), rld.rt(r, 0))))
