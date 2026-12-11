# Reading a head in a window (LAWS.bend's read_head, read_end_at): the
# packed proofs of read_header, read_pax and read_end (tar5's HDRM, HDR0,
# hx's RDS, HXN, HDRX) over any array toArr(t) whose first |xs| bytes are
# xs (wb.bend), instead of toArr(packr(d, rev(xs))). Each read is the same
# list-level read of xs, so the steps are the packed ones; a read's bound
# is now within xs (1 + |xs|) rather than within the packed array (Bd(d)),
# and d only bounds U32 sums (1 + |xs| < Bd(d)).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words
import ../../byte-words/words.bend as UW
import ../../byte-words/lists.bend as BL
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar3.bend as T3
import ./tar4.bend as T4
import ./tar5.bend as T5
import ./px.bend as PX
import ./hx.bend as HX
import ./head.bend as Hd
import ./wb.bend as WB
import ./hs.bend as HS
import ./sz.bend as SZ
import ./dig.bend as DGT
import ./rx.bend as RX



def XB1(+d: Nat, +xs: List<&2, U32>, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +Y: Nat, +h: {Nat.is_lt(Y, Pk.lenn(xs)) == True{} : Bool}) -> {Nat.is_lt(Y, Lk.Bd(d)) == True{} : Bool}:
  Arr.BP.lt.trans(Y, Pk.lenn(xs), Lk.Bd(d), h, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hw))

def in512(+L: Nat, +a: Nat, +X: Nat, +ha: {Nat.is_lt(a, 512n) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(L, 512n), 1n+X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, a), X) == True{} : Bool}:
  Nt.ltB(1n+Nat.add(L, a), Nat.add(L, 512n), 1n+X, Nt.lt.addl(L, a, 512n, ha), hM)

def UEQ(+a: U32, +b: U32, +N: Nat, +ha: {U32.to_nat(a) == N : Nat}, +hb: {U32.to_nat(b) == N : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(N), b, Equal.sym(U32, U32.from_nat(N), a, Nt.hfl(a, N, ha)), Nt.hfl(b, N, hb))

def SUB512(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == Nat.add(X, 512n) : Nat}) -> {U32.to_nat((x - 512 : U32)) == X : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(512)), Nat.is_lt(Nat.add(X, 512n), 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(512)), U32.to_nat(x), Nat.add(X, 512n), hx), PX.nlt.add(X, 512n, 512n, {==}))
  Equal.trans(Nat, U32.to_nat((x - 512 : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(512)), X, Arr.BP.U.sub(x, 512, hl),
    Equal.trans(Nat, Nat.sub(U32.to_nat(x), U32.to_nat(512)), Nat.sub(Nat.add(X, 512n), 512n), X, Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), U32.to_nat(x), Nat.add(X, 512n), hx),
      Equal.trans(Nat, Nat.sub(Nat.add(X, 512n), 512n), Nat.sub(Nat.add(512n, X), 512n), X, Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n)), Arr.V.Sub.add(512n, X))))

def OFFN(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +off: U32, +L: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {(off + 512 - 512 : U32) == off : U32}:
  UEQ((off + 512 - 512 : U32), off, L, SUB512((off + 512 : U32), L, Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)), hoff)

# A member's header
# -----------------

def E.name.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 100n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(t), off, 100) == (Arr.AR.toArr(t), Ustar.field(100, name)) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)
  +cokF = Equal.trans(Bool, BL.chars_ok(Ustar.field(100, name)), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.field(100, name), String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
  +e1 = WB.HSL(d, h2, xs, t, ht, hw, 100n, L, SNil{}, off, hoff, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 100n, L, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 100n, L, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 100n, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 100n, Nat.add(L, 0n), SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 100n, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 100n, Nat.add(L, 0n), SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 100n, 0n, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 100n, 0n, SNil{}),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 100n, 0n, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), String.length(Ustar.field(100, name)), 0n, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
          Equal.cong(Nat, String, k => T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), k, 0n, SNil{}), 100n, String.length(Ustar.field(100, name)), Equal.sym(Nat, String.length(Ustar.field(100, name)), 100n, T1.F.len(name, hln))),
          T3.RSs(Ustar.field(100, name), Y, SNil{}, cokF)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, off)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(Ustar.field(100, name), SNil{})}), (Arr.AR.toArr(t), Ustar.field(100, name)),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, off), Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(Ustar.field(100, name), SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, off), Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(Ustar.field(100, name), SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(t), s}, T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(t), s), Ustar.srev(Ustar.srev(Ustar.field(100, name), SNil{}), SNil{}), Ustar.field(100, name), T3.srev2(Ustar.field(100, name))))

def E.size.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 124n), 12n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 124n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(t), (off + 124 : U32), 12) == (Arr.AR.toArr(t), HS.SP(Sf)) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = HS.SP(Sf)
  +Y = BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)
  +P = Nat.add(L, 124n)
  +hj = Lk.uadd(d, h2, off, 124, L, 124n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 124n), hb2))
  +e1 = WB.HSL(d, h2, xs, t, ht, hw, 12n, P, SNil{}, (off + 124 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 12n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 12n, P, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 12n, P, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 12n, 124n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 12n, 124n, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 12n, 124n, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 12n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), SNil{}), Ustar.srev(O, SNil{}),
        Equal.cong(Nat, String, i => T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 12n, i, SNil{}), 124n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), 124n, Equal.cong(Nat, Nat, z => Nat.add(z, 24n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, T5.lsbF(name, hln)))),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 12n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), SNil{}), T3.RSi(Y, 12n, 24n, SNil{}), Ustar.srev(O, SNil{}), T3.RSi.app(BL.str_bytes(Ustar.field(100, name)), Y, 12n, 24n, SNil{}),
          HS.RSHT.t(c, Ustar.field(100, name), Sf, cS, W)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, (off + 124 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(t), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, (off + 124 : U32)), Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, (off + 124 : U32)), Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(t), s}, T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(t), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

def E.kind.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 156n), Pk.lenn(xs)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(t), (off + 156 : U32)) == (Arr.AR.toArr(t), U32.and(c, 255)) : Array<U32> & U32}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)
  +hj = Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, XB1(d, xs, hw, Nat.add(L, 156n), hb))
  +e = Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n)), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 156n), U32.and(c, 255), T5.SPXh(xs, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), hx, 156n),
    Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 156n), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n)), U32.and(c, 255),
      Equal.cong(Nat, U32, i => Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), i), 156n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n), 156n, Equal.cong(Nat, Nat, z => Nat.add(z, 56n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, T5.lsbF(name, hln)))),
      Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n)), Lk.at(Y, 56n), U32.and(c, 255), T3.at.app(BL.str_bytes(Ustar.field(100, name)), Y, 56n), HS.K56t(c, Ustar.field(100, name), Sf, W))))
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(t), (off + 156 : U32)), (Arr.AR.toArr(t), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n))), (Arr.AR.toArr(t), U32.and(c, 255)), WB.RDU(t, xs, ht, (off + 156 : U32), Nat.add(L, 156n), hj, hb),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), z), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n)), U32.and(c, 255), e))

def E.p0.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 345n), Pk.lenn(xs)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(t), (off + 345 : U32)) == (Arr.AR.toArr(t), 0) : Array<U32> & U32}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)
  +hj = Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, XB1(d, xs, hw, Nat.add(L, 345n), hb))
  +e = Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 345n)), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 345n), 0, T5.SPXh(xs, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), hx, 345n),
    Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 345n), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 245n)), 0,
      Equal.cong(Nat, U32, i => Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), i), 345n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 245n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 245n), 345n, Equal.cong(Nat, Nat, z => Nat.add(z, 245n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, T5.lsbF(name, hln)))),
      Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 245n)), Lk.at(Y, 245n), 0, T3.at.app(BL.str_bytes(Ustar.field(100, name)), Y, 245n), HS.P245t(c, Ustar.field(100, name), Sf, W))))
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(t), (off + 345 : U32)), (Arr.AR.toArr(t), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 345n))), (Arr.AR.toArr(t), 0), WB.RDU(t, xs, ht, (off + 345 : U32), Nat.add(L, 345n), hj, hb),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), z), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 345n)), 0, e))

def HW.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 100n), Pk.lenn(xs)) == True{} : Bool}) -> {U32.is_eq(WB.WT(t, Nat.add(Q, 25n)), 0) == False{} : Bool}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)
  +X = Nat.add(Q, 25n)
  +V = WB.WT(t, X)
  +pos = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(Q)), 100n), Nat.add(L, 100n), Nt.DDA(Q, 25n), Equal.cong(Nat, Nat, z => Nat.add(z, 100n), Nat.double(Nat.double(Q)), L, hQ))
  +h48 = Equal.trans(U32, U32.and(U32.shrn(V, 0n), 255), WB.MB(t, Nat.double(Nat.double(X))), 48, Equal.sym(U32, WB.MB(t, Nat.double(Nat.double(X))), U32.and(U32.shrn(V, U32.to_nat(U32.shln(Pk.c4(0n), 3n))), 255), WB.MBEQ(t, Nat.double(Nat.double(X)), X, 0n, Pk.q4.c0(X), Pk.r4.c0(X))),
    Equal.trans(U32, WB.MB(t, Nat.double(Nat.double(X))), WB.MB(t, Nat.add(L, 100n)), 48, Equal.cong(Nat, U32, k => WB.MB(t, k), Nat.double(Nat.double(X)), Nat.add(L, 100n), pos),
      Equal.trans(U32, WB.MB(t, Nat.add(L, 100n)), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 100n), 48, WB.BYT(t, xs, ht, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), hx, 100n, hb),
        Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 100n), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n)), 48,
          Equal.cong(Nat, U32, i => Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), i), 100n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n), 100n, Equal.cong(Nat, Nat, z => Nat.add(z, 0n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, T5.lsbF(name, hln)))),
          Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n)), Lk.at(Y, 0n), 48, T3.at.app(BL.str_bytes(Ustar.field(100, name)), Y, 0n), HS.B100t(c, Ustar.field(100, name), Sf, W))))))
  T4.WNZ(V, h48)

def E.ck.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 148n), 8n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(t), (off + 148 : U32), 8) == (Arr.AR.toArr(t), Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), "\0 ")) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), "\0 ")
  +Y = BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)
  +P = Nat.add(L, 148n)
  +hj = Lk.uadd(d, h2, off, 148, L, 148n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 148n), hb2))
  +e1 = WB.HSL(d, h2, xs, t, ht, hw, 8n, P, SNil{}, (off + 148 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 8n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 8n, P, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), 8n, P, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 8n, 148n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 8n, 148n, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 8n, 148n, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 8n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), SNil{}), Ustar.srev(O, SNil{}),
        Equal.cong(Nat, String, i => T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 8n, i, SNil{}), 148n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), 148n, Equal.cong(Nat, Nat, z => Nat.add(z, 48n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, T5.lsbF(name, hln)))),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 8n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), SNil{}), T3.RSi(Y, 8n, 48n, SNil{}), Ustar.srev(O, SNil{}), T3.RSi.app(BL.str_bytes(Ustar.field(100, name)), Y, 8n, 48n, SNil{}),
          HS.ck.RS(c, Ustar.field(100, name), Sf, W)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, (off + 148 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(t), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, (off + 148 : U32)), Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, (off + 148 : U32)), Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(t), s}, T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(t), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

def HDRM.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hc: {U32.is_lt(c, 256) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), name, HS.ZS(Sf), U32.and(c, 255), off, False{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +B : Nat = 1n+Pk.lenn(xs)
  +hB = hM
  +b100 = Arr.BP.lt.trans(Nat.add(L, 100n), Nat.add(L, 512n), B, Nt.lt.addl(L, 100n, 512n, {==}), hB)
  +b124 = Arr.BP.lt.trans(Nat.add(L, 124n), Nat.add(L, 512n), B, Nt.lt.addl(L, 124n, 512n, {==}), hB)
  +b136 = Nt.lt.sub(Nat.add(Nat.add(L, 124n), 12n), Nat.add(L, 136n), B, Arr.C4.Nat.add_assoc(L, 124n, 12n), Arr.BP.lt.trans(Nat.add(L, 136n), Nat.add(L, 512n), B, Nt.lt.addl(L, 136n, 512n, {==}), hB))
  +b156 = Arr.BP.lt.trans(Nat.add(L, 156n), Nat.add(L, 512n), B, Nt.lt.addl(L, 156n, 512n, {==}), hB)
  +b148 = Arr.BP.lt.trans(Nat.add(L, 148n), Nat.add(L, 512n), B, Nt.lt.addl(L, 148n, 512n, {==}), hB)
  +b156s = Nt.lt.sub(Nat.add(Nat.add(L, 156n), 356n), Nat.add(L, 512n), B, Arr.C4.Nat.add_assoc(L, 156n, 356n), hB)
  +b345 = Arr.BP.lt.trans(Nat.add(L, 345n), Nat.add(L, 512n), B, Nt.lt.addl(L, 345n, 512n, {==}), hB)
  +b156c = Nt.lt.sub(Nat.add(Nat.add(L, 148n), 8n), Nat.add(L, 156n), B, Arr.C4.Nat.add_assoc(L, 148n, 8n), b156)
  +hFl = T1.F.len(name, T1.name.len(name, hs))
  +cF = Equal.trans(Bool, BL.chars_ok(Ustar.field(100, name)), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.field(100, name), String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, T1.name.len(name, hs))), T2.cok.F(name, hs))
  +e148 = Equal.trans(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(t), 0}, off), Ustar.Hk{Arr.AR.toArr(t), T5.sumP(148n, Lk.rev_onto(xs, []), L, 0)}, Ustar.Hk{Arr.AR.toArr(t), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))}, WB.HKL(d, h2, xs, t, ht, hw, 148n, L, 0, off, hoff, b148), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(t), v}, T5.sumP(148n, Lk.rev_onto(xs, []), L, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))), Equal.trans(U32, T5.sumP(148n, Lk.rev_onto(xs, []), L, 0), T5.sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), L, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
      Equal.cong(List<&2, U32>, U32, l => T5.sumP(148n, Lk.rev_onto(l, []), L, 0), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), hx),
      Equal.trans(U32, T5.sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), L, 0), T5.sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), Nat.add(L, 0n), 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
        Equal.cong(Nat, U32, k => T5.sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), k, 0), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
        Equal.trans(U32, T5.sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), Nat.add(L, 0n), 0), T5.sumI(148n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
          T5.SPE(148n, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 0n, 0),
          Equal.trans(U32, T5.sumI(148n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 0n, 0), T5.sumI(148n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(HS.SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
            Equal.cong(List<&2, U32>, U32, l => T5.sumI(148n, l, 0n, 0), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(HS.SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), HS.ck.ZS(c, Ustar.field(100, name), Sf, W)),
            HS.ck.S148(c, Ustar.field(100, name), Sf, cS, W, hFl, cF)))))))
  +e356 = Equal.trans(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(t), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(t), T5.sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, Ustar.Hk{Arr.AR.toArr(t), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, WB.HKL(d, h2, xs, t, ht, hw, 356n, Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))), (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 156n), b156)), b156s), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(t), v}, T5.sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Equal.trans(U32, T5.sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), T5.sumP(356n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
      Equal.cong(List<&2, U32>, U32, l => T5.sumP(356n, Lk.rev_onto(l, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), hx),
      Equal.trans(U32, T5.sumP(356n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W))), []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), T5.sumI(356n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
        T5.SPE(356n, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
        Equal.trans(U32, T5.sumI(356n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), T5.sumI(356n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(HS.SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
          Equal.cong(List<&2, U32>, U32, l => T5.sumI(356n, l, 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HTt(c, Ustar.field(100, name), Sf)), W)), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(HS.SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), HS.ck.ZS(c, Ustar.field(100, name), Sf, W)),
          HS.ck.S356(c, Ustar.field(100, name), Sf, W, T5.lsbF(name, T1.name.len(name, hs)), hc, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))))))))
  +eS = HS.ck.SUM(c, Ustar.field(100, name), Sf)
  +eCK = E.ck.t(c, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, hs, b156c, b148)
  HS.HDRM.g(Arr.AR.toArr(t), off, n, name, Sf, c, WB.HZm(t, 128n, True{}, Q), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(HS.SP(Sf), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0), HS.SP(Sf), T5.geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM), WB.HZL(d, h2, t, 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, WB.XB(d, xs, hw, Nat.add(L, 512n), hB))), WB.HZ.f(t, 128n, True{}, Q, 25n, {==}, HW.t(c, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, hs, Q, hQ, in512(L, 100n, Pk.lenn(xs), {==}, hM))), e148, e356, eS, eCK, T5.SOK(Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Sf)), 0)), E.name.t(c, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, hs, b100), E.p0.t(c, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, hs, in512(L, 345n, Pk.lenn(xs), {==}, hM)), T5.NAMEF(name, hs), E.size.t(c, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, hs, b136, b124), {==}, E.kind.t(c, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, hs, in512(L, 156n, Pk.lenn(xs), {==}, hM)))

def HDRM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HT(Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), name, HS.ZS(Sf), 48, off, False{}} : Ustar.Hdr}:
  HDRM.t(48, d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, Q, hQ, n, hn, hN, hs, hM, {==})

def HXN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +Sf: String, +cS: {BL.chars_ok(HS.SP(Sf)) == True{} : Bool}, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(HS.HT(Ustar.field(100, name), Sf)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), name, HS.ZS(Sf), 48, off, False{}} : Ustar.Hdr}:
  Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_go(h, n), Ustar.header_at(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), name, HS.ZS(Sf), 48, off, False{}}, HDRM(d, hd, h2, xs, t, ht, hw, pre, name, Sf, cS, W, hx, off, hoff, Q, hQ, n, hn, hN, hs, hM))

def RDS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +S: String, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(BL.str_bytes(S), post)) : List<&2, U32>}, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(pre2) : Nat}, +k: U32, +hk: {U32.to_nat(k) == String.length(S) : Nat}, +hc: {BL.chars_ok(S) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), String.length(S)), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(t), j, k) == (Arr.AR.toArr(t), S) : Array<U32> & String}:
  +L = Pk.lenn(pre2)
  +N = String.length(S)
  +Z = BL.app(BL.str_bytes(S), post)
  +e1 = WB.HSL(d, h2, xs, t, ht, hw, N, L, SNil{}, j, hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), Ustar.srev(S, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), N, L, SNil{}), xs, BL.app(pre2, Z), hx2),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), Ustar.srev(S, SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), T3.RSi(Z, N, 0n, SNil{}), Ustar.srev(S, SNil{}), T3.RSE(pre2, Z, N, 0n, SNil{}), T3.RSs(S, post, SNil{}, hc))))
  +e3 = Equal.trans(Ustar.Hs2, Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(S, SNil{})}, e1, Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(t), s}, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), Ustar.srev(S, SNil{}), e2))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(U32.to_nat(k), Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), (Arr.AR.toArr(t), S),
    Equal.cong(Nat, Array<U32> & String, z => Ustar.hs_of(Ustar.hs_loop(z, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), U32.to_nat(k), N, hk),
    Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(S, SNil{})}), (Arr.AR.toArr(t), S),
      Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(S, SNil{})}, e3),
      Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(t), s), Ustar.srev(Ustar.srev(S, SNil{}), SNil{}), S, T3.srev2(S))))

# A zero block
# ------------

def at.zr(K: Nat, +R: List<&2, U32>, j: Nat, +hj: {Nat.is_lt(j, K) == True{} : Bool}) -> {Lk.at(BL.app(BL.zeros(K), R), j) == 0 : U32}:
  match K j:
    case 0n k:
      Arr.C1.Bool.clash.ft({Lk.at(BL.app(BL.zeros(0n), R), k) == 0 : U32}, Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Arr.V.Lt.no0(k)), hj))
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      at.zr(p, R, q, hj)

def inZ(+xs: List<&2, U32>, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, +j: Nat, +hj: {Nat.is_lt(j, K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(pre), j), Pk.lenn(xs)) == True{} : Bool}:
  +L = Pk.lenn(pre)
  +M = Pk.lenn(R)
  +Z = BL.app(BL.zeros(K), R)
  +e = Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(Z)), Nat.add(L, Nat.add(K, M)), Lk.lenx(xs, pre, Z, hx),
    Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(Z), Nat.add(K, M), Equal.trans(Nat, Pk.lenn(Z), Nat.add(Pk.lenn(BL.zeros(K)), M), Nat.add(K, M), Lk.lenn.app(BL.zeros(K), R), Equal.cong(Nat, Nat, z => Nat.add(z, M), Pk.lenn(BL.zeros(K)), K, Lk.lenn.zeros(K)))))
  +hjk = Nt.ltB(1n+j, K, 1n+Nat.add(K, M), hj, Nt.le.addr(K, M))
  Nt.lt.sub2(Nat.add(L, j), Pk.lenn(xs), Nat.add(L, Nat.add(K, M)), e, Nt.lt.addl(L, j, Nat.add(K, M), hjk))

def wzr(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +r: Nat, +eq4: {Pk.q4(Nat.add(r, Nat.double(Nat.double(Q)))) == Q : Nat}, +er4: {Pk.r4(Nat.add(r, Nat.double(Nat.double(Q)))) == r : Nat}, +hj: {Nat.is_lt(Nat.add(r, i), K) == True{} : Bool}) -> {U32.and(U32.shrn(WB.WT(t, Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255) == 0 : U32}:
  +k = Nat.add(r, Nat.double(Nat.double(Q)))
  +L = Pk.lenn(pre)
  +j = Nat.add(r, i)
  +Z = BL.app(BL.zeros(K), R)
  +V = U32.and(U32.shrn(WB.WT(t, Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255)
  +pos = Equal.trans(Nat, k, Nat.add(r, Nat.add(L, i)), Nat.add(L, j), Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.double(Nat.double(Q)), Nat.add(L, i), hQ), T5.sh(r, L, i))
  Equal.trans(U32, V, WB.MB(t, k), 0, Equal.sym(U32, WB.MB(t, k), V, WB.MBEQ(t, k, Q, r, eq4, er4)),
    Equal.trans(U32, WB.MB(t, k), WB.MB(t, Nat.add(L, j)), 0, Equal.cong(Nat, U32, z => WB.MB(t, z), k, Nat.add(L, j), pos),
      Equal.trans(U32, WB.MB(t, Nat.add(L, j)), Lk.at(Z, j), 0, WB.BYT(t, xs, ht, pre, Z, hx, j, inZ(xs, pre, K, R, hx, j, hj)), at.zr(K, R, j, hj))))

def WZ(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +h3: {Nat.is_lt(3n+i, K) == True{} : Bool}) -> {WB.WT(t, Q) == 0 : U32}:
  +h2 = Pk.lt.pred(2n+i, K, h3)
  +h1 = Pk.lt.pred(1n+i, K, h2)
  +h0 = Pk.lt.pred(i, K, h1)
  T4.WZ4(WB.WT(t, Q),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 0n, Pk.q4.c0(Q), Pk.r4.c0(Q), h0),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 1n, Pk.q4.c1(Q), Pk.r4.c1(Q), h1),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 2n, Pk.q4.c2(Q), Pk.r4.c2(Q), h2),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 3n, Pk.q4.c3(Q), Pk.r4.c3(Q), h3))

def HZ.t(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, k: Nat, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hk: {Nat.is_lt(Nat.add(Nat.double(Nat.double(k)), i), 1n+K) == True{} : Bool}) -> {WB.HZm(t, k, True{}, Q) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +D = Nat.double(Nat.double(p))
      +h3 = Nt.lt.addr(D, Nat.add(3n, i), K, Nt.lt.sub(Nat.add(D, Nat.add(3n, i)), Nat.add(3n, Nat.add(D, i)), K, Equal.sym(Nat, Nat.add(3n, Nat.add(D, i)), Nat.add(D, Nat.add(3n, i)), T5.sh(3n, D, i)), hk))
      +hk2 = Nt.lt.sub(Nat.add(D, Nat.add(4n, i)), Nat.add(4n, Nat.add(D, i)), 1n+K, Equal.sym(Nat, Nat.add(4n, Nat.add(D, i)), Nat.add(D, Nat.add(4n, i)), T5.sh(4n, D, i)), hk)
      +hQ2 = Equal.trans(Nat, Nat.double(Nat.double(1n+Q)), Nat.add(4n, Nat.add(Pk.lenn(pre), i)), Nat.add(Pk.lenn(pre), Nat.add(4n, i)), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.double(Nat.double(Q)), Nat.add(Pk.lenn(pre), i), hQ), T5.sh(4n, Pk.lenn(pre), i))
      %Equal.sym(U32, WB.WT(t, Q), 0, WZ(t, xs, ht, pre, K, R, hx, Q, i, hQ, h3)) : {WB.HZm(t, p, Bool.and(True{}, U32.is_eq(_, 0)), 1n+Q) == True{} : Bool}
      HZ.t(t, xs, ht, pre, K, R, hx, p, 1n+Q, Nat.add(4n, i), hQ2, hk2)

def HDR0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(512n), R)) : List<&2, U32>},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool})
    -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 512n), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(L, Pk.lenn(BL.zeros(512n))), 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, z), 1n+Pk.lenn(xs)), 512n, Pk.lenn(BL.zeros(512n)), Equal.sym(Nat, Pk.lenn(BL.zeros(512n)), 512n, Lk.lenn.zeros(512n))), Hd.HEND(pre, BL.zeros(512n), R, xs, hx))
  +hB = WB.XB(d, xs, hw, Nat.add(L, 512n), hM)
  +hQ0 = Equal.trans(Nat, Nat.double(Nat.double(Q)), L, Nat.add(L, 0n), hQ, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, T5.geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(t), off, _) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(t), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(t), WB.HZm(t, 128n, True{}, Q)}, WB.HZL(d, h2, t, 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Bool, WB.HZm(t, 128n, True{}, Q), True{}, HZ.t(t, xs, ht, pre, 512n, R, hx, 128n, Q, 0n, hQ0, {==})) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(t), _}), off) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  {==}

# A member's head
# ---------------

# the second of an or that is false
def ORR(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.ft({b == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      h

def OFFXs(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +off: U32, +name: String, +size: U64.U64, +L: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool},
    +hX: {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(L, 512n), U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0))), U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)))), 512n), Lk.Bd(d)) == True{} : Bool})
    -> {(off + (1024 + Ustar.slen(Ustar.pax_recs(name, size), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)) : U32) - 512 : U32) == (off + 512 + Ustar.slen(Ustar.pax_recs(name, size), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)) : U32) : U32}:
  +nr = Ustar.slen(Ustar.pax_recs(name, size), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +E = Nat.add(Nat.add(1024n, NR), PD)
  +Xn = Nat.add(Nat.add(Nat.add(L, 512n), NR), PD)
  +a4 = Hd.A4(L, NR, PD)
  +hB = Nt.lt.sub(Nat.add(L, E), Nat.add(Xn, 512n), Lk.Bd(d), Equal.sym(Nat, Nat.add(Xn, 512n), Nat.add(L, E), a4), hX)
  +eA = Lk.uadd(d, h2, off, (1024 + nr + Ustar.pad32(nr) : U32), L, E, hoff, Hd.EVs(name, size, hb), hB)
  +eL = SUB512((off + (1024 + nr + Ustar.pad32(nr) : U32) : U32), Xn, Equal.trans(Nat, U32.to_nat((off + (1024 + nr + Ustar.pad32(nr) : U32) : U32)), Nat.add(L, E), Nat.add(Xn, 512n), eA, Equal.sym(Nat, Nat.add(Xn, 512n), Nat.add(L, E), a4)))
  +b3 = Arr.V.Lt.mono(Xn, 512n, Lk.Bd(d), hX)
  +b2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, Lk.Bd(d), b3)
  +b1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, Lk.Bd(d), b2)
  +e512 = Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, b1)
  +e2 = Lk.uadd(d, h2, (off + 512 : U32), nr, Nat.add(L, 512n), NR, e512, {==}, b2)
  +eR = Lk.uadd(d, h2, (off + 512 + nr : U32), Ustar.pad32(nr), Nat.add(Nat.add(L, 512n), NR), PD, e2, {==}, b3)
  UEQ((off + (1024 + nr + Ustar.pad32(nr) : U32) - 512 : U32), (off + 512 + nr + Ustar.pad32(nr) : U32), Xn, eL, eR)

# a pax head, then anything, as the 'x' header (field F, tail HTx), the
# records r, their padding Pd and the member's header (F2, HT2)
def MBWs(+name: String, +size: U64.U64, +W: List<&2, U32>, +hX: {Ustar.needs_x(name, size) == True{} : Bool}, +hl: {Nat.is_lt(String.length(Ustar.cut(100n, name)), 101n) == True{} : Bool}) -> {BL.app(BL.str_bytes(Ustar.entry_head(name, size)), W) == BL.app(BL.str_bytes(Ustar.field(100, "PaxHeader")), BL.app(BL.str_bytes(HS.HTt(120, Ustar.field(100, "PaxHeader"), Ustar.size_field(U64.from_u32(Ustar.slen(Ustar.pax_recs(name, size), 0))))), BL.app(BL.str_bytes(Ustar.pax_recs(name, size)), BL.app(BL.str_bytes(Ustar.sfill(U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0))), 0, SNil{})), BL.app(BL.str_bytes(Ustar.field(100, Ustar.cut(100n, name))), BL.app(BL.str_bytes(HS.HT(Ustar.field(100, Ustar.cut(100n, name)), Ustar.size_field(size))), W)))))) : List<&2, U32>}:
  +r = Ustar.pax_recs(name, size)
  +nr = Ustar.slen(r, 0)
  +F = Ustar.field(100, "PaxHeader")
  +HTx = HS.HTt(120, F, Ustar.size_field(U64.from_u32(nr)))
  +Pd = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +F2 = Ustar.field(100, nm)
  +HT2 = HS.HT(F2, Ustar.size_field(size))
  +EH = String.append(String.append(String.append(F, HTx), String.append(r, Pd)), String.append(F2, HT2))
  +e1 = Equal.cong(Bool, String, b => Ustar.entry_if(b, name, size), Ustar.needs_x(name, size), True{}, hX)
  +e2 = Equal.cong(String, String, z => String.append(String.append(z, String.append(r, Pd)), Ustar.header(nm, size)), Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(F, HTx), HS.HEQ.s(120, "PaxHeader", U64.from_u32(nr), {==}))
  +e3 = Equal.cong(String, String, z => String.append(String.append(String.append(F, HTx), String.append(r, Pd)), z), Ustar.header(nm, size), String.append(F2, HT2), HS.HEQ(nm, size, hl))
  +eH = Equal.trans(String, Ustar.entry_head(name, size), Ustar.entry_if(True{}, name, size), EH, e1, Equal.trans(String, String.append(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), Ustar.header(nm, size)), String.append(String.append(String.append(F, HTx), String.append(r, Pd)), Ustar.header(nm, size)), EH, e2, e3))
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), W), BL.app(BL.str_bytes(EH), W), BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(HTx), BL.app(BL.str_bytes(r), BL.app(BL.str_bytes(Pd), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W)))))),
    Equal.cong(String, List<&2, U32>, z => BL.app(BL.str_bytes(z), W), Ustar.entry_head(name, size), EH, eH),
    HX.FL6(F, HTx, r, Pd, F2, HT2, W))

def HDRXs(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +size: U64.U64, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hX: {Ustar.needs_x(name, size) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(pre), 512n), U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0))), U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)))), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + 512 + Ustar.slen(Ustar.pax_recs(name, size), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)) : U32), False{}}))) : Ustar.Hdr}:
  +r = Ustar.pax_recs(name, size)
  +nr = Ustar.slen(r, 0)
  +F = Ustar.field(100, "PaxHeader")
  +HTx = HS.HTt(120, F, Ustar.size_field(U64.from_u32(nr)))
  +Pd = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +F2 = Ustar.field(100, nm)
  +HT2 = HS.HT(F2, Ustar.size_field(size))
  +W3 = W
  +L = Pk.lenn(pre)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +sbF = BL.str_bytes(F)
  +sbH = BL.str_bytes(HTx)
  +sbr = BL.str_bytes(r)
  +sbP = BL.str_bytes(Pd)
  +REST2 = BL.app(sbP, BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3)))
  +hok = HX.CUT100(name, hc)
  +hl2 = T1.name.len(nm, hok)
  +hxL = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), W)), BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, z => BL.app(pre, z), BL.app(BL.str_bytes(Ustar.entry_head(name, size)), W), BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2))), MBWs(name, size, W, hX, hl2)))
  +hk = Hd.RNR(name, size, hb)
  +eLr = Equal.trans(Nat, Pk.lenn(sbr), String.length(r), NR, Lk.lenn.sb(r), Equal.sym(Nat, NR, String.length(r), hk))
  +eLP = Equal.trans(Nat, Pk.lenn(sbP), String.length(Pd), PD, Lk.lenn.sb(Pd), Equal.trans(Nat, String.length(Pd), Nat.add(PD, 0n), PD, T1.sfill.len(PD, 0, SNil{}), Arr.C4.Nat.add_zero(PD)))
  +eLF = T5.lsbF("PaxHeader", {==})
  +eLH = HS.HT.len.t(120, F, Ustar.size_field(U64.from_u32(nr)))
  +eR2 = Equal.trans(Nat, Pk.lenn(BL.app(sbr, sbP)), Nat.add(Pk.lenn(sbr), Pk.lenn(sbP)), Nat.add(NR, PD), Lk.lenn.app(sbr, sbP), Equal.trans(Nat, Nat.add(Pk.lenn(sbr), Pk.lenn(sbP)), Nat.add(NR, Pk.lenn(sbP)), Nat.add(NR, PD), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(sbP)), Pk.lenn(sbr), NR, eLr), Equal.cong(Nat, Nat, z => Nat.add(NR, z), Pk.lenn(sbP), PD, eLP)))
  +eR3 = Equal.trans(Nat, Pk.lenn(BL.app(sbH, BL.app(sbr, sbP))), Nat.add(Pk.lenn(sbH), Pk.lenn(BL.app(sbr, sbP))), Nat.add(412n, Nat.add(NR, PD)), Lk.lenn.app(sbH, BL.app(sbr, sbP)), Equal.trans(Nat, Nat.add(Pk.lenn(sbH), Pk.lenn(BL.app(sbr, sbP))), Nat.add(412n, Pk.lenn(BL.app(sbr, sbP))), Nat.add(412n, Nat.add(NR, PD)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(sbr, sbP))), Pk.lenn(sbH), 412n, eLH), Equal.cong(Nat, Nat, z => Nat.add(412n, z), Pk.lenn(BL.app(sbr, sbP)), Nat.add(NR, PD), eR2)))
  +eY4 = Equal.trans(Nat, Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(Pk.lenn(sbF), Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(512n, Nat.add(NR, PD)), Lk.lenn.app(sbF, BL.app(sbH, BL.app(sbr, sbP))), Equal.trans(Nat, Nat.add(Pk.lenn(sbF), Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(100n, Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(512n, Nat.add(NR, PD)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(sbH, BL.app(sbr, sbP)))), Pk.lenn(sbF), 100n, eLF), Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(BL.app(sbH, BL.app(sbr, sbP))), Nat.add(412n, Nat.add(NR, PD)), eR3)))
  +P3 = Nat.add(Nat.add(Nat.add(L, 512n), NR), PD)
  +eAS = Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.add(NR, PD))), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), P3, Equal.sym(Nat, Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Nat.add(L, Nat.add(512n, Nat.add(NR, PD))), Arr.C4.Nat.add_assoc(L, 512n, Nat.add(NR, PD))), Equal.sym(Nat, P3, Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD)))
  +eP3 = Equal.trans(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), Nat.add(L, Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, Lk.lenn.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), Equal.trans(Nat, Nat.add(L, Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), Nat.add(L, Nat.add(512n, Nat.add(NR, PD))), P3, Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), Nat.add(512n, Nat.add(NR, PD)), eY4), eAS))
  +eP2 = Equal.trans(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), Nat.add(L, Pk.lenn(BL.app(sbF, sbH))), Nat.add(L, 512n), Lk.lenn.app(pre, BL.app(sbF, sbH)), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.app(sbF, sbH)), 512n, Equal.trans(Nat, Pk.lenn(BL.app(sbF, sbH)), Nat.add(Pk.lenn(sbF), Pk.lenn(sbH)), 512n, Lk.lenn.app(sbF, sbH), Equal.trans(Nat, Nat.add(Pk.lenn(sbF), Pk.lenn(sbH)), Nat.add(100n, Pk.lenn(sbH)), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(sbH)), Pk.lenn(sbF), 100n, eLF), Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(sbH), 412n, eLH)))))
  +hfull = Arr.BP.lt.trans(Nat.add(P3, 512n), 1n+Pk.lenn(xs), Lk.Bd(d), hM, hN)
  +b3 = Arr.V.Lt.mono(P3, 512n, Lk.Bd(d), hfull)
  +b2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, Lk.Bd(d), b3)
  +b1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, Lk.Bd(d), b2)
  +m3 = Arr.V.Lt.mono(P3, 512n, 1n+Pk.lenn(xs), hM)
  +m2 = Arr.V.Lt.mono(Nat.add(Nat.add(L, 512n), NR), PD, 1n+Pk.lenn(xs), m3)
  +hM1 = Arr.V.Lt.mono(Nat.add(L, 512n), NR, 1n+Pk.lenn(xs), m2)
  +e512 = Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, b1)
  +e2 = Lk.uadd(d, h2, (off + 512 : U32), nr, Nat.add(L, 512n), NR, e512, {==}, b2)
  +eNx = Lk.uadd(d, h2, (off + 512 + nr : U32), Ustar.pad32(nr), Nat.add(Nat.add(L, 512n), NR), PD, e2, {==}, b3)
  +hoff3 = Equal.trans(Nat, U32.to_nat((off + 512 + nr + Ustar.pad32(nr) : U32)), P3, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), eNx, Equal.sym(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, eP3))
  +Q3 = Nat.add(Nat.add(Q, 128n), Pk.q4(Nat.add(NR, PD)))
  +eQa = Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(Nat.double(Nat.double(Q)), 512n), Nat.add(L, 512n), Nt.DDA(Q, 128n), Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.double(Nat.double(Q)), L, hQ))
  +eQ3 = Equal.trans(Nat, Nat.double(Nat.double(Q3)), Nat.add(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Nt.DDA(Nat.add(Q, 128n), Pk.q4(Nat.add(NR, PD))),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.add(Nat.add(L, 512n), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD))))), Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(L, 512n), eQa), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, 512n), z), Nat.double(Nat.double(Pk.q4(Nat.add(NR, PD)))), Nat.add(NR, PD), T5.PADq(nr))))
  +hQ3 = Equal.trans(Nat, Nat.double(Nat.double(Q3)), P3, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), Equal.trans(Nat, Nat.double(Nat.double(Q3)), Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), P3, eQ3, Equal.sym(Nat, P3, Nat.add(Nat.add(L, 512n), Nat.add(NR, PD)), Arr.C4.Nat.add_assoc(Nat.add(L, 512n), NR, PD))), Equal.sym(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, eP3))
  +hM3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), 512n), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(P3, 512n), 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 512n), 1n+Pk.lenn(xs)), Pk.lenn(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP))))), P3, eP3), hM)
  +hx3 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), BL.app(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3))), hxL, Equal.sym(List<&2, U32>, BL.app(BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3))), BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), HX.AS4(pre, sbF, sbH, sbr, sbP, BL.app(BL.str_bytes(F2), BL.app(BL.str_bytes(HT2), W3)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), BL.app(BL.app(pre, BL.app(sbF, sbH)), BL.app(sbr, REST2)), hxL, Equal.sym(List<&2, U32>, BL.app(BL.app(pre, BL.app(sbF, sbH)), BL.app(sbr, REST2)), BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, REST2)))), HX.AS2(pre, sbF, sbH, BL.app(sbr, REST2))))
  +hj = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(L, 512n), Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), e512, Equal.sym(Nat, Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), Nat.add(L, 512n), eP2))
  +hbr = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), String.length(r)), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(Nat.add(L, 512n), NR), 1n+Pk.lenn(xs)), True{}, Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), String.length(r)), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(Nat.add(L, 512n), String.length(r)), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(Nat.add(L, 512n), NR), 1n+Pk.lenn(xs)), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, String.length(r)), 1n+Pk.lenn(xs)), Pk.lenn(BL.app(pre, BL.app(sbF, sbH))), Nat.add(L, 512n), eP2), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(L, 512n), z), 1n+Pk.lenn(xs)), String.length(r), NR, Equal.sym(Nat, NR, String.length(r), hk))), m2)
  +eA = HDRM.t(120, d, hd, h2, xs, t, ht, hw, pre, "PaxHeader", Ustar.size_field(U64.from_u32(nr)), HS.SFOK(U64.from_u32(nr)), BL.app(sbr, REST2), hxL, off, hoff, Q, hQ, n, hn, hN, {==}, hM1, {==})
  +eC = RDS(d, hd, h2, xs, t, ht, hw, BL.app(pre, BL.app(sbF, sbH)), r, REST2, hx2, (off + 512 : U32), hj, nr, hk, Hd.RCOK(name, size, hc), hbr)
  +eE = HDRM(d, hd, h2, xs, t, ht, hw, BL.app(pre, BL.app(sbF, BL.app(sbH, BL.app(sbr, sbP)))), nm, Ustar.size_field(size), HS.SFOK(size), W3, hx3, (off + 512 + nr + Ustar.pad32(nr) : U32), hoff3, Q3, hQ3, n, hn, hN, hok, hM3)
  +hNR = Equal.trans(Bool, Nat.is_lt(NR, 1n+U32.to_nat(n)), Nat.is_lt(NR, 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(NR, 1n+z), U32.to_nat(n), Pk.lenn(xs), hn), Nt.lt.addr(Nat.add(L, 512n), NR, 1n+Pk.lenn(xs), m2))
  Equal.trans(Ustar.Hdr, Ustar.hx_go(Ustar.header_at(Arr.AR.toArr(t), off, n), n), Ustar.hx_go(Ustar.Hdr{Arr.AR.toArr(t), "PaxHeader", HS.ZS(Ustar.size_field(U64.from_u32(nr))), U32.and(120, 255), off, False{}}, n), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}}))), Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_go(h, n), Ustar.header_at(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), "PaxHeader", HS.ZS(Ustar.size_field(U64.from_u32(nr))), U32.and(120, 255), off, False{}}, eA), Equal.trans(Ustar.Hdr, Ustar.hx_go(Ustar.Hdr{Arr.AR.toArr(t), "PaxHeader", HS.ZS(Ustar.size_field(U64.from_u32(nr))), U32.and(120, 255), off, False{}}, n), Ustar.hx_go(Ustar.Hdr{Arr.AR.toArr(t), "PaxHeader", U64.from_u32(nr), U32.and(120, 255), off, False{}}, n), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}}))), Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.hx_go(Ustar.Hdr{Arr.AR.toArr(t), "PaxHeader", z, U32.and(120, 255), off, False{}}, n), HS.ZS(Ustar.size_field(U64.from_u32(nr))), U64.from_u32(nr), RX.ZSs(U64.from_u32(nr), {==})), Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_post(off, h), Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(U64.le(U64.from_u32(nr), U64.from_u32(n)), U64.clamp(U64.from_u32(nr), n), 0)), Ustar.hx_next(off, U64.clamp(U64.from_u32(nr), n)), n), Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}})), Equal.trans(Ustar.Hdr, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(U64.le(U64.from_u32(nr), U64.from_u32(n)), U64.clamp(U64.from_u32(nr), n), 0)), Ustar.hx_next(off, U64.clamp(U64.from_u32(nr), n)), n), Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(U64.le(U64.from_u32(nr), U64.from_u32(n)), nr, 0)), (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}})), Equal.cong(U32, Ustar.Hdr, c => Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(U64.le(U64.from_u32(nr), U64.from_u32(n)), c, 0)), Ustar.hx_next(off, c), n), U64.clamp(U64.from_u32(nr), n), nr, SZ.MINU(nr, n, hNR)), Equal.trans(Ustar.Hdr, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(U64.le(U64.from_u32(nr), U64.from_u32(n)), nr, 0)), (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), nr), (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}})), Equal.cong(Bool, Ustar.Hdr, b => Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), Ustar.pick(b, nr, 0)), (off + 512 + nr + Ustar.pad32(nr) : U32), n), U64.le(U64.from_u32(nr), U64.from_u32(n)), True{}, HX.ULE(nr, n, NR, Pk.lenn(xs), {==}, hn, Nt.lt.addr(Nat.add(L, 512n), NR, 1n+Pk.lenn(xs), m2))), Equal.trans(Ustar.Hdr, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), nr), (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.hx_name((Arr.AR.toArr(t), r), (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}})), Equal.cong(Array<U32> & String, Ustar.Hdr, p => Ustar.hx_name(p, (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.bytes_str(Arr.AR.toArr(t), (off + 512 : U32), nr), (Arr.AR.toArr(t), r), eC), Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), h)), Ustar.header_at(Arr.AR.toArr(t), (off + 512 + nr + Ustar.pad32(nr) : U32), n), Ustar.Hdr{Arr.AR.toArr(t), nm, HS.ZS(Ustar.size_field(size)), 48, (off + 512 + nr + Ustar.pad32(nr) : U32), False{}}, eE)))))))

def RDHw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +name: String, +size: U64.U64, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hX: {Ustar.needs_x(name, size) == False{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}:
  +hp = Hd.NXP(name, size, hX)
  +hz = ORR(Ustar.needs_pax(name), Ustar.big_size(size), hX)
  +hs = Hd.NPS(name, hc, hb, hp)
  +hln = T1.name.len(name, hs)
  +Hb = BL.str_bytes(Ustar.header(name, size))
  +F = Ustar.field(100, name)
  +sF = BL.str_bytes(F)
  +sH = BL.str_bytes(HS.HT(F, Ustar.size_field(size)))
  +eh0 = Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Ustar.entry_if(z, name, size)), Ustar.needs_x(name, size), False{}, hX)
  +eH = Equal.trans(List<&2, U32>, Hb, BL.str_bytes(String.append(F, HS.HT(F, Ustar.size_field(size)))), BL.app(sF, sH), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.header(name, size), String.append(F, HS.HT(F, Ustar.size_field(size))), HS.HEQ(name, size, hln)), Lk.sb.app(F, HS.HT(F, Ustar.size_field(size))))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)), BL.app(pre, BL.app(Hb, rest)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, BL.app(l, rest)), BL.str_bytes(Ustar.entry_head(name, size)), Hb, eh0))
  +hxH = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(Hb, rest)), BL.app(pre, BL.app(sF, BL.app(sH, rest))), hx2,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(Hb, rest), BL.app(sF, BL.app(sH, rest)),
      Equal.trans(List<&2, U32>, BL.app(Hb, rest), BL.app(BL.app(sF, sH), rest), BL.app(sF, BL.app(sH, rest)), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, rest), Hb, BL.app(sF, sH), eH), Lk.app.assoc(sF, sH, rest))))
  +P = Pk.lenn(pre)
  +X : Nat = 1n+Pk.lenn(xs)
  +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 512n), X), Nat.is_lt(Nat.add(P, Pk.lenn(Hb)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, z), X), 512n, Pk.lenn(Hb), Equal.sym(Nat, Pk.lenn(Hb), 512n, HS.LHB(name, size, hln))), Hd.HEND(pre, Hb, rest, xs, hx2))
  +eo = Equal.trans(U32, (off + Ustar.entry_len(name, size) - 512 : U32), (off + 512 - 512 : U32), off, Equal.cong(Bool, U32, b => (off + Ustar.entry_len_if(b, name, size) - 512 : U32), Ustar.needs_x(name, size), False{}, hX), OFFN(d, h2, off, P, hoff, WB.XB(d, xs, hN, Nat.add(P, 512n), hM)))
  Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), name, HS.ZS(Ustar.size_field(size)), 48, off, False{}}, Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, HXN(d, hd, h2, xs, t, ht, hN, pre, name, Ustar.size_field(size), HS.SFOK(size), rest, hxH, off, hoff, q, hq, n, hn, hN, hs, hM), Equal.trans(Ustar.Hdr, Ustar.Hdr{Arr.AR.toArr(t), name, HS.ZS(Ustar.size_field(size)), 48, off, False{}}, Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, off, False{}}, Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.Hdr{Arr.AR.toArr(t), name, z, 48, off, False{}}, HS.ZS(Ustar.size_field(size)), size, RX.ZSs(size, hz)), Equal.cong(U32, Ustar.Hdr, o => Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, o, False{}}, off, (off + Ustar.entry_len(name, size) - 512 : U32), Equal.sym(U32, (off + Ustar.entry_len(name, size) - 512 : U32), off, eo))))

def RDXw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +name: String, +size: U64.U64, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hX: {Ustar.needs_x(name, size) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}))) : Ustar.Hdr}:
  +EH = BL.str_bytes(Ustar.entry_head(name, size))
  +P = Pk.lenn(pre)
  +X : Nat = 1n+Pk.lenn(xs)
  +r = Ustar.pax_recs(name, size)
  +nr = Ustar.slen(r, 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +P4 = Nat.add(Nat.add(Nat.add(Nat.add(P, 512n), NR), PD), 512n)
  +E = U32.to_nat(Ustar.entry_len(name, size))
  +eE = Equal.trans(Nat, E, U32.to_nat(Ustar.entry_len_if(True{}, name, size)), Nat.add(Nat.add(1024n, NR), PD), Equal.cong(Bool, Nat, z => U32.to_nat(Ustar.entry_len_if(z, name, size)), Ustar.needs_x(name, size), True{}, hX), Hd.EVs(name, size, hb))
  +e4 = Equal.trans(Nat, P4, Nat.add(P, Nat.add(Nat.add(1024n, NR), PD)), Nat.add(P, Pk.lenn(EH)), Hd.A4(P, NR, PD),
    Equal.cong(Nat, Nat, z => Nat.add(P, z), Nat.add(Nat.add(1024n, NR), PD), Pk.lenn(EH), Equal.trans(Nat, Nat.add(Nat.add(1024n, NR), PD), E, Pk.lenn(EH), Equal.sym(Nat, E, Nat.add(Nat.add(1024n, NR), PD), eE), Equal.sym(Nat, Pk.lenn(EH), E, Hd.EHL(name, size, hc, hb)))))
  +hM2 = Equal.trans(Bool, Nat.is_lt(P4, X), Nat.is_lt(Nat.add(P, Pk.lenn(EH)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, X), P4, Nat.add(P, Pk.lenn(EH)), e4), Hd.HEND(pre, EH, rest, xs, hx))
  +O = (off + 512 + nr + Ustar.pad32(nr) : U32)
  +OE = (off + Ustar.entry_len(name, size) - 512 : U32)
  +eo = Equal.trans(U32, OE, (off + (1024 + nr + Ustar.pad32(nr) : U32) - 512 : U32), O, Equal.cong(Bool, U32, b => (off + Ustar.entry_len_if(b, name, size) - 512 : U32), Ustar.needs_x(name, size), True{}, hX), OFFXs(d, h2, off, name, size, P, hoff, hb, WB.XB(d, xs, hN, P4, hM2)))
  Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), off, n), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}}))), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, OE, False{}}))),
    HDRXs(d, hd, h2, xs, t, ht, hN, pre, name, size, rest, hx, off, hoff, q, hq, n, hn, hN, hc, hb, hX, hM2),
    Equal.cong(U32, Ustar.Hdr, o => Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(r), r, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(r), r, SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, o, False{}}))), O, OE, Equal.sym(U32, OE, O, eo)))

def RH.c(np: Bool, nb: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +name: String, +size: U64.U64, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == np : Bool}, +hz: {Ustar.big_size(size) == nb : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}:
  match np, nb:
    case False{}, False{}:
      RDHw(d, hd, h2, xs, t, ht, pre, name, size, rest, hx, off, hoff, q, hq, n, hn, hN, hc, hb, Equal.trans(Bool, Ustar.needs_x(name, size), Bool.or(False{}, Ustar.big_size(size)), False{}, Equal.cong(Bool, Bool, b => Bool.or(b, Ustar.big_size(size)), Ustar.needs_pax(name), False{}, hp), Equal.cong(Bool, Bool, c => Bool.or(False{}, c), Ustar.big_size(size), False{}, hz)))
    case True{}, False{}:
      Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), off, n), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}))), Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, RDXw(d, hd, h2, xs, t, ht, pre, name, size, rest, hx, off, hoff, q, hq, n, hn, hN, hc, hb, Equal.trans(Bool, Ustar.needs_x(name, size), Bool.or(True{}, Ustar.big_size(size)), True{}, Equal.cong(Bool, Bool, b => Bool.or(b, Ustar.big_size(size)), Ustar.needs_pax(name), True{}, hp), Equal.cong(Bool, Bool, c => Bool.or(True{}, c), Ustar.big_size(size), False{}, hz))), Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_post(off, h), Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}})), Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, RX.FIN.TF(Arr.AR.toArr(t), name, size, (off + Ustar.entry_len(name, size) - 512 : U32), hc, hb, hp, hz)))
    case True{}, True{}:
      Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), off, n), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}))), Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, RDXw(d, hd, h2, xs, t, ht, pre, name, size, rest, hx, off, hoff, q, hq, n, hn, hN, hc, hb, Equal.trans(Bool, Ustar.needs_x(name, size), Bool.or(True{}, Ustar.big_size(size)), True{}, Equal.cong(Bool, Bool, b => Bool.or(b, Ustar.big_size(size)), Ustar.needs_pax(name), True{}, hp), Equal.cong(Bool, Bool, c => Bool.or(True{}, c), Ustar.big_size(size), True{}, hz))), Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_post(off, h), Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}})), Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, RX.FIN.TT(Arr.AR.toArr(t), name, size, (off + Ustar.entry_len(name, size) - 512 : U32), hc, hb, hp, hz)))
    case False{}, True{}:
      Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(t), off, n), Ustar.hx_post(off, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}))), Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, RDXw(d, hd, h2, xs, t, ht, pre, name, size, rest, hx, off, hoff, q, hq, n, hn, hN, hc, hb, Equal.trans(Bool, Ustar.needs_x(name, size), Bool.or(False{}, Ustar.big_size(size)), True{}, Equal.cong(Bool, Bool, b => Bool.or(b, Ustar.big_size(size)), Ustar.needs_pax(name), False{}, hp), Equal.cong(Bool, Bool, c => Bool.or(False{}, c), Ustar.big_size(size), True{}, hz))), Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_post(off, h), Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{Arr.AR.toArr(t), Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}})), Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}}, RX.FIN.FT(Arr.AR.toArr(t), name, size, (off + Ustar.entry_len(name, size) - 512 : U32), hc, hb, hp, hz)))

def RH.t(+t: Arr.D.BT, +n: U32, +pre: List<&2, U32>, +name: String, +size: U64.U64, +rest: List<&2, U32>, +hx: {BL.unpack(Arr.AR.toArr(t), n) == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(Arr.AR.toArr(t), n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}:
  +N = U32.to_nat(n)
  +xs = WB.WL(t, N, 0n)
  +U = BL.unpack(Arr.AR.toArr(t), n)
  +eU = WB.UNW(t, n)
  +hxs = Equal.trans(List<&2, U32>, xs, U, BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)), Equal.sym(List<&2, U32>, U, xs, eU), hx)
  +bigx = Equal.trans(Bool, BL.large(xs), BL.large(U), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), xs, U, Equal.sym(List<&2, U32>, U, xs, eU)), big)
  +eL = WB.WL.len(t, N, 0n)
  +ht = Equal.cong(Nat, List<&2, U32>, z => WB.WL(t, z, 0n), Pk.lenn(xs), N, eL)
  RH.c(Ustar.needs_pax(name), Ustar.big_size(size), Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), Lk.OUT.e(xs, bigx), Lk.OUT.e2(xs, bigx), xs, t, ht, pre, name, size, rest, hxs, off, hoff, q, hq, n, Equal.sym(Nat, Pk.lenn(xs), N, eL), Lk.OUT.room(xs, bigx), hc, hb, {==}, {==})

def RH.m(-arr: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == arr : Array<U32>}>, +n: U32, +pre: List<&2, U32>, +name: String, +size: U64.U64, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}:
  match r:
    case (+t, +e):
      +eu = Equal.cong(Array<U32>, List<&2, U32>, a => BL.unpack(a, n), Arr.AR.toArr(t), arr, e)
      +hx2 = Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)), eu, hx)
      +big2 = Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(t), n)), BL.large(BL.unpack(arr, n)), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), eu), big)
      %e : {Ustar.header_at_x(_, off, n) == Ustar.Hdr{_, name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}
      RH.t(t, n, pre, name, size, rest, hx2, big2, off, hoff, q, hq, hc, hb)

def READ_HEAD(arr: Array<U32>, +n: U32, +pre: List<&2, U32>, +name: String, +size: U64.U64, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}:
  RH.m(arr, WB.MIR(arr), n, pre, name, size, rest, hx, big, off, hoff, q, hq, hc, hb)


# The end
# -------

def RE.t(+t: Arr.D.BT, +n: U32, +pre: List<&2, U32>, +rest: List<&2, U32>, +hx: {BL.unpack(Arr.AR.toArr(t), n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(Arr.AR.toArr(t), n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  +N = U32.to_nat(n)
  +xs = WB.WL(t, N, 0n)
  +U = BL.unpack(Arr.AR.toArr(t), n)
  +eU = WB.UNW(t, n)
  +hxs = Equal.trans(List<&2, U32>, xs, U, BL.app(pre, BL.app(BL.zeros(512n), rest)), Equal.sym(List<&2, U32>, U, xs, eU), hx)
  +bigx = Equal.trans(Bool, BL.large(xs), BL.large(U), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), xs, U, Equal.sym(List<&2, U32>, U, xs, eU)), big)
  +eL = WB.WL.len(t, N, 0n)
  +ht = Equal.cong(Nat, List<&2, U32>, z => WB.WL(t, z, 0n), Pk.lenn(xs), N, eL)
  +hN = Lk.OUT.room(xs, bigx)
  Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_go(h, n), Ustar.header_at(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}},
    HDR0(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), Lk.OUT.e(xs, bigx), Lk.OUT.e2(xs, bigx), xs, t, ht, hN, pre, rest, hxs, off, hoff, q, hq, n, Equal.sym(Nat, Pk.lenn(xs), N, eL), hN))

def RE.m(-arr: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == arr : Array<U32>}>, +n: U32, +pre: List<&2, U32>, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  match r:
    case (+t, +e):
      +eu = Equal.cong(Array<U32>, List<&2, U32>, a => BL.unpack(a, n), Arr.AR.toArr(t), arr, e)
      +hx2 = Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), BL.app(pre, BL.app(BL.zeros(512n), rest)), eu, hx)
      +big2 = Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(t), n)), BL.large(BL.unpack(arr, n)), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), eu), big)
      %e : {Ustar.header_at_x(_, off, n) == Ustar.Hdr{_, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
      RE.t(t, n, pre, rest, hx2, big2, off, hoff, q, hq)

def READ_END(arr: Array<U32>, +n: U32, +pre: List<&2, U32>, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  RE.m(arr, WB.MIR(arr), n, pre, rest, hx, big, off, hoff, q, hq)
