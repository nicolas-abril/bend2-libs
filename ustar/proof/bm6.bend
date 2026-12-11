# The metadata members' archive, part 6 (proof/bm6): read_header and
# read_pax. A member anywhere in a list xs packed at a depth d with room
# (1 + |xs| < Bd(d), so up to 2^31 bytes: more than read_head's large
# bound): the packed array reads back as bytes(xs) (bm4's UPA), which is
# bytes(pre), the member's head (bytes: head_bytes) and bytes(rest), so
# read_head's core at a depth with room reads the sized header (RDM);
# with no 'x' header the head is one 512-byte block (NXF), so the
# member's own header is at off (RDHM); with one, at off + head_len -
# 512 (RDXM).
import Base
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./tar2.bend as T2
import ./wb.bend as WB
import ./bm1.bend as M1
import ./bm2.bend as M2
import ./bm3.bend as M3
import ./bm4.bend as M4
import ./bh2.bend as BH2
import ./bh5.bend as BH5
import ./bh16.bend as RH

# bytes keeps the length
def BLEN(xs: List<&2, U32>) -> {Pk.lenn(BL.bytes(xs)) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(BL.bytes(t)), Pk.lenn(t), BLEN(t))

# a member anywhere in a packed list with room: header_at_x reads its
# sized header's path, size and type flag
def RDM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +h: Hd.Mh, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.mbytes(h, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mh_okn(N, h, data) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T.mh_path(h), T.size_of(data), T.mh_kind(h), (off + Hd.head_len(T.sized(h, data)) - 512 : U32), False{}} : Ustar.Hdr}:
  +H = T.sized(h, data)
  +okH = M1.HOK(N, h, data, ok)
  +Hb = M2.HB(h, data)
  +D = BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))))
  +R = BL.app(D, rest)
  +bp = BL.bytes(pre)
  +bR = BL.bytes(R)
  +ys = BL.bytes(xs)
  +eHb = Lk.bytes.sb(Hd.head(H), BH5.HBYTES(H, N, eN, okH))
  +hx1 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, D), rest)), BL.app(pre, BL.app(Hb, R)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, D), rest), BL.app(Hb, R), Lk.app.assoc(Hb, D, rest)))
  +eHR = Equal.trans(List<&2, U32>, BL.bytes(BL.app(Hb, R)), BL.app(BL.bytes(Hb), bR), BL.app(Hb, bR), T2.bytes.app(Hb, R), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, bR), BL.bytes(Hb), Hb, eHb))
  +hy = Equal.trans(List<&2, U32>, ys, BL.bytes(BL.app(pre, BL.app(Hb, R))), BL.app(bp, BL.app(Hb, bR)), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.bytes(l), xs, BL.app(pre, BL.app(Hb, R)), hx1),
    Equal.trans(List<&2, U32>, BL.bytes(BL.app(pre, BL.app(Hb, R))), BL.app(bp, BL.bytes(BL.app(Hb, R))), BL.app(bp, BL.app(Hb, bR)), T2.bytes.app(pre, BL.app(Hb, R)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(bp, l), BL.bytes(BL.app(Hb, R)), BL.app(Hb, bR), eHR)))
  +eY = BLEN(xs)
  +eP = BLEN(pre)
  +hoff2 = Equal.trans(Nat, U32.to_nat(off), Pk.lenn(pre), Pk.lenn(bp), hoff, Equal.sym(Nat, Pk.lenn(bp), Pk.lenn(pre), eP))
  +hq2 = Equal.trans(Nat, Nat.double(Nat.double(q)), Pk.lenn(pre), Pk.lenn(bp), hq, Equal.sym(Nat, Pk.lenn(bp), Pk.lenn(pre), eP))
  +hn2 = Equal.trans(Nat, U32.to_nat(n), Pk.lenn(xs), Pk.lenn(ys), hn, Equal.sym(Nat, Pk.lenn(ys), Pk.lenn(xs), eY))
  +hN2 = Nt.lt.sub(1n+Pk.lenn(ys), 1n+Pk.lenn(xs), Lk.Bd(d), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(ys), Pk.lenn(xs), eY), room)
  +hl = Nt.lt.sub(Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.Bd(d), Lk.ro.len0(xs), Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), room))
  +P = Pk.packr(d, Lk.rev_onto(xs, []))
  +eU = M4.UPA(d, hd, xs, hl, n, hn)
  +ht = Equal.trans(List<&2, U32>, WB.WL(P, Pk.lenn(ys), 0n), WB.WL(P, U32.to_nat(n), 0n), ys, Equal.cong(Nat, List<&2, U32>, z => WB.WL(P, z, 0n), Pk.lenn(ys), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(ys), hn2)),
    Equal.trans(List<&2, U32>, WB.WL(P, U32.to_nat(n), 0n), BL.unpack(Arr.AR.toArr(P), n), ys, Equal.sym(List<&2, U32>, BL.unpack(Arr.AR.toArr(P), n), WB.WL(P, U32.to_nat(n), 0n), WB.UNW(P, n)), eU))
  +o = (off + Hd.head_len(H) - 512 : U32)
  Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(P), off, n), Ustar.Hdr{Arr.AR.toArr(P), T.mh_path(H), T.mh_size(H), T.mh_kind(H), o, False{}}, Ustar.Hdr{Arr.AR.toArr(P), T.mh_path(h), T.size_of(data), T.mh_kind(h), o, False{}},
    RH.RHC(d, hd, h2, ys, P, ht, hN2, bp, H, bR, hy, off, hoff2, q, hq2, n, hn2, N, eN, okH), M4.SZD(h, data, Arr.AR.toArr(P), o))

# no 'x' header: the head is one block
def NXb(b: Bool, +w: U32, +hp: {Bool.not(b) == False{} : Bool}) -> {Hd.pick(b, 512, w) == 512 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.tf({Hd.pick(False{}, 512, w) == 512 : U32}, hp)

def NXF(+H: Hd.Mh, +hp: {T.needs_x(H) == False{} : Bool}) -> {Hd.head_len(H) == 512 : U32}:
  +n = Ustar.slen(Hd.recs(H), 0)
  NXb(U32.is_eq(n, 0), (1024 + n + Ustar.pad32(n) : U32), hp)

# the offset back at off (as the old wh's OFFN)
def OFN(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +off: U32, +L: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {(off + 512 - 512 : U32) == off : U32}:
  +e = M3.SUB512((off + 512 : U32), L, Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB))
  Equal.trans(U32, (off + 512 - 512 : U32), U32.from_nat(L), off, Equal.sym(U32, U32.from_nat(L), (off + 512 - 512 : U32), Nt.hfl((off + 512 - 512 : U32), L, e)), Nt.hfl(off, L, hoff))

# read_header's statement
def RDHM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +h: Hd.Mh, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.mbytes(h, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mh_okn(N, h, data) == True{} : Bool}, +hp: {T.needs_x(T.sized(h, data)) == False{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T.mh_path(h), T.size_of(data), T.mh_kind(h), off, False{}} : Ustar.Hdr}:
  +H = T.sized(h, data)
  +okH = M1.HOK(N, h, data, ok)
  +Hb = M2.HB(h, data)
  +D = BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))))
  +R = BL.app(D, rest)
  +L = Pk.lenn(pre)
  +B = Lk.Bd(d)
  +eh = NXF(H, hp)
  +eK = M3.HBL(H, BH2.HLEN(H, N, eN, okH))
  +e512 = Equal.trans(Nat, 512n, U32.to_nat(Hd.head_len(H)), Pk.lenn(Hb), Equal.cong(U32, Nat, w => U32.to_nat(w), 512, Hd.head_len(H), Equal.sym(U32, Hd.head_len(H), 512, eh)), eK)
  +pre2 = BL.app(pre, Hb)
  +hxP = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, D), rest)), BL.app(pre2, R), hx,
    Equal.trans(List<&2, U32>, BL.app(pre, BL.app(BL.app(Hb, D), rest)), BL.app(pre, BL.app(Hb, R)), BL.app(pre2, R), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, D), rest), BL.app(Hb, R), Lk.app.assoc(Hb, D, rest)), Equal.sym(List<&2, U32>, BL.app(pre2, R), BL.app(pre, BL.app(Hb, R)), Lk.app.assoc(pre, Hb, R))))
  +hp2 = Nt.pref.lt(Pk.lenn(xs), Pk.lenn(pre2), Pk.lenn(R), B, Lk.lenx(xs, pre2, R, hxP), room)
  +hB0 = Nt.lt.sub(Nat.add(L, Pk.lenn(Hb)), Pk.lenn(pre2), B, Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, Pk.lenn(Hb)), Lk.lenn.app(pre, Hb)), hp2)
  +hB = Nt.lt.sub(Nat.add(L, 512n), Nat.add(L, Pk.lenn(Hb)), B, Equal.cong(Nat, Nat, z => Nat.add(L, z), 512n, Pk.lenn(Hb), e512), hB0)
  +o = (off + Hd.head_len(H) - 512 : U32)
  +eo = Equal.trans(U32, o, (off + 512 - 512 : U32), off, Equal.cong(U32, U32, w => (off + w - 512 : U32), Hd.head_len(H), 512, eh), OFN(d, h2, off, L, hoff, hB))
  Equal.trans(Ustar.Hdr, Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T.mh_path(h), T.size_of(data), T.mh_kind(h), o, False{}}, Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T.mh_path(h), T.size_of(data), T.mh_kind(h), off, False{}},
    RDM(d, hd, h2, xs, pre, h, data, rest, hx, off, hoff, q, hq, n, hn, room, N, eN, ok),
    Equal.cong(U32, Ustar.Hdr, w => Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T.mh_path(h), T.size_of(data), T.mh_kind(h), w, False{}}, o, off, eo))

# read_pax's statement
def RDXM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +h: Hd.Mh, +data: List<&2, U32>, +rest: List<&2, U32>,
    +hx: {xs == BL.app(pre, BL.app(T.mbytes(h, data), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mh_okn(N, h, data) == True{} : Bool}, -hp: {T.needs_x(T.sized(h, data)) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T.mh_path(h), T.size_of(data), T.mh_kind(h), (off + Hd.head_len(T.sized(h, data)) - 512 : U32), False{}} : Ustar.Hdr}:
  RDM(d, hd, h2, xs, pre, h, data, rest, hx, off, hoff, q, hq, n, hn, room, N, eN, ok)
