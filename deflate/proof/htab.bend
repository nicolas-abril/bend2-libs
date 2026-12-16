# Huffman layer, the decoder's build: offs_loop (offsets), place_loop (the
# symbols in canonical order) and huf_build, against spec.bend's codes.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D

# Offsets
# -------

# offs_loop's tree: offs[1 + L] = o + cnt[L], the sum carried on
def ofm(+m: Nat, +L: Nat, +o: U32, +C: Arr.D.BT, +O: Arr.D.BT) -> Arr.D.BT:
  match m:
    case 0n:
      O
    case 1n+(+p):
      ofm(p, 1n+L, (o + Arr.AR.A.at(4n, C, L) : U32), C, Arr.AR.A.put(4n, O, 1n+L, (o + Arr.AR.A.at(4n, C, L) : U32)))

def ofo(+m: Nat, +L: Nat, +o: U32, +C: Arr.D.BT) -> U32:
  match m:
    case 0n:
      o
    case 1n+(+p):
      ofo(p, 1n+L, (o + Arr.AR.A.at(4n, C, L) : U32), C)

# lU after m increments
def incU(+m: Nat, +lU: U32) -> U32:
  match m:
    case 0n:
      lU
    case 1n+(+p):
      incU(p, (lU + 1 : U32))

def ofm.perf(+m: Nat, +L: Nat, +o: U32, +C: Arr.D.BT, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}) -> {Arr.AR.perf(4n, ofm(m, L, o, C, O)) == True{} : Bool}:
  match m:
    case 0n:
      hO
    case 1n+(+p):
      +oc = (o + Arr.AR.A.at(4n, C, L) : U32)
      ofm.perf(p, 1n+L, oc, C, Arr.AR.A.put(4n, O, 1n+L, oc), Arr.AR.perf.put(4n, O, 1n+L, oc, hO))

# m steps of offs_loop from L (writes at L + 1 .. L + m, all below 16)
def OFR(+m: Nat, +k: Nat, +L: Nat, +lU: U32, +hl: {U32.to_nat(lU) == L : Nat}, +hb: {Nat.is_lt(Nat.add(L, m), 16n) == True{} : Bool}, +o: U32, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}) -> {D.offs_loop(Nat.add(m, k), (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(O)}, o), lU) == D.offs_loop(k, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(ofm(m, L, o, C, O))}, ofo(m, L, o, C)), incU(m, lU)) : D.Of}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +h1l = E.lt16.l(L, p, hb)
      +hl16 = Arr.BP.lt.trans(L, 1n+L, 16n, H.lt.self0(L), h1l)
      +hlU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lU), Arr.AR.P2(4n)), Nat.is_lt(L, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(lU), L, hl), hl16)
      +l1 = K.inc(4n, {==}, lU, L, hl, hl16)
      +hl1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((lU + 1 : U32)), Arr.AR.P2(4n)), Nat.is_lt(1n+L, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat((lU + 1 : U32)), 1n+L, l1), h1l)
      +c = Arr.AR.A.at(4n, C, U32.to_nat(lU))
      +oc = (o + c : U32)
      +g1 = Arr.AR.get.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, lU, hlU)
      +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(O), O, {==}, hO, {==}, (lU + 1 : U32), oc, hl1)
      +ec = Equal.cong(Nat, U32, z => (o + Arr.AR.A.at(4n, C, z) : U32), U32.to_nat(lU), L, hl)
      +oc2 = (o + Arr.AR.A.at(4n, C, L) : U32)
      +O2 = Arr.AR.A.put(4n, O, 1n+L, oc2)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+L, p), 16n), Nat.is_lt(Nat.add(L, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(L, p), Nat.add(L, 1n+p), Equal.sym(Nat, Nat.add(L, 1n+p), 1n+Nat.add(L, p), Arr.C4.Nat.add_succ(L, p))), hb)
      +ih = OFR(p, k, 1n+L, (lU + 1 : U32), l1, hb2, oc2, C, hC, O2, Arr.AR.perf.put(4n, O, 1n+L, oc2, hO))
      +n = Nat.add(p, k)
      L0 : D.Of = D.offs_loop(n, D.offs_at(Array.get(U32, Arr.AR.toArr(C), lU), Arr.AR.toArr(O), lU, o), (lU + 1 : U32))
      L1 : D.Of = D.offs_loop(n, (D.Of{Arr.AR.toArr(C), Array.set(U32, Arr.AR.toArr(O), (lU + 1 : U32), oc)}, oc), (lU + 1 : U32))
      L2 : D.Of = D.offs_loop(n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, O, U32.to_nat((lU + 1 : U32)), oc))}, oc), (lU + 1 : U32))
      L3 : D.Of = D.offs_loop(n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, O, U32.to_nat((lU + 1 : U32)), oc2))}, oc2), (lU + 1 : U32))
      L4 : D.Of = D.offs_loop(n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(O2)}, oc2), (lU + 1 : U32))
      R : D.Of = D.offs_loop(k, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(ofm(p, 1n+L, oc2, C, O2))}, ofo(p, 1n+L, oc2, C)), incU(p, (lU + 1 : U32)))
      Equal.trans(D.Of, L0, L1, R, Equal.cong(Array<U32> & U32, D.Of, r => D.offs_loop(n, D.offs_at(r, Arr.AR.toArr(O), lU, o), (lU + 1 : U32)), Array.get(U32, Arr.AR.toArr(C), lU), (Arr.AR.toArr(C), c), g1),
        Equal.trans(D.Of, L1, L2, R, Equal.cong(Array<U32>, D.Of, a => D.offs_loop(n, (D.Of{Arr.AR.toArr(C), a}, oc), (lU + 1 : U32)), Array.set(U32, Arr.AR.toArr(O), (lU + 1 : U32), oc), Arr.AR.toArr(Arr.AR.A.put(4n, O, U32.to_nat((lU + 1 : U32)), oc)), s1),
          Equal.trans(D.Of, L2, L3, R, Equal.cong(U32, D.Of, w => D.offs_loop(n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, O, U32.to_nat((lU + 1 : U32)), w))}, w), (lU + 1 : U32)), oc, oc2, ec),
            Equal.trans(D.Of, L3, L4, R, Equal.cong(Nat, D.Of, z => D.offs_loop(n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(Arr.AR.A.put(4n, O, z, oc2))}, oc2), (lU + 1 : U32)), U32.to_nat((lU + 1 : U32)), 1n+L, l1), ih))))

# the last write, at 16, wraps to entry 0 of the 16-entry array
def set16(+t: Arr.D.BT, +h: {Arr.AR.perf(4n, t) == True{} : Bool}, +v: U32) -> {Array.set(U32, Arr.AR.toArr(t), (incU(14n, 1) + 1 : U32), v) == Arr.AR.toArr(Arr.AR.A.put(4n, t, 0n, v)) : Array<U32>}:
  +r = Arr.AR.set.ok(4n, Arr.AR.toArr(t), t, {==}, h, {==}, 0, v, {==})
  +sz = Arr.AR.size.perfect(4n, t, h)
  +a = Equal.cong(Array<U32> & U32, Array<U32>, x => Array.set.fin(U32, Array.swap.at(U32, (incU(14n, 1) + 1 : U32), v, x)), Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), Arr.AR.A.pow(4n)), sz)
  +b = Equal.cong(Array<U32> & U32, Array<U32>, x => Array.set.fin(U32, Array.swap.at(U32, 0, v, x)), Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), Arr.AR.A.pow(4n)), sz)
  Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), (incU(14n, 1) + 1 : U32), v), Array.set.fin(U32, Array.swap.at(U32, 0, v, (Arr.AR.toArr(t), Arr.AR.A.pow(4n)))), Arr.AR.toArr(Arr.AR.A.put(4n, t, 0n, v)), a,
    Equal.trans(Array<U32>, Array.set.fin(U32, Array.swap.at(U32, 0, v, (Arr.AR.toArr(t), Arr.AR.A.pow(4n)))), Array.set(U32, Arr.AR.toArr(t), 0, v), Arr.AR.toArr(Arr.AR.A.put(4n, t, 0n, v)), Equal.sym(Array<U32>, Array.set(U32, Arr.AR.toArr(t), 0, v), Array.set.fin(U32, Array.swap.at(U32, 0, v, (Arr.AR.toArr(t), Arr.AR.A.pow(4n)))), b), r))

# the offsets tree offs_loop builds from the counts C
def O14(+C: Arr.D.BT) -> Arr.D.BT:
  ofm(14n, 1n, 0, C, Pk.Zt(4n))

def OF(+C: Arr.D.BT) -> Arr.D.BT:
  Arr.AR.A.put(4n, O14(C), 0n, (ofo(14n, 1n, 0, C) + Arr.AR.A.at(4n, C, 15n) : U32))

def OFL(+C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}) -> {D.offs_loop(15n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(Pk.Zt(4n))}, 0), 1) == D.Of{Arr.AR.toArr(C), Arr.AR.toArr(OF(C))} : D.Of}:
  +r = OFR(14n, 1n, 1n, 1, {==}, {==}, 0, C, hC, Pk.Zt(4n), Pk.Zt.perf(4n))
  +u = incU(14n, 1)
  +o = ofo(14n, 1n, 0, C)
  +T = O14(C)
  +hT = ofm.perf(14n, 1n, 0, C, Pk.Zt(4n), Pk.Zt.perf(4n))
  +g1 = Arr.AR.get.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, u, {==})
  +v = (o + Arr.AR.A.at(4n, C, 15n) : U32)
  +s = set16(T, hT, v)
  L1 : D.Of = D.offs_loop(1n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(T)}, o), u)
  L2 : D.Of = D.offs_loop(0n, D.offs_at((Arr.AR.toArr(C), Arr.AR.A.at(4n, C, 15n)), Arr.AR.toArr(T), u, o), (u + 1 : U32))
  R : D.Of = D.Of{Arr.AR.toArr(C), Arr.AR.toArr(OF(C))}
  Equal.trans(D.Of, D.offs_loop(15n, (D.Of{Arr.AR.toArr(C), Arr.AR.toArr(Pk.Zt(4n))}, 0), 1), L1, R, r,
    Equal.trans(D.Of, L1, L2, R, Equal.cong(Array<U32> & U32, D.Of, x => D.offs_loop(0n, D.offs_at(x, Arr.AR.toArr(T), u, o), (u + 1 : U32)), Array.get(U32, Arr.AR.toArr(C), u), (Arr.AR.toArr(C), Arr.AR.A.at(4n, C, 15n)), g1),
      Equal.cong(Array<U32>, D.Of, a => D.Of{Arr.AR.toArr(C), a}, Array.set(U32, Arr.AR.toArr(T), (u + 1 : U32), v), Arr.AR.toArr(OF(C)), s)))

# The offsets' values
# -------------------

# o + cnt[1 + j] steps osc(1 + j) to osc(2 + j)
def ov.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +j: Nat, +h: {Nat.is_lt(1n+j, 16n) == True{} : Bool}, +o: U32, +ho: {U32.to_nat(o) == W.osc(l, 1n+j) : Nat}) -> {U32.to_nat((o + Arr.AR.A.at(4n, K.Cz(l), 1n+j) : U32)) == W.osc(l, 2n+j) : Nat}:
  +cc = Arr.AR.A.at(4n, K.Cz(l), 1n+j)
  +es = Equal.trans(Nat, Nat.add(U32.to_nat(o), U32.to_nat(cc)), Nat.add(W.osc(l, 1n+j), S.hcount(l, 1n+j)), W.osc(l, 2n+j),
    Equal.trans(Nat, Nat.add(U32.to_nat(o), U32.to_nat(cc)), Nat.add(W.osc(l, 1n+j), U32.to_nat(cc)), Nat.add(W.osc(l, 1n+j), S.hcount(l, 1n+j)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(cc)), U32.to_nat(o), W.osc(l, 1n+j), ho), Equal.cong(Nat, Nat, z => Nat.add(W.osc(l, 1n+j), z), U32.to_nat(cc), S.hcount(l, 1n+j), K.Cz.at(d0, hd0, l, hl, hn, 1n+j, h))),
    Equal.sym(Nat, W.osc(l, 2n+j), Nat.add(W.osc(l, 1n+j), S.hcount(l, 1n+j)), W.os.step(l, j)))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(o), U32.to_nat(cc)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(W.osc(l, 2n+j), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(o), U32.to_nat(cc)), W.osc(l, 2n+j), es), W.b32(d0, hd0, W.osc(l, 2n+j), S.lenl(l), W.os.le(l, 2n+j), hn))
  Equal.trans(Nat, U32.to_nat((o + cc : U32)), Nat.add(U32.to_nat(o), U32.to_nat(cc)), W.osc(l, 2n+j), Arr.BP.U.add(o, cc, hb), es)

# entries at or below L are left alone
def ofm.low(+m: Nat, +L: Nat, +o: U32, +C: Arr.D.BT, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(L, j) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(L, m), 16n) == True{} : Bool}, +hj16: {Nat.is_lt(j, 16n) == True{} : Bool}) -> {Arr.AR.A.at(4n, ofm(m, L, o, C, O), j) == Arr.AR.A.at(4n, O, j) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +oc = (o + Arr.AR.A.at(4n, C, L) : U32)
      +O2 = Arr.AR.A.put(4n, O, 1n+L, oc)
      +hjl = H.le.trans(j, L, 1n+L, hj, E.succ.no(L))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+L, p), 16n), Nat.is_lt(Nat.add(L, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(L, p), Nat.add(L, 1n+p), Equal.sym(Nat, Nat.add(L, 1n+p), 1n+Nat.add(L, p), Arr.C4.Nat.add_succ(L, p))), hb)
      +ih = ofm.low(p, 1n+L, oc, C, O2, Arr.AR.perf.put(4n, O, 1n+L, oc, hO), j, hjl, hb2, hj16)
      +jl = H.lt.le.trans(j, 1n+L, 1n+L, K.le.lt(j, L, E.le.of.nlt(L, j, hj)), H.lt.irr(1n+L))
      +ne = E.ne.lt(j, 1n+L, jl)
      Equal.trans(U32, Arr.AR.A.at(4n, ofm(p, 1n+L, oc, C, O2), j), Arr.AR.A.at(4n, O2, j), Arr.AR.A.at(4n, O, j), ih, Arr.AR.at.put.other(4n, O, 1n+L, j, oc, hO, E.lt16.l(L, p, hb), hj16, ne))

# entry j of the offsets, 1 + Lm < j <= 1 + Lm + m, is osc(j)
def ofm.hi(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +m: Nat, +Lm: Nat, +o: U32, +ho: {U32.to_nat(o) == W.osc(l, 1n+Lm) : Nat}, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +j: Nat, +hlj: {Nat.is_lt(1n+Lm, j) == True{} : Bool}, +hjm: {Nat.is_lt(j, 1n+Nat.add(1n+Lm, m)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(1n+Lm, m), 16n) == True{} : Bool}, +b: Bool, +eb: {Nat.is_eq(j, 2n+Lm) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, ofm(m, 1n+Lm, o, K.Cz(l), O), j)) == W.osc(l, j) : Nat}:
  match m b:
    case 0n b:
      +h0 = Equal.trans(Bool, Nat.is_lt(j, 2n+Lm), Nat.is_lt(j, 1n+Nat.add(1n+Lm, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, 1n+z), 1n+Lm, Nat.add(1n+Lm, 0n), Equal.sym(Nat, Nat.add(1n+Lm, 0n), 1n+Lm, Arr.C4.Nat.add_zero(1n+Lm))), hjm)
      Arr.C1.Bool.clash.tf({U32.to_nat(Arr.AR.A.at(4n, ofm(0n, 1n+Lm, o, K.Cz(l), O), j)) == W.osc(l, j) : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(j, 2n+Lm), False{}, Equal.sym(Bool, Nat.is_lt(j, 2n+Lm), True{}, h0), H.lt.le(1n+Lm, j, hlj)))
    case 1n+(+p) True{}:
      +C = K.Cz(l)
      +oc = (o + Arr.AR.A.at(4n, C, 1n+Lm) : U32)
      +O2 = Arr.AR.A.put(4n, O, 2n+Lm, oc)
      +ej = K.eqt(j, 2n+Lm, eb)
      +hl15 = Arr.V.Lt.mono(1n+Lm, p, 15n, K.lt.of.add(1n+Lm, p, 15n, hb))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(2n+Lm, p), 16n), Nat.is_lt(Nat.add(1n+Lm, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(1n+Lm, p), Nat.add(1n+Lm, 1n+p), Equal.sym(Nat, Nat.add(1n+Lm, 1n+p), 1n+Nat.add(1n+Lm, p), Arr.C4.Nat.add_succ(1n+Lm, p))), hb)
      +a = ofm.low(p, 2n+Lm, oc, C, O2, Arr.AR.perf.put(4n, O, 2n+Lm, oc, hO), 2n+Lm, H.lt.irr(2n+Lm), hb2, E.lt16.l(1n+Lm, p, hb))
      +s = Arr.AR.at.put.same(4n, O, 2n+Lm, oc, hO)
      +v = ov.ok(d0, hd0, l, hl, hn, Lm, Arr.BP.lt.trans(1n+Lm, 15n, 16n, hl15, {==}), o, ho)
      %Equal.sym(Nat, j, 2n+Lm, ej) : {U32.to_nat(Arr.AR.A.at(4n, ofm(1n+p, 1n+Lm, o, C, O), _)) == W.osc(l, _) : Nat}
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, ofm(p, 2n+Lm, oc, C, O2), 2n+Lm)), U32.to_nat(oc), W.osc(l, 2n+Lm), Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, ofm(p, 2n+Lm, oc, C, O2), 2n+Lm), oc, Equal.trans(U32, Arr.AR.A.at(4n, ofm(p, 2n+Lm, oc, C, O2), 2n+Lm), Arr.AR.A.at(4n, O2, 2n+Lm), oc, a, s)), v)
    case 1n+(+p) False{}:
      +C = K.Cz(l)
      +oc = (o + Arr.AR.A.at(4n, C, 1n+Lm) : U32)
      +O2 = Arr.AR.A.put(4n, O, 2n+Lm, oc)
      +hl15 = Arr.V.Lt.mono(1n+Lm, p, 15n, K.lt.of.add(1n+Lm, p, 15n, hb))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(2n+Lm, p), 16n), Nat.is_lt(Nat.add(1n+Lm, 1n+p), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Nat.add(1n+Lm, p), Nat.add(1n+Lm, 1n+p), Equal.sym(Nat, Nat.add(1n+Lm, 1n+p), 1n+Nat.add(1n+Lm, p), Arr.C4.Nat.add_succ(1n+Lm, p))), hb)
      +hjm2 = Equal.trans(Bool, Nat.is_lt(j, 1n+Nat.add(2n+Lm, p)), Nat.is_lt(j, 1n+Nat.add(1n+Lm, 1n+p)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, 1n+z), 1n+Nat.add(1n+Lm, p), Nat.add(1n+Lm, 1n+p), Equal.sym(Nat, Nat.add(1n+Lm, 1n+p), 1n+Nat.add(1n+Lm, p), Arr.C4.Nat.add_succ(1n+Lm, p))), hjm)
      +v = ov.ok(d0, hd0, l, hl, hn, Lm, Arr.BP.lt.trans(1n+Lm, 15n, 16n, hl15, {==}), o, ho)
      ofm.hi(d0, hd0, l, hl, hn, p, 1n+Lm, oc, v, O2, Arr.AR.perf.put(4n, O, 2n+Lm, oc, hO), j, E.lt.ne.succ(1n+Lm, j, hlj, eb), hjm2, hb2, Nat.is_eq(j, 3n+Lm), {==})

def O14.perf(+C: Arr.D.BT) -> {Arr.AR.perf(4n, O14(C)) == True{} : Bool}:
  ofm.perf(14n, 1n, 0, C, Pk.Zt(4n), Pk.Zt.perf(4n))

# entry 1 + xm of the first 14 steps' tree
def OFx(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +xm: Nat, +hx: {Nat.is_lt(1n+xm, 16n) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, O14(K.Cz(l)), 1n+xm)) == W.osc(l, 1n+xm) : Nat}:
  match xm:
    case 0n:
      +a = ofm.low(14n, 1n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n), 1n, H.lt.irr(1n), {==}, {==})
      +z = Pk.Zt.at(4n, 1n)
      +e = Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, O14(K.Cz(l)), 1n), 0, Equal.trans(U32, Arr.AR.A.at(4n, O14(K.Cz(l)), 1n), Arr.AR.A.at(4n, Pk.Zt(4n), 1n), 0, a, z))
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, O14(K.Cz(l)), 1n)), 0n, W.osc(l, 1n), e, Equal.sym(Nat, W.osc(l, 1n), 0n, W.os.one(l)))
    case 1n+(+q):
      ofm.hi(d0, hd0, l, hl, hn, 14n, 0n, 0, Equal.sym(Nat, W.osc(l, 1n), 0n, W.os.one(l)), Pk.Zt(4n), Pk.Zt.perf(4n), 2n+q, {==}, hx, {==}, Nat.is_eq(2n+q, 2n), {==})

# entry x (1 <= x < 16) of the offsets is osc(x): the live symbols shorter than x
def OF.at(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +x: Nat, +hx1: {Nat.is_lt(0n, x) == True{} : Bool}, +hx: {Nat.is_lt(x, 16n) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, OF(K.Cz(l)), x)) == W.osc(l, x) : Nat}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({U32.to_nat(Arr.AR.A.at(4n, OF(K.Cz(l)), 0n)) == W.osc(l, 0n) : Nat}, hx1)
    case 1n+(+xm):
      +C = K.Cz(l)
      +v = (ofo(14n, 1n, 0, C) + Arr.AR.A.at(4n, C, 15n) : U32)
      +e0 = Arr.AR.at.put.other(4n, O14(C), 0n, 1n+xm, v, O14.perf(C), {==}, hx, {==})
      +e1 = Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, OF(C), 1n+xm), Arr.AR.A.at(4n, O14(C), 1n+xm), e0)
      +e2 = OFx(d0, hd0, l, hl, hn, xm, hx)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, OF(C), 1n+xm)), U32.to_nat(Arr.AR.A.at(4n, O14(C), 1n+xm)), W.osc(l, 1n+xm), e1, e2)

# Order of the code positions
# ---------------------------

def le.addr(+x: Nat, +y: Nat) -> {Nat.is_lt(Nat.add(x, y), x) == False{} : Bool}:
  match x:
    case 0n:
      Arr.V.Lt.no0(y)
    case 1n+(+z):
      le.addr(z, y)

# osc(1 + m) <= osc(2 + m)
def os.succ(+l: List<&2, Nat>, +m: Nat) -> {Nat.is_lt(W.osc(l, 2n+m), W.osc(l, 1n+m)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(W.osc(l, 2n+m), W.osc(l, 1n+m)), Nat.is_lt(Nat.add(W.osc(l, 1n+m), S.hcnt(l, S.lenl(l), 1n+m)), W.osc(l, 1n+m)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, W.osc(l, 1n+m)), W.osc(l, 2n+m), Nat.add(W.osc(l, 1n+m), S.hcnt(l, S.lenl(l), 1n+m)), W.os.step(l, m)),
    le.addr(W.osc(l, 1n+m), S.hcnt(l, S.lenl(l), 1n+m)))

def os.mono0(+l: List<&2, Nat>, +am: Nat, +h: {Nat.is_lt(0n, am) == False{} : Bool}) -> {Nat.is_lt(W.osc(l, 1n), W.osc(l, 1n+am)) == False{} : Bool}:
  match am:
    case 0n:
      H.lt.irr(W.osc(l, 1n))
    case 1n+(+x):
      Arr.C1.Bool.clash.tf({Nat.is_lt(W.osc(l, 1n), W.osc(l, 2n+x)) == False{} : Bool}, h)

# osc(1 + am) <= osc(1 + bm) for am <= bm
def os.mono(+l: List<&2, Nat>, +am: Nat, +bm: Nat, +h: {Nat.is_lt(bm, am) == False{} : Bool}, b: Bool, +eb: {Nat.is_eq(am, bm) == b : Bool}) -> {Nat.is_lt(W.osc(l, 1n+bm), W.osc(l, 1n+am)) == False{} : Bool}:
  match bm b:
    case 0n b:
      os.mono0(l, am, h)
    case 1n+(+c) True{}:
      +ej = K.eqt(am, 1n+c, eb)
      Equal.trans(Bool, Nat.is_lt(W.osc(l, 2n+c), W.osc(l, 1n+am)), Nat.is_lt(W.osc(l, 2n+c), W.osc(l, 2n+c)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(W.osc(l, 2n+c), W.osc(l, 1n+z)), am, 1n+c, ej), H.lt.irr(W.osc(l, 2n+c)))
    case 1n+(+c) False{}:
      +lt = E.lt.of.le.ne(am, 1n+c, h, eb)
      +hc = Arr.BP.lt.succ.flip(am, c, lt)
      +ih = os.mono(l, am, c, hc, Nat.is_eq(am, c), {==})
      H.le.trans(W.osc(l, 1n+am), W.osc(l, 1n+c), W.osc(l, 2n+c), ih, os.succ(l, c))

# a code position of a shorter length lies below every longer length's
def OSL(+l: List<&2, Nat>, +a: Nat, +ma: Nat, +mb: Nat, +hab: {Nat.is_lt(ma, mb) == True{} : Bool}, +hal: {Nat.is_lt(a, S.lenl(l)) == True{} : Bool}, +ha: {S.nth(l, a) == 1n+ma : Nat}, +y: Nat) -> {Nat.is_lt(Nat.add(W.osc(l, 1n+ma), S.hcnt(l, a, 1n+ma)), Nat.add(W.osc(l, 1n+mb), y)) == True{} : Bool}:
  +X = Nat.add(W.osc(l, 1n+ma), S.hcnt(l, a, 1n+ma))
  +o1 = W.osc(l, 1n+ma)
  +hc = S.hcnt(l, S.lenl(l), 1n+ma)
  +r = H.rank.lt(l, a, ma, hal, ha)
  +x1 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(o1, hc)), Nat.is_lt(S.hcnt(l, a, 1n+ma), hc), True{}, Arr.V.Lt.sh(o1, S.hcnt(l, a, 1n+ma), hc), r)
  +x2 = Equal.trans(Bool, Nat.is_lt(X, W.osc(l, 2n+ma)), Nat.is_lt(X, Nat.add(o1, hc)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), W.osc(l, 2n+ma), Nat.add(o1, hc), W.os.step(l, ma)), x1)
  +mo = os.mono(l, 1n+ma, mb, H.lt.le(ma, mb, hab), Nat.is_eq(1n+ma, mb), {==})
  +le2 = H.le.trans(W.osc(l, 2n+ma), W.osc(l, 1n+mb), Nat.add(W.osc(l, 1n+mb), y), mo, le.addr(W.osc(l, 1n+mb), y))
  H.lt.le.trans(X, W.osc(l, 2n+ma), Nat.add(W.osc(l, 1n+mb), y), x2, le2)

# two live symbols s < j get distinct positions osc(L) + rank
def DIS(+l: List<&2, Nat>, +s: Nat, +j: Nat, +hsj: {Nat.is_lt(s, j) == True{} : Bool}, +hjl: {Nat.is_lt(j, S.lenl(l)) == True{} : Bool}, +Lm: Nat, +hL: {S.nth(l, s) == 1n+Lm : Nat}, +hm: Nat, +hJ: {S.nth(l, j) == 1n+hm : Nat}, b1: Bool, +e1: {Nat.is_eq(hm, Lm) == b1 : Bool}, b2: Bool, +e2: {Nat.is_lt(hm, Lm) == b2 : Bool}) -> {Nat.is_eq(Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm)), Nat.add(W.osc(l, 1n+hm), S.hcnt(l, j, 1n+hm))) == False{} : Bool}:
  match b1 b2:
    case True{} b2:
      +hsl = Arr.BP.lt.trans(s, j, S.lenl(l), hsj, hjl)
      +PS = Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm))
      +ehm = K.eqt(hm, Lm, e1)
      +L : Nat = 1n+Lm
      +PJ = Nat.add(W.osc(l, L), S.hcnt(l, j, L))
      +ea = H.hcnt.step(l, s, L, hsl)
      +eb = Equal.cong(Nat, Nat, z => Nat.add(S.hcnt(l, s, L), H.pk(Nat.is_eq(z, L))), S.nth(l, s), L, hL)
      +ec = Equal.cong(Bool, Nat, c => Nat.add(S.hcnt(l, s, L), H.pk(c)), Nat.is_eq(L, L), True{}, H.eqr(L))
      +e = Equal.trans(Nat, S.hcnt(l, 1n+s, L), Nat.add(S.hcnt(l, s, L), H.pk(Nat.is_eq(S.nth(l, s), L))), Nat.add(S.hcnt(l, s, L), 1n), ea,
        Equal.trans(Nat, Nat.add(S.hcnt(l, s, L), H.pk(Nat.is_eq(S.nth(l, s), L))), Nat.add(S.hcnt(l, s, L), H.pk(Nat.is_eq(L, L))), Nat.add(S.hcnt(l, s, L), 1n), eb, ec))
      +lt1 = Equal.trans(Bool, Nat.is_lt(S.hcnt(l, s, L), S.hcnt(l, 1n+s, L)), Nat.is_lt(S.hcnt(l, s, L), Nat.add(S.hcnt(l, s, L), 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.hcnt(l, s, L), z), S.hcnt(l, 1n+s, L), Nat.add(S.hcnt(l, s, L), 1n), e), H.lt.succ.add(S.hcnt(l, s, L), 0n))
      +mo = H.hcnt.mono(l, 1n+s, j, L, H.lt.le(s, j, hsj))
      +lt2 = H.lt.le.trans(S.hcnt(l, s, L), S.hcnt(l, 1n+s, L), S.hcnt(l, j, L), lt1, mo)
      +lt3 = Equal.trans(Bool, Nat.is_lt(PS, PJ), Nat.is_lt(S.hcnt(l, s, L), S.hcnt(l, j, L)), True{}, Arr.V.Lt.sh(W.osc(l, L), S.hcnt(l, s, L), S.hcnt(l, j, L)), lt2)
      %Equal.sym(Nat, hm, Lm, ehm) : {Nat.is_eq(PS, Nat.add(W.osc(l, 1n+_), S.hcnt(l, j, 1n+_))) == False{} : Bool}
      E.ne.lt(PS, PJ, lt3)
    case False{} True{}:
      +hsl = Arr.BP.lt.trans(s, j, S.lenl(l), hsj, hjl)
      +PS = Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm))
      +PJ = Nat.add(W.osc(l, 1n+hm), S.hcnt(l, j, 1n+hm))
      +lt = OSL(l, j, hm, Lm, e2, hjl, hJ, S.hcnt(l, s, 1n+Lm))
      Equal.trans(Bool, Nat.is_eq(PS, PJ), Nat.is_eq(PJ, PS), False{}, K.eq.comm(PS, PJ), E.ne.lt(PJ, PS, lt))
    case False{} False{}:
      +hsl = Arr.BP.lt.trans(s, j, S.lenl(l), hsj, hjl)
      +PS = Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm))
      +PJ = Nat.add(W.osc(l, 1n+hm), S.hcnt(l, j, 1n+hm))
      +ltm = E.lt.of.le.ne(Lm, hm, e2, Equal.trans(Bool, Nat.is_eq(Lm, hm), Nat.is_eq(hm, Lm), False{}, K.eq.comm(Lm, hm), e1))
      E.ne.lt(PS, PJ, OSL(l, s, Lm, hm, ltm, hsl, hL, S.hcnt(l, j, 1n+hm)))

# The offsets while placing
# -------------------------

# a == b as is_eq
def toEq(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, b), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, b), a, b, e), H.eqr(b))

# offs[x] = osc(x) + hcnt(l, i, x) for x = 1 .. k
def allx(+k: Nat, +NN: Arr.D.BT, +l: List<&2, Nat>, +i: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+q):
      Bool.and(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, i, 1n+q))), allx(q, NN, l, i))

def allx.at(+k: Nat, +NN: Arr.D.BT, +l: List<&2, Nat>, +i: Nat, +h: {allx(k, NN, l, i) == True{} : Bool}, +q: Nat, +hq: {Nat.is_lt(q, k) == True{} : Bool}, b: Bool, +eb: {Nat.is_eq(1n+q, k) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)) == Nat.add(W.osc(l, 1n+q), S.hcnt(l, i, 1n+q)) : Nat}:
  match k b:
    case 0n b:
      Arr.C1.Bool.clash.ft({U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)) == Nat.add(W.osc(l, 1n+q), S.hcnt(l, i, 1n+q)) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Arr.V.Lt.no0(q)), hq))
    case 1n+(+c) True{}:
      +eq = K.eqt(q, c, eb)
      +a = Arr.BP.and.l(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+c)), Nat.add(W.osc(l, 1n+c), S.hcnt(l, i, 1n+c))), allx(c, NN, l, i), h)
      +r = K.eqt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+c)), Nat.add(W.osc(l, 1n+c), S.hcnt(l, i, 1n+c)), a)
      %Equal.sym(Nat, q, c, eq) : {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+_)) == Nat.add(W.osc(l, 1n+_), S.hcnt(l, i, 1n+_)) : Nat}
      r
    case 1n+(+c) False{}:
      +lt = E.lt.of.le.ne(q, c, Arr.BP.lt.succ.flip(q, c, hq), eb)
      allx.at(c, NN, l, i, Arr.BP.and.r(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+c)), Nat.add(W.osc(l, 1n+c), S.hcnt(l, i, 1n+c))), allx(c, NN, l, i), h), q, lt, Nat.is_eq(1n+q, c), {==})

# placing symbol i keeps the offsets invariant, at i + 1
def allx.step(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 16n) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +h: {allx(k, NN, l, i) == True{} : Bool}) -> {allx(k, E.stN(NN, S.nth(l, i)), l, 1n+i) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      +X = Nat.add(W.osc(l, 1n+q), S.hcnt(l, S.lenl(l), 1n+q))
      +hB = Equal.trans(Bool, Nat.is_lt(X, Arr.AR.P2(d0)), Nat.is_lt(W.osc(l, 2n+q), Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d0)), X, W.osc(l, 2n+q), Equal.sym(Nat, W.osc(l, 2n+q), X, W.os.step(l, q))), Arr.BP.le.lt.trans(W.osc(l, 2n+q), S.lenl(l), Arr.AR.P2(d0), W.os.le(l, 2n+q), hn))
      +E0 = Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, i, 1n+q)))
      +hI = K.eqt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, i, 1n+q)), Arr.BP.and.l(E0, allx(q, NN, l, i), h))
      +c1 = E.CN1(d0, hd0, l, hl, q, hk, W.osc(l, 1n+q), hB, i, hil, NN, hN, hI)
      +ih = allx.step(d0, hd0, l, hl, hn, q, Arr.BP.lt.trans(q, 1n+q, 16n, H.lt.self0(q), hk), NN, hN, i, hil, Arr.BP.and.r(E0, allx(q, NN, l, i), h))
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, E.stN(NN, S.nth(l, i)), 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, 1n+i, 1n+q))), allx(q, E.stN(NN, S.nth(l, i)), l, 1n+i), toEq(U32.to_nat(Arr.AR.A.at(4n, E.stN(NN, S.nth(l, i)), 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, 1n+i, 1n+q)), c1), ih)

# offs_loop's offsets start the invariant
def allx.init(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 16n) == True{} : Bool}) -> {allx(k, OF(K.Cz(l)), l, 0n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      +O = OF(K.Cz(l))
      +e = OF.at(d0, hd0, l, hl, hn, 1n+q, {==}, hk)
      +ez = Equal.trans(Nat, Nat.add(W.osc(l, 1n+q), S.hcnt(l, 0n, 1n+q)), Nat.add(W.osc(l, 1n+q), 0n), W.osc(l, 1n+q), Equal.cong(Nat, Nat, z => Nat.add(W.osc(l, 1n+q), z), S.hcnt(l, 0n, 1n+q), 0n, H.hcnt.zero(l, 1n+q)), Arr.C4.Nat.add_zero(W.osc(l, 1n+q)))
      +e2 = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, O, 1n+q)), W.osc(l, 1n+q), Nat.add(W.osc(l, 1n+q), S.hcnt(l, 0n, 1n+q)), e, Equal.sym(Nat, Nat.add(W.osc(l, 1n+q), S.hcnt(l, 0n, 1n+q)), W.osc(l, 1n+q), ez))
      +ih = allx.init(d0, hd0, l, hl, hn, q, Arr.BP.lt.trans(q, 1n+q, 16n, H.lt.self0(q), hk))
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, O, 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, 0n, 1n+q))), allx(q, O, l, 0n), toEq(U32.to_nat(Arr.AR.A.at(4n, O, 1n+q)), Nat.add(W.osc(l, 1n+q), S.hcnt(l, 0n, 1n+q)), e2), ih)

# a live symbol's position osc(L) + rank is below lenl
def pos.lt(+l: List<&2, Nat>, +i: Nat, +m: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +eh: {S.nth(l, i) == 1n+m : Nat}) -> {Nat.is_lt(Nat.add(W.osc(l, 1n+m), S.hcnt(l, i, 1n+m)), S.lenl(l)) == True{} : Bool}:
  +X = Nat.add(W.osc(l, 1n+m), S.hcnt(l, i, 1n+m))
  +o1 = W.osc(l, 1n+m)
  +hc = S.hcnt(l, S.lenl(l), 1n+m)
  +x1 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(o1, hc)), Nat.is_lt(S.hcnt(l, i, 1n+m), hc), True{}, Arr.V.Lt.sh(o1, S.hcnt(l, i, 1n+m), hc), H.rank.lt(l, i, m, hil, eh))
  +x2 = Equal.trans(Bool, Nat.is_lt(X, W.osc(l, 2n+m)), Nat.is_lt(X, Nat.add(o1, hc)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), W.osc(l, 2n+m), Nat.add(o1, hc), W.os.step(l, m)), x1)
  H.lt.le.trans(X, W.osc(l, 2n+m), S.lenl(l), x2, W.os.le(l, 2n+m))

# Placing the symbols
# -------------------

# place_do's write: sym[offs[h]] = i
def stS(+S: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +iU: U32) -> Arr.D.BT:
  match h:
    case 0n:
      S
    case 1n+(+m):
      Arr.AR.A.put(9n, S, U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), iU)

def plS(+m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT, +S: Arr.D.BT, +iU: U32) -> Arr.D.BT:
  match m:
    case 0n:
      S
    case 1n+(+p):
      plS(p, 1n+i, l, E.stN(NN, S.nth(l, i)), stS(S, NN, S.nth(l, i), iU), (iU + 1 : U32))

def stS.perf(+S: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +iU: U32, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}) -> {Arr.AR.perf(9n, stS(S, NN, h, iU)) == True{} : Bool}:
  match h:
    case 0n:
      hS
    case 1n+(+m):
      Arr.AR.perf.put(9n, S, U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), iU, hS)

def plS.perf(+m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT, +S: Arr.D.BT, +iU: U32, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}) -> {Arr.AR.perf(9n, plS(m, i, l, NN, S, iU)) == True{} : Bool}:
  match m:
    case 0n:
      hS
    case 1n+(+p):
      plS.perf(p, 1n+i, l, E.stN(NN, S.nth(l, i)), stS(S, NN, S.nth(l, i), iU), (iU + 1 : U32), stS.perf(S, NN, S.nth(l, i), iU, hS))

# a live symbol's write lands inside sym
def stb(+NN: Arr.D.BT, +h: Nat) -> Bool:
  match h:
    case 0n:
      True{}
    case 1n+(+m):
      Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), Arr.AR.P2(9n))

def stb.ok(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hA: {allx(15n, NN, l, i) == True{} : Bool}, +h: Nat, +eh: {S.nth(l, i) == h : Nat}) -> {stb(NN, h) == True{} : Bool}:
  match h:
    case 0n:
      {==}
    case 1n+(+m):
      +hm16 = Equal.trans(Bool, Nat.is_lt(1n+m, 16n), Nat.is_lt(S.nth(l, i), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+m, S.nth(l, i), Equal.sym(Nat, S.nth(l, i), 1n+m, eh)), K.le15.nth(l, hl, i))
      +hI = allx.at(15n, NN, l, i, hA, m, hm16, Nat.is_eq(1n+m, 15n), {==})
      +X = Nat.add(W.osc(l, 1n+m), S.hcnt(l, i, 1n+m))
      +p9 = E.lt.le1(X, S.lenl(l), Arr.AR.P2(9n), pos.lt(l, i, m, hil, eh), h9)
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), Arr.AR.P2(9n)), Nat.is_lt(X, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), X, hI), p9)

# one symbol of place_loop
def PLS(+Lt: Arr.D.BT, +v: U32, +h: Nat, +ev: {U32.to_nat(v) == h : Nat}, +hh: {Nat.is_lt(h, 16n) == True{} : Bool}, +iU: U32, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +S: Arr.D.BT, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}, +hb: {stb(NN, h) == True{} : Bool}) -> {D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), U32.is_ne(v, 0)) == D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, h)), Arr.AR.toArr(stS(S, NN, h, iU))} : D.Pl}:
  match h:
    case 0n:
      +e = E.une(v, 0n, ev)
      Equal.cong(Bool, D.Pl, b => D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), b), U32.is_ne(v, 0), False{}, e)
    case 1n+(+m):
      +e = E.une(v, 1n+m, ev)
      +o = Arr.AR.A.at(4n, NN, U32.to_nat(v))
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), Arr.AR.P2(4n)), Nat.is_lt(1n+m, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(v), 1n+m, ev), hh)
      +ho = Equal.trans(Bool, Nat.is_lt(U32.to_nat(o), Arr.AR.P2(9n)), Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, z)), Arr.AR.P2(9n)), U32.to_nat(v), 1n+m, ev), hb)
      +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(NN), NN, {==}, hN, {==}, v, (o + 1 : U32), hv)
      +s2 = Arr.AR.set.ok(9n, Arr.AR.toArr(S), S, {==}, hS, {==}, o, iU, ho)
      L0 : D.Pl = D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), (Arr.AR.toArr(NN), o), U32.is_ne(v, 0))
      L1 : D.Pl = D.Pl{Arr.AR.toArr(Lt), Array.set(U32, Arr.AR.toArr(NN), v, (o + 1 : U32)), Array.set(U32, Arr.AR.toArr(S), o, iU)}
      L2 : D.Pl = D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(9n, S, U32.to_nat(o), iU))}
      R : D.Pl = D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, 1n+m)), Arr.AR.toArr(stS(S, NN, 1n+m, iU))}
      +ex = Equal.cong(Nat, D.Pl, z => D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, z, (Arr.AR.A.at(4n, NN, z) + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(9n, S, U32.to_nat(Arr.AR.A.at(4n, NN, z)), iU))}, U32.to_nat(v), 1n+m, ev)
      Equal.trans(D.Pl, L0, L1, R, Equal.cong(Bool, D.Pl, b => D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), (Arr.AR.toArr(NN), o), b), U32.is_ne(v, 0), True{}, e),
        Equal.trans(D.Pl, L1, L2, R, Equal.trans(D.Pl, L1, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), Array.set(U32, Arr.AR.toArr(S), o, iU)}, L2,
          Equal.cong(Array<U32>, D.Pl, a => D.Pl{Arr.AR.toArr(Lt), a, Array.set(U32, Arr.AR.toArr(S), o, iU)}, Array.set(U32, Arr.AR.toArr(NN), v, (o + 1 : U32)), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), s1),
          Equal.cong(Array<U32>, D.Pl, a => D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), a}, Array.set(U32, Arr.AR.toArr(S), o, iU), Arr.AR.toArr(Arr.AR.A.put(9n, S, U32.to_nat(o), iU)), s2)),
          ex))

# place_loop over the lengths i.. of a mirrored array is ccN / plS
def PLR(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hl: {S.all_le15(l) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +m: Nat, +i: Nat, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hA: {allx(15n, NN, l, i) == True{} : Bool}, +S: Arr.D.BT, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}) -> {D.place_loop(m, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(S)}, iU) == D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.ccN(m, i, l, NN)), Arr.AR.toArr(plS(m, i, l, NN, S, iU))} : D.Pl}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +hidl = E.lt.le1(i, S.lenl(l), Arr.AR.P2(dl), hil, hdl)
      +hiU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(iU), Arr.AR.P2(dl)), Nat.is_lt(i, Arr.AR.P2(dl)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(dl)), U32.to_nat(iU), i, hi), hidl)
      +v = Arr.AR.A.at(dl, Lt, U32.to_nat(iU))
      +h = S.nth(l, i)
      +ev = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(Arr.AR.A.at(dl, Lt, i)), h, Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(dl, Lt, z)), U32.to_nat(iU), i, hi), K.mirr.at(dl, Lt, l, hm, i, hil))
      +hh = K.le15.nth(l, hl, i)
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), Arr.AR.P2(4n)), Nat.is_lt(h, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(v), h, ev), hh)
      +g1 = Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, iU, hiU)
      +g2 = Arr.AR.get.ok(4n, Arr.AR.toArr(NN), NN, {==}, hN, {==}, v, hv)
      +ps = PLS(Lt, v, h, ev, hh, iU, NN, hN, S, hS, stb.ok(l, hl, h9, i, hil, NN, hA, h, {==}))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      +ih = PLR(dl, hd, Lt, hp, l, hm, hl, hdl, h9, d0, hd0, hn, p, 1n+i, (iU + 1 : U32), K.inc(dl, hd, iU, i, hi, hidl), hb2, E.stN(NN, h), E.stN.perf(NN, h, hN), allx.step(d0, hd0, l, hl, hn, 15n, {==}, NN, hN, i, hil, hA), stS(S, NN, h, iU), stS.perf(S, NN, h, iU, hS))
      L0 : D.Pl = D.place_loop(p, D.place_at(Array.get(U32, Arr.AR.toArr(Lt), iU), Arr.AR.toArr(NN), Arr.AR.toArr(S), iU), (iU + 1 : U32))
      L1 : D.Pl = D.place_loop(p, D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), Array.get(U32, Arr.AR.toArr(NN), v), U32.is_ne(v, 0)), (iU + 1 : U32))
      L2 : D.Pl = D.place_loop(p, D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), U32.is_ne(v, 0)), (iU + 1 : U32))
      L3 : D.Pl = D.place_loop(p, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, h)), Arr.AR.toArr(stS(S, NN, h, iU))}, (iU + 1 : U32))
      R : D.Pl = D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.ccN(p, 1n+i, l, E.stN(NN, h))), Arr.AR.toArr(plS(p, 1n+i, l, E.stN(NN, h), stS(S, NN, h, iU), (iU + 1 : U32)))}
      Equal.trans(D.Pl, L0, L1, R, Equal.cong(Array<U32> & U32, D.Pl, r => D.place_loop(p, D.place_at(r, Arr.AR.toArr(NN), Arr.AR.toArr(S), iU), (iU + 1 : U32)), Array.get(U32, Arr.AR.toArr(Lt), iU), (Arr.AR.toArr(Lt), v), g1),
        Equal.trans(D.Pl, L1, L2, R, Equal.cong(Array<U32> & U32, D.Pl, r => D.place_loop(p, D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), r, U32.is_ne(v, 0)), (iU + 1 : U32)), Array.get(U32, Arr.AR.toArr(NN), v), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), g2),
          Equal.trans(D.Pl, L2, L3, R, Equal.cong(D.Pl, D.Pl, c => D.place_loop(p, c, (iU + 1 : U32)), D.place_put(Arr.AR.toArr(Lt), v, iU, Arr.AR.toArr(S), (Arr.AR.toArr(NN), Arr.AR.A.at(4n, NN, U32.to_nat(v))), U32.is_ne(v, 0)), D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, h)), Arr.AR.toArr(stS(S, NN, h, iU))}, ps), ih)))

# The symbol table
# ----------------

# symbol i's write misses position P
def stw(+NN: Arr.D.BT, +h: Nat, +P: Nat) -> Bool:
  match h:
    case 0n:
      True{}
    case 1n+(+m):
      Bool.and(Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)), Arr.AR.P2(9n)), Bool.not(Nat.is_eq(P, U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m)))))

def stS.other(+S: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +iU: U32, +P: Nat, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}, +hP9: {Nat.is_lt(P, Arr.AR.P2(9n)) == True{} : Bool}, +hw: {stw(NN, h, P) == True{} : Bool}) -> {Arr.AR.A.at(9n, stS(S, NN, h, iU), P) == Arr.AR.A.at(9n, S, P) : U32}:
  match h:
    case 0n:
      {==}
    case 1n+(+m):
      +K = U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m))
      Arr.AR.at.put.other(9n, S, K, P, iU, hS, Arr.BP.and.l(Nat.is_lt(K, Arr.AR.P2(9n)), Bool.not(Nat.is_eq(P, K)), hw), hP9, H.not.t(Nat.is_eq(P, K), Arr.BP.and.r(Nat.is_lt(K, Arr.AR.P2(9n)), Bool.not(Nat.is_eq(P, K)), hw)))

# a later symbol i misses s's position
def stw.ok(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +Lm: Nat, +hL: {S.nth(l, s) == 1n+Lm : Nat}, +P: Nat, +eP: {P == Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm)) : Nat}, +i: Nat, +hsi: {Nat.is_lt(s, i) == True{} : Bool}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hA: {allx(15n, NN, l, i) == True{} : Bool}, +h: Nat, +eh: {S.nth(l, i) == h : Nat}) -> {stw(NN, h, P) == True{} : Bool}:
  match h:
    case 0n:
      {==}
    case 1n+(+m):
      +hm16 = Equal.trans(Bool, Nat.is_lt(1n+m, 16n), Nat.is_lt(S.nth(l, i), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+m, S.nth(l, i), Equal.sym(Nat, S.nth(l, i), 1n+m, eh)), K.le15.nth(l, hl, i))
      +T = U32.to_nat(Arr.AR.A.at(4n, NN, 1n+m))
      +PS = Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm))
      +PJ = Nat.add(W.osc(l, 1n+m), S.hcnt(l, i, 1n+m))
      +hI = allx.at(15n, NN, l, i, hA, m, hm16, Nat.is_eq(1n+m, 15n), {==})
      +c1 = stb.ok(l, hl, h9, i, hil, NN, hA, 1n+m, eh)
      +d = DIS(l, s, i, hsi, hil, Lm, hL, m, eh, Nat.is_eq(m, Lm), {==}, Nat.is_lt(m, Lm), {==})
      +e = Equal.trans(Bool, Nat.is_eq(P, T), Nat.is_eq(PS, PJ), False{}, Equal.trans(Bool, Nat.is_eq(P, T), Nat.is_eq(PS, T), Nat.is_eq(PS, PJ), Equal.cong(Nat, Bool, z => Nat.is_eq(z, T), P, PS, eP), Equal.cong(Nat, Bool, z => Nat.is_eq(PS, z), T, PJ, hI)), d)
      Arr.BP.and.mk(Nat.is_lt(T, Arr.AR.P2(9n)), Bool.not(Nat.is_eq(P, T)), c1, Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(P, T), False{}, e))

# writes after s leave s's position alone
def PLa(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +Lm: Nat, +hL: {S.nth(l, s) == 1n+Lm : Nat}, +P: Nat, +eP: {P == Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm)) : Nat}, +hP9: {Nat.is_lt(P, Arr.AR.P2(9n)) == True{} : Bool}, +m: Nat, +i: Nat, +iU: U32, +hsi: {Nat.is_lt(s, i) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hA: {allx(15n, NN, l, i) == True{} : Bool}, +S: Arr.D.BT, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}) -> {Arr.AR.A.at(9n, plS(m, i, l, NN, S, iU), P) == Arr.AR.A.at(9n, S, P) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +h = S.nth(l, i)
      +w = stw.ok(l, hl, h9, s, Lm, hL, P, eP, i, hsi, hil, NN, hA, h, {==})
      +e1 = stS.other(S, NN, h, iU, P, hS, hP9, w)
      +hb2 = E.add.s(i, p, 1n+S.lenl(l), hb)
      +ih = PLa(d0, hd0, l, hl, hn, h9, s, Lm, hL, P, eP, hP9, p, 1n+i, (iU + 1 : U32), Arr.V.Lt.succ(s, i, hsi), hb2, E.stN(NN, h), E.stN.perf(NN, h, hN), allx.step(d0, hd0, l, hl, hn, 15n, {==}, NN, hN, i, hil, hA), stS(S, NN, h, iU), stS.perf(S, NN, h, iU, hS))
      Equal.trans(U32, Arr.AR.A.at(9n, plS(p, 1n+i, l, E.stN(NN, h), stS(S, NN, h, iU), (iU + 1 : U32)), P), Arr.AR.A.at(9n, stS(S, NN, h, iU), P), Arr.AR.A.at(9n, S, P), ih, e1)

# the entry at s's position is s
def PLC(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +Lm: Nat, +hL: {S.nth(l, s) == 1n+Lm : Nat}, +hLm: {Nat.is_lt(Lm, 15n) == True{} : Bool}, +m: Nat, +i: Nat, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +his: {Nat.is_lt(s, i) == False{} : Bool}, +hsm: {Nat.is_lt(s, Nat.add(i, m)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hA: {allx(15n, NN, l, i) == True{} : Bool}, +S: Arr.D.BT, +hS: {Arr.AR.perf(9n, S) == True{} : Bool}, b: Bool, +eb: {Nat.is_eq(i, s) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(9n, plS(m, i, l, NN, S, iU), Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm)))) == s : Nat}:
  match m b:
    case 0n b:
      +h0 = Equal.trans(Bool, Nat.is_lt(s, i), Nat.is_lt(s, Nat.add(i, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(s, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, Arr.C4.Nat.add_zero(i))), hsm)
      Arr.C1.Bool.clash.tf({U32.to_nat(Arr.AR.A.at(9n, plS(0n, i, l, NN, S, iU), Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm)))) == s : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(s, i), False{}, Equal.sym(Bool, Nat.is_lt(s, i), True{}, h0), his))
    case 1n+(+p) True{}:
      +ei = K.eqt(i, s, eb)
      +hLi = Equal.trans(Nat, S.nth(l, i), S.nth(l, s), 1n+Lm, Equal.cong(Nat, Nat, z => S.nth(l, z), i, s, ei), hL)
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +h = S.nth(l, i)
      +PI = Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, i, 1n+Lm))
      +KK = U32.to_nat(Arr.AR.A.at(4n, NN, 1n+Lm))
      +hP9 = E.lt.le1(PI, S.lenl(l), Arr.AR.P2(9n), pos.lt(l, i, Lm, hil, hLi), h9)
      +hI = allx.at(15n, NN, l, i, hA, Lm, hLm, Nat.is_eq(1n+Lm, 15n), {==})
      +S2 = stS(S, NN, h, iU)
      +hb2 = E.add.s(i, p, 1n+S.lenl(l), hb)
      +a1 = PLa(d0, hd0, l, hl, hn, h9, i, Lm, hLi, PI, {==}, hP9, p, 1n+i, (iU + 1 : U32), H.lt.self0(i), hb2, E.stN(NN, h), E.stN.perf(NN, h, hN), allx.step(d0, hd0, l, hl, hn, 15n, {==}, NN, hN, i, hil, hA), S2, stS.perf(S, NN, h, iU, hS))
      +a2 = Equal.cong(Nat, U32, z => Arr.AR.A.at(9n, stS(S, NN, z, iU), PI), h, 1n+Lm, hLi)
      +a3 = Equal.cong(Nat, U32, z => Arr.AR.A.at(9n, Arr.AR.A.put(9n, S, z, iU), PI), KK, PI, hI)
      +a4 = Arr.AR.at.put.same(9n, S, PI, iU, hS)
      +ea = Equal.trans(U32, Arr.AR.A.at(9n, plS(p, 1n+i, l, E.stN(NN, h), S2, (iU + 1 : U32)), PI), Arr.AR.A.at(9n, S2, PI), iU, a1,
        Equal.trans(U32, Arr.AR.A.at(9n, S2, PI), Arr.AR.A.at(9n, Arr.AR.A.put(9n, S, KK, iU), PI), iU, a2, Equal.trans(U32, Arr.AR.A.at(9n, Arr.AR.A.put(9n, S, KK, iU), PI), Arr.AR.A.at(9n, Arr.AR.A.put(9n, S, PI, iU), PI), iU, a3, a4)))
      %ei : {U32.to_nat(Arr.AR.A.at(9n, plS(1n+p, i, l, NN, S, iU), Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, _, 1n+Lm)))) == _ : Nat}
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(9n, plS(p, 1n+i, l, E.stN(NN, h), S2, (iU + 1 : U32)), PI)), U32.to_nat(iU), i, Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(9n, plS(p, 1n+i, l, E.stN(NN, h), S2, (iU + 1 : U32)), PI), iU, ea), hi)
    case 1n+(+p) False{}:
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +lis = E.lt.of.le.ne(i, s, his, eb)
      +h = S.nth(l, i)
      +hidl = E.lt.le1(i, S.lenl(l), Arr.AR.P2(d0), hil, Arr.V.Lt.succ(S.lenl(l), Arr.AR.P2(d0), hn))
      +hsm2 = Equal.trans(Bool, Nat.is_lt(s, 1n+Nat.add(i, p)), Nat.is_lt(s, Nat.add(i, 1n+p)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(s, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hsm)
      PLC(d0, hd0, l, hl, hn, h9, s, Lm, hL, hLm, p, 1n+i, (iU + 1 : U32), K.inc(d0, hd0, iU, i, hi, hidl), E.add.s(i, p, 1n+S.lenl(l), hb), H.lt.le(i, s, lis), hsm2, E.stN(NN, h), E.stN.perf(NN, h, hN), allx.step(d0, hd0, l, hl, hn, 15n, {==}, NN, hN, i, hil, hA), stS(S, NN, h, iU), stS.perf(S, NN, h, iU, hS), Nat.is_eq(1n+i, s), {==})

# The table huf_build stores: sym[osc(L) + rank] = s
def SY(+l: List<&2, Nat>) -> Arr.D.BT:
  plS(S.lenl(l), 0n, l, OF(K.Cz(l)), Pk.Zt(9n), 0)

def OF.perf(+C: Arr.D.BT) -> {Arr.AR.perf(4n, OF(C)) == True{} : Bool}:
  Arr.AR.perf.put(4n, O14(C), 0n, (ofo(14n, 1n, 0, C) + Arr.AR.A.at(4n, C, 15n) : U32), O14.perf(C))

def SYM(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +Lm: Nat, +hL: {S.nth(l, s) == 1n+Lm : Nat}) -> {U32.to_nat(Arr.AR.A.at(9n, SY(l), Nat.add(W.osc(l, 1n+Lm), S.hcnt(l, s, 1n+Lm)))) == s : Nat}:
  +hLm = Equal.trans(Bool, Nat.is_lt(1n+Lm, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+Lm, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+Lm, hL)), K.le15.nth(l, hl, s))
  PLC(d0, hd0, l, hl, hn, h9, s, Lm, hL, hLm, S.lenl(l), 0n, 0, {==}, H.lt.self0(S.lenl(l)), Arr.V.Lt.no0(s), hs, OF(K.Cz(l)), OF.perf(K.Cz(l)), allx.init(d0, hd0, l, hl, hn, 15n, {==}), Pk.Zt(9n), Pk.Zt.perf(9n), Nat.is_eq(0n, s), {==})

# huf_build
# ---------

def clone.ok(+t: Arr.D.BT) -> {Array.clone(U32, Arr.AR.toArr(t)) == (Arr.AR.toArr(t), Arr.AR.toArr(t)) : Array<U32> & Array<U32>}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+a, +b}:
      +ea = clone.ok(a)
      +eb = clone.ok(b)
      Equal.trans(Array<U32> & Array<U32>, Array.clone.node(U32, Array.clone(U32, Arr.AR.toArr(a)), Array.clone(U32, Arr.AR.toArr(b))), Array.clone.node(U32, (Arr.AR.toArr(a), Arr.AR.toArr(a)), Array.clone(U32, Arr.AR.toArr(b))), (Arr.AR.toArr(Arr.BTN{a, b}), Arr.AR.toArr(Arr.BTN{a, b})),
        Equal.cong(Array<U32> & Array<U32>, Array<U32> & Array<U32>, c => Array.clone.node(U32, c, Array.clone(U32, Arr.AR.toArr(b))), Array.clone(U32, Arr.AR.toArr(a)), (Arr.AR.toArr(a), Arr.AR.toArr(a)), ea),
        Equal.cong(Array<U32> & Array<U32>, Array<U32> & Array<U32>, c => Array.clone.node(U32, (Arr.AR.toArr(a), Arr.AR.toArr(a)), c), Array.clone(U32, Arr.AR.toArr(b)), (Arr.AR.toArr(b), Arr.AR.toArr(b)), eb))

def n10(+l: List<&2, Nat>, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(S.lenl(l), Arr.AR.P2(10n)) == True{} : Bool}:
  Arr.BP.lt.trans(S.lenl(l), 1n+Arr.AR.P2(9n), Arr.AR.P2(10n), h9, {==})

# huf_build on a lengths array mirroring l: the counts (length 0 cleared),
# the symbols in canonical order, and the fast table
def HB(+kd: D.Tk, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hl: {S.all_le15(l) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hn: {U32.to_nat(nU) == S.lenl(l) : Nat}) -> {D.huf_build(Arr.AR.toArr(Lt), nU, kd) == D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, kd)} : D.Huf}:
  +n = S.lenl(l)
  +G = K.cgl(l, Pk.Zt(4n))
  +Cz = K.Cz(l)
  +cl = K.CL(dl, hd, Lt, hp, l, 0n, 0, {==}, hm, hl, hdl, Pk.Zt(4n), Pk.Zt.perf(4n))
  +sz = Arr.AR.set.ok(4n, Arr.AR.toArr(G), G, {==}, K.cgl.perf(l, Pk.Zt(4n), Pk.Zt.perf(4n)), {==}, 0, 0, {==})
  +of = OFL(Cz, K.Cz.perf(l))
  +pl = PLR(dl, hd, Lt, hp, l, hm, hl, hdl, h9, 10n, {==}, n10(l, h9), n, 0n, 0, {==}, H.lt.self0(n), OF(Cz), OF.perf(Cz), allx.init(10n, {==}, l, hl, n10(l, h9), 15n, {==}), Pk.Zt(9n), Pk.Zt.perf(9n))
  +cz = clone.ok(Cz)
  T0 : D.Huf = D.huf_of_cs(D.cnt_loop(U32.to_nat(nU), D.Cs{Arr.AR.toArr(Lt), Array.new(U32, 4n, 0)}, 0), nU, kd)
  Ta : D.Huf = D.huf_of_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Array.new(U32, 4n, 0)}, 0), nU, kd)
  T1 : D.Huf = D.huf_of_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(Pk.Zt(4n))}, 0), nU, kd)
  T2 : D.Huf = D.huf_of_cs(D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(G)}, nU, kd)
  Tb : D.Huf = D.huf_of_of(D.offs_loop(15n, (D.Of{Arr.AR.toArr(Cz), Array.new(U32, 4n, 0)}, 0), 1), Arr.AR.toArr(Lt), nU, kd)
  T3 : D.Huf = D.huf_of_of(D.offs_loop(15n, (D.Of{Arr.AR.toArr(Cz), Arr.AR.toArr(Pk.Zt(4n))}, 0), 1), Arr.AR.toArr(Lt), nU, kd)
  T4 : D.Huf = D.huf_of_of(D.Of{Arr.AR.toArr(Cz), Arr.AR.toArr(OF(Cz))}, Arr.AR.toArr(Lt), nU, kd)
  Tc : D.Huf = D.huf_of_pl(D.place_loop(n, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(OF(Cz)), Array.new(U32, 9n, 0)}, 0), Arr.AR.toArr(Cz), nU, kd)
  T5 : D.Huf = D.huf_of_pl(D.place_loop(n, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(OF(Cz)), Arr.AR.toArr(Pk.Zt(9n))}, 0), Arr.AR.toArr(Cz), nU, kd)
  T6 : D.Huf = D.huf_of_pl(D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.ccN(n, 0n, l, OF(Cz))), Arr.AR.toArr(SY(l))}, Arr.AR.toArr(Cz), nU, kd)
  R : D.Huf = D.Huf{Arr.AR.toArr(Cz), Arr.AR.toArr(SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(Cz), nU, kd)}
  +e0a = Equal.cong(Nat, D.Huf, z => D.huf_of_cs(D.cnt_loop(z, D.Cs{Arr.AR.toArr(Lt), Array.new(U32, 4n, 0)}, 0), nU, kd), U32.to_nat(nU), n, hn)
  +e01 = Equal.cong(Array<U32>, D.Huf, a => D.huf_of_cs(D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), a}, 0), nU, kd), Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n))
  +e12 = Equal.cong(D.Cs, D.Huf, c => D.huf_of_cs(c, nU, kd), D.cnt_loop(n, D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(Pk.Zt(4n))}, 0), D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(G)}, cl)
  +e2b = Equal.cong(Array<U32>, D.Huf, a => D.huf_of_of(D.offs_loop(15n, (D.Of{a, Array.new(U32, 4n, 0)}, 0), 1), Arr.AR.toArr(Lt), nU, kd), Array.set(U32, Arr.AR.toArr(G), 0, 0), Arr.AR.toArr(Cz), sz)
  +eb3 = Equal.cong(Array<U32>, D.Huf, a => D.huf_of_of(D.offs_loop(15n, (D.Of{Arr.AR.toArr(Cz), a}, 0), 1), Arr.AR.toArr(Lt), nU, kd), Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n))
  +e34 = Equal.cong(D.Of, D.Huf, x => D.huf_of_of(x, Arr.AR.toArr(Lt), nU, kd), D.offs_loop(15n, (D.Of{Arr.AR.toArr(Cz), Arr.AR.toArr(Pk.Zt(4n))}, 0), 1), D.Of{Arr.AR.toArr(Cz), Arr.AR.toArr(OF(Cz))}, of)
  +e4c = Equal.cong(Nat, D.Huf, z => D.huf_of_pl(D.place_loop(z, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(OF(Cz)), Array.new(U32, 9n, 0)}, 0), Arr.AR.toArr(Cz), nU, kd), U32.to_nat(nU), n, hn)
  +ec5 = Equal.cong(Array<U32>, D.Huf, a => D.huf_of_pl(D.place_loop(n, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(OF(Cz)), a}, 0), Arr.AR.toArr(Cz), nU, kd), Array.new(U32, 9n, 0), Arr.AR.toArr(Pk.Zt(9n)), Pk.Zt.new(9n))
  +e56 = Equal.cong(D.Pl, D.Huf, x => D.huf_of_pl(x, Arr.AR.toArr(Cz), nU, kd), D.place_loop(n, D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(OF(Cz)), Arr.AR.toArr(Pk.Zt(9n))}, 0), D.Pl{Arr.AR.toArr(Lt), Arr.AR.toArr(E.ccN(n, 0n, l, OF(Cz))), Arr.AR.toArr(SY(l))}, pl)
  +e6R = Equal.cong(Array<U32> & Array<U32>, D.Huf, c => D.huf_with_fast(c, Arr.AR.toArr(Lt), Arr.AR.toArr(SY(l)), nU, kd), Array.clone(U32, Arr.AR.toArr(Cz)), (Arr.AR.toArr(Cz), Arr.AR.toArr(Cz)), cz)
  Equal.trans(D.Huf, T0, Ta, R, e0a, Equal.trans(D.Huf, Ta, T1, R, e01, Equal.trans(D.Huf, T1, T2, R, e12,
    Equal.trans(D.Huf, T2, Tb, R, e2b, Equal.trans(D.Huf, Tb, T3, R, eb3, Equal.trans(D.Huf, T3, T4, R, e34,
      Equal.trans(D.Huf, T4, Tc, R, e4c, Equal.trans(D.Huf, Tc, T5, R, ec5, Equal.trans(D.Huf, T5, T6, R, e56, e6R)))))))))

# The canonical walk on the reader
# --------------------------------

def add.sub(+K: Nat, +M: Nat, +h: {Nat.is_lt(M, K) == False{} : Bool}) -> {Nat.add(K, Nat.sub(M, K)) == M : Nat}:
  match K M:
    case 0n M:
      Arr.AR.sub0(M)
    case 1n+(+k) 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+k, Nat.sub(0n, 1n+k)) == 0n : Nat}, h)
    case 1n+(+k) 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(k, Nat.sub(m, k)), m, add.sub(k, m, h))

def g15(+K: Nat, +hK: {Nat.is_lt(K, 15n) == True{} : Bool}) -> {1n+Nat.add(K, Nat.sub(14n, K)) == 15n : Nat}:
  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(K, Nat.sub(14n, K)), 14n, add.sub(K, 14n, Arr.BP.lt.succ.flip(K, 14n, hK)))

def wat(+w: W.Wm) -> U32:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      at

def wlen(+w: W.Wm) -> U32:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      len

def wfin.at(+w: W.Wm, +A: Nat, +L: Nat, +h: {W.wfin(w, A, L) == True{} : Bool}) -> {U32.to_nat(wat(w)) == A : Nat}:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      +r = Arr.BP.and.r(hit, Bool.and(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L)), h)
      K.eqt(U32.to_nat(at), A, Arr.BP.and.l(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L), r))

def wfin.len(+w: W.Wm, +A: Nat, +L: Nat, +h: {W.wfin(w, A, L) == True{} : Bool}) -> {U32.to_nat(wlen(w)) == L : Nat}:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      +r = Arr.BP.and.r(hit, Bool.and(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L)), h)
      K.eqt(U32.to_nat(len), L, Arr.BP.and.r(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L), r))

def whit(+w: W.Wm) -> Bool:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      hit

# the walk ended on a code (hit)
def wfin.hit(+w: W.Wm, +A: Nat, +L: Nat, +h: {W.wfin(w, A, L) == True{} : Bool}) -> {whit(w) == True{} : Bool}:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      Arr.BP.and.l(hit, Bool.and(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L)), h)

def hdr(+C: Arr.D.BT, +buf: U32, +w: W.Wm, +hh: {whit(w) == True{} : Bool}, +SYt: Arr.D.BT, -fast: Array<U32>, -a: Array<U32>, +pos: U32, +n: U32, +bits: U32) -> {D.hd_at(W.realw(C, buf, w), Arr.AR.toArr(SYt), fast, a, pos, n, bits) == D.hd_of(Array.get(U32, Arr.AR.toArr(SYt), wat(w)), Arr.AR.toArr(C), fast, a, pos, n, buf, bits, wlen(w)) : D.Hd}:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      Equal.cong(Bool, D.Hd, b => D.hd_at(D.Hl{Arr.AR.toArr(C), buf, len, code, first, index, at, b}, Arr.AR.toArr(SYt), fast, a, pos, n, bits), hit, True{}, hh)

def SY.perf(+l: List<&2, Nat>) -> {Arr.AR.perf(9n, SY(l)) == True{} : Bool}:
  plS.perf(S.lenl(l), 0n, l, OF(K.Cz(l)), Pk.Zt(9n), 0, Pk.Zt.perf(9n))

# the walk's final state, from inflate's start
def WF(+l: List<&2, Nat>, +f: Nat, +buf: U32) -> W.Wm:
  W.wlp(f, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})

# the walk ends at s's index after L = 1 + K bits
def WFIN(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}) -> {W.wfin(WF(l, 15n, buf), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)), 1n+K) == True{} : Bool}:
  +h16 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, H.hv.le15(l, P, hv), s))
  +g = Nat.sub(14n, K)
  +e15 = g15(K, h16)
  +hc = W.WALK.bits(l, P, hP, hv, s, hs, K, g, hL, h16, e15, buf, rest, hb)
  +ok = W.WALK(K, g, 10n, {==}, l, P, hP, hv, n10(l, h9), s, hs, hL, h16, buf, hc)
  +A = Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))
  +fin = Arr.BP.and.r(W.wok(1n+Nat.add(K, g), K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), W.wfin(WF(l, 1n+Nat.add(K, g), buf), A, 1n+K), ok)
  Equal.trans(Bool, W.wfin(WF(l, 15n, buf), A, 1n+K), W.wfin(WF(l, 1n+Nat.add(K, g), buf), A, 1n+K), True{}, Equal.cong(Nat, Bool, z => W.wfin(WF(l, z, buf), A, 1n+K), 15n, 1n+Nat.add(K, g), Equal.sym(Nat, 1n+Nat.add(K, g), 15n, e15)), fin)

# the walk's length, consumed by huf_walk, is L
def WLEN.ok(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}) -> {U32.to_nat(wlen(WF(l, 15n, buf))) == 1n+K : Nat}:
  wfin.len(WF(l, 15n, buf), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)), 1n+K, WFIN(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb))

# huf_walk runs the walk to its final state
def HWa(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, -fast: Array<U32>) -> {D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), fast}) == D.hd_at(W.realw(K.Cz(l), buf, WF(l, 15n, buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt) : D.Hd}:
  +h16 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, H.hv.le15(l, P, hv), s))
  +g = Nat.sub(14n, K)
  +e15 = g15(K, h16)
  +hc = W.WALK.bits(l, P, hP, hv, s, hs, K, g, hL, h16, e15, buf, rest, hb)
  +we = W.WALK.eq(K, g, 10n, {==}, l, P, hP, hv, n10(l, h9), s, hs, hL, h16, buf, hc)
  +C = K.Cz(l)
  Equal.trans(D.Hd, D.hd_at(D.hl_loop(15n, D.Hl{Arr.AR.toArr(C), buf, 0, 0, 0, 0, 0, False{}}), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.hd_at(D.hl_loop(1n+Nat.add(K, g), D.Hl{Arr.AR.toArr(C), buf, 0, 0, 0, 0, 0, False{}}), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.hd_at(W.realw(C, buf, WF(l, 15n, buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), Equal.cong(Nat, D.Hd, z => D.hd_at(D.hl_loop(z, D.Hl{Arr.AR.toArr(C), buf, 0, 0, 0, 0, 0, False{}}), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), 15n, 1n+Nat.add(K, g), Equal.sym(Nat, 1n+Nat.add(K, g), 15n, e15)),
    Equal.trans(D.Hd, D.hd_at(D.hl_loop(1n+Nat.add(K, g), D.Hl{Arr.AR.toArr(C), buf, 0, 0, 0, 0, 0, False{}}), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.hd_at(W.realw(C, buf, WF(l, 1n+Nat.add(K, g), buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.hd_at(W.realw(C, buf, WF(l, 15n, buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), Equal.cong(D.Hl, D.Hd, x => D.hd_at(x, Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.hl_loop(1n+Nat.add(K, g), D.Hl{Arr.AR.toArr(C), buf, 0, 0, 0, 0, 0, False{}}), W.realw(C, buf, WF(l, 1n+Nat.add(K, g), buf)), we),
      Equal.cong(Nat, D.Hd, z => D.hd_at(W.realw(C, buf, WF(l, z, buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), 1n+Nat.add(K, g), 15n, e15)))

# the final state read off: the symbol entry and the length
def HWb(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, -fast: Array<U32>) -> {D.hd_at(W.realw(K.Cz(l), buf, WF(l, 15n, buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - wlen(WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  +C = K.Cz(l)
  +A = Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))
  +w = WF(l, 15n, buf)
  +fin = WFIN(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb)
  +eA = wfin.at(w, A, 1n+K, fin)
  +eL = wfin.len(w, A, 1n+K, fin)
  +hA9 = E.lt.le1(A, S.lenl(l), Arr.AR.P2(9n), pos.lt(l, s, K, hs, hL), h9)
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(wat(w)), Arr.AR.P2(9n)), Nat.is_lt(A, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(wat(w)), A, eA), hA9)
  +g1 = Arr.AR.get.ok(9n, Arr.AR.toArr(SY(l)), SY(l), {==}, SY.perf(l), {==}, wat(w), hi)
  Equal.trans(D.Hd, D.hd_at(W.realw(C, buf, w), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.hd_of(Array.get(U32, Arr.AR.toArr(SY(l)), wat(w)), Arr.AR.toArr(C), fast, a, pos, n, buf, cnt, wlen(w)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - wlen(w) : U32)}, D.Huf{Arr.AR.toArr(C), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), A)}, hdr(C, buf, w, wfin.hit(w, A, 1n+K, fin), SY(l), fast, a, pos, n, cnt),
    Equal.trans(D.Hd, D.hd_of(Array.get(U32, Arr.AR.toArr(SY(l)), wat(w)), Arr.AR.toArr(C), fast, a, pos, n, buf, cnt, wlen(w)), D.hd_of((Arr.AR.toArr(SY(l)), Arr.AR.A.at(9n, SY(l), U32.to_nat(wat(w)))), Arr.AR.toArr(C), fast, a, pos, n, buf, cnt, wlen(w)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - wlen(w) : U32)}, D.Huf{Arr.AR.toArr(C), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), A)}, Equal.cong(Array<U32> & U32, D.Hd, r => D.hd_of(r, Arr.AR.toArr(C), fast, a, pos, n, buf, cnt, wlen(w)), Array.get(U32, Arr.AR.toArr(SY(l)), wat(w)), (Arr.AR.toArr(SY(l)), Arr.AR.A.at(9n, SY(l), U32.to_nat(wat(w)))), g1),
      Equal.trans(D.Hd, D.hd_of((Arr.AR.toArr(SY(l)), Arr.AR.A.at(9n, SY(l), U32.to_nat(wat(w)))), Arr.AR.toArr(C), fast, a, pos, n, buf, cnt, wlen(w)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlen(w))), (cnt - wlen(w) : U32)}, D.Huf{Arr.AR.toArr(C), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), A)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - wlen(w) : U32)}, D.Huf{Arr.AR.toArr(C), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), A)}, Equal.cong(Nat, D.Hd, z => D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlen(w))), (cnt - wlen(w) : U32)}, D.Huf{Arr.AR.toArr(C), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), z)}, U32.to_nat(wat(w)), A, eA),
        Equal.cong(Nat, D.Hd, z => D.Hd{D.Br{a, pos, n, U32.shrn(buf, z), (cnt - wlen(w) : U32)}, D.Huf{Arr.AR.toArr(C), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), A)}, U32.to_nat(wlen(w)), 1n+K, eL))))

# huf_walk on a buffer whose low 15 bits start with s's code: the reader
# with L = nth(l, s) bits consumed, the same table, and the entry at s's
# index, which SYM says is s
def HW(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, -fast: Array<U32>) -> {D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), fast}) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - wlen(WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}:
  Equal.trans(D.Hd, D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), fast}), D.hd_at(W.realw(K.Cz(l), buf, WF(l, 15n, buf)), Arr.AR.toArr(SY(l)), fast, a, pos, n, cnt), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - wlen(WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(SY(l)), fast}, Arr.AR.A.at(9n, SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))},
    HWa(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, fast), HWb(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, fast))

# what HW hands back, in numbers: the symbol is s, the count drops by L
def HW.sym(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}) -> {U32.to_nat(Arr.AR.A.at(9n, SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))) == s : Nat}:
  SYM(10n, {==}, l, hl, n10(l, h9), h9, s, hs, K, hL)

def HW.cnt(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, +cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hge: {Nat.is_lt(C, 1n+K) == False{} : Bool}) -> {U32.to_nat((cnt - wlen(WF(l, 15n, buf)) : U32)) == Nat.sub(C, 1n+K) : Nat}:
  +wl = wlen(WF(l, 15n, buf))
  +eL = WLEN.ok(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb)
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cnt), U32.to_nat(wl)), Nat.is_lt(C, 1n+K), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(cnt), U32.to_nat(wl)), Nat.is_lt(C, U32.to_nat(wl)), Nat.is_lt(C, 1n+K), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(wl)), U32.to_nat(cnt), C, hC), Equal.cong(Nat, Bool, z => Nat.is_lt(C, z), U32.to_nat(wl), 1n+K, eL)), hge)
  Equal.trans(Nat, U32.to_nat((cnt - wl : U32)), Nat.sub(U32.to_nat(cnt), U32.to_nat(wl)), Nat.sub(C, 1n+K), Arr.BP.U.sub(cnt, wl, h),
    Equal.trans(Nat, Nat.sub(U32.to_nat(cnt), U32.to_nat(wl)), Nat.sub(C, U32.to_nat(wl)), Nat.sub(C, 1n+K), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(wl)), U32.to_nat(cnt), C, hC), Equal.cong(Nat, Nat, z => Nat.sub(C, z), U32.to_nat(wl), 1n+K, eL)))
