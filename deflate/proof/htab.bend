# Huffman layer, the decoder's build: offs_loop (offsets), place_loop (the
# symbols in canonical order) and huf_build, against spec.bend's codes.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./packed.bend as Pk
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
