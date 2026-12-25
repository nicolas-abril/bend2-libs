# The chain's place and steps (chain.bend's place, rebase then on, adv): the
# chain's invariant CI is kept by every step; a step goes on (fewer input
# bytes left or more output), or stands at a block boundary at or past the
# stop, or at a boundary with bits of the view before in its buffer (stk: its
# bit position is before its view). stk is not excluded here: deflate's STEP
# does not say that a slice cut by a full window or a short input only moves
# forward. Written by gen_lplace.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/decoder.bend as Dc
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/encblock.bend as Eb
import ../../../deflate/proof/wlim.bend as Wl
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gse.bend as Ge
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../proof/accs.bend as As2
import ../../proof/segm.bend as Sm
import ../../proof/chstep2.bend as Cs2
import ../../../deflate/proof/wrun.bend as Wr
import ../chain.bend as C
import ./lfin.bend as Lf
import ./lac.bend as La
import ./lstepn.bend as Ln
import ./lround.bend as Lr

# Sums
# ----

def M4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Arr.C4.Nat.add_assoc(a, b, Nat.add(c, d)),
  Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Equal.cong(Nat, Nat, k => Nat.add(a, k), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
    Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(c, Nat.add(b, d)), Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), Arr.C4.Nat.add_assoc(b, c, d)),
    Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)), Equal.cong(Nat, Nat, k => Nat.add(k, d), Nat.add(b, c), Nat.add(c, b), Arr.C4.Nat.add_comm(b, c)), Arr.C4.Nat.add_assoc(c, b, d)))),
  Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), Arr.C4.Nat.add_assoc(a, c, Nat.add(b, d)))))

# 2^j <= 2^k for j <= k
def P2LE(+j: Nat, +k: Nat, +h: {Nat.is_lt(j, 1n+k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(j), 1n+Arr.AR.P2(k)) == True{} : Bool}:
  match j k:
    case 0n +k:
      Arr.AR.p2.pos(k)
    case 1n+(+j) 0n:
      Nt.clash.ft({Nat.is_lt(Arr.AR.P2(1n+j), 1n+Arr.AR.P2(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Nt.lt0(j)), h))
    case 1n+(+j) 1n+(+k):
      Nt.DM(Arr.AR.P2(j), Arr.AR.P2(k), P2LE(j, k, h))

# Eb.ix0 at e < 32 (x < 2^e doubles in a U32 for e <= 31)
def IX0W(+j: U32, +J: Nat, +eJ: {U32.to_nat(j) == J : Nat}, +e: Nat, +hJ: {Nat.is_lt(J, Arr.AR.P2(e)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}) -> {U32.to_nat((j << 1n : U32)) == Nat.double(J) : Nat}:
  +h31 = Nt.lt.le(Arr.AR.P2(e), J, Arr.AR.P2(31n), hJ, P2LE(e, 31n, he))
  +hH = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), Arr.AR.H(32n)), Nat.is_lt(J, Arr.AR.P2(31n)), True{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), Arr.AR.H(32n)), Nat.is_lt(J, Arr.AR.H(32n)), Nat.is_lt(J, Arr.AR.P2(31n)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.H(32n)), U32.to_nat(j), J, eJ), Equal.cong(Nat, Bool, z => Nat.is_lt(J, z), Arr.AR.H(32n), Arr.AR.P2(31n), Arr.AR.Hp(31n))), h31)
  +sh = Arr.AR.u32.shl(j, hH)
  Equal.trans(Nat, U32.to_nat(U32.shl(j)), Nat.double(U32.to_nat(j)), Nat.double(J), sh, Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(j), J, eJ))

# x << 3 = 8 x
def SH3(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +x: U32, +h: {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(v)) == True{} : Bool}) -> {U32.to_nat((x << 3n : U32)) == Ta.d8(U32.to_nat(x)) : Nat}:
  +X = U32.to_nat(x)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.double(X), Arr.AR.P2(1n+v)), Nat.is_lt(X, Arr.AR.P2(v)), True{}, Arr.BP.dbl.lt(X, Arr.AR.P2(v)), h)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Arr.AR.P2(2n+v)), Nat.is_lt(Nat.double(X), Arr.AR.P2(1n+v)), True{}, Arr.BP.dbl.lt(Nat.double(X), Arr.AR.P2(1n+v)), h1)
  +e1 = Eb.ix0(x, X, {==}, v, h, Nt.lt.k(1n, v, 31n, hv))
  +e2 = Eb.ix0((x << 1n : U32), Nat.double(X), e1, 1n+v, h1, hv)
  IX0W(((x << 1n : U32) << 1n : U32), Nat.double(Nat.double(X)), e2, 2n+v, h2, hv)

def PVL(+v: Nat, +k: Nat, +a: Nat, +h: {Nat.is_lt(a, Arr.AR.P2(v)) == True{} : Bool}, +hk: {Nat.is_lt(v, k) == True{} : Bool}) -> {Nat.is_lt(a, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(a, Arr.AR.P2(v), Arr.C4.Nat.up(k, 1n), h, Arr.AR.p2.lt(v, k, hk))

# a + b, and 8 (a + b), below 2^32
def ADV2(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +a: U32, +b: U32, +h: {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(v)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Arr.BP.U.add(a, b, PVL(v, 32n, Nat.add(U32.to_nat(a), U32.to_nat(b)), h, Nt.lt.k(2n, v, 32n, hv)))

def ADV8(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +a: U32, +b: U32, +c: U32, +hc: {c == (a + b : U32) : U32}, +h: {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(v)) == True{} : Bool}) -> {U32.to_nat((c << 3n : U32)) == Nat.add(Ta.d8(U32.to_nat(a)), Ta.d8(U32.to_nat(b))) : Nat}:
  +ec = Equal.trans(Nat, U32.to_nat(c), U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Equal.cong(U32, Nat, k => U32.to_nat(k), c, (a + b : U32), hc), ADV2(v, hv, a, b, h))
  Equal.trans(Nat, U32.to_nat((c << 3n : U32)), Ta.d8(U32.to_nat(c)), Nat.add(Ta.d8(U32.to_nat(a)), Ta.d8(U32.to_nat(b))), SH3(v, hv, c, Nt.lt.sub(U32.to_nat(c), Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(v), ec, h)),
    Equal.trans(Nat, Ta.d8(U32.to_nat(c)), Ta.d8(Nat.add(U32.to_nat(a), U32.to_nat(b))), Nat.add(Ta.d8(U32.to_nat(a)), Ta.d8(U32.to_nat(b))), Equal.cong(Nat, Nat, k => Ta.d8(k), U32.to_nat(c), Nat.add(U32.to_nat(a), U32.to_nat(b)), ec), Ta.d8.add(U32.to_nat(a), U32.to_nat(b))))

def SUBN(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == False{} : Bool}) -> {Nat.add(U32.to_nat(a), U32.to_nat((b - a : U32))) == U32.to_nat(b) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat((b - a : U32))), Nat.add(U32.to_nat(a), Nat.sub(U32.to_nat(b), U32.to_nat(a))), U32.to_nat(b),
    Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(a), x), U32.to_nat((b - a : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(a)), Arr.BP.U.sub(b, a, h)), Arr.V.Sub.back(U32.to_nat(b), U32.to_nat(a), h))

# st - b8 <= p8 - bc  gives  st <= x8 - bc, for x8 = p8 + b8
def SUBQ(+p8: U32, +b8: U32, +x8: U32, +bc: U32, +st: U32, +e3: {U32.to_nat(x8) == Nat.add(U32.to_nat(p8), U32.to_nat(b8)) : Nat}, +hb: {Nat.is_lt(U32.to_nat(p8), U32.to_nat(bc)) == False{} : Bool}, +ht: {Nat.is_lt(U32.to_nat(st), U32.to_nat(b8)) == False{} : Bool}, +h: {U32.is_le((st - b8 : U32), (p8 - bc : U32)) == True{} : Bool}) -> {U32.is_le(st, (x8 - bc : U32)) == True{} : Bool}:
  +c = U32.to_nat(bc)
  +a = U32.to_nat((p8 - bc : U32))
  +g = U32.to_nat(b8)
  +s = U32.to_nat((st - b8 : U32))
  +q = U32.to_nat((x8 - bc : U32))
  +fa = SUBN(bc, p8, hb)
  +fs = SUBN(b8, st, ht)
  +fq = SUBN(bc, x8, (%Equal.sym(Nat, U32.to_nat(x8), Nat.add(U32.to_nat(p8), g), e3) : {Nat.is_lt(_, c) == False{} : Bool}; Nt.le.nlt(c, Nat.add(U32.to_nat(p8), g), Nt.le.trans(c, U32.to_nat(p8), Nat.add(U32.to_nat(p8), g), Nt.nlt.le(c, U32.to_nat(p8), hb), Nt.le.addr(U32.to_nat(p8), g)))))
  +eq = Arr.V.Cancel(c, q, Nat.add(a, g), Equal.trans(Nat, Nat.add(c, q), U32.to_nat(x8), Nat.add(c, Nat.add(a, g)), fq, Equal.trans(Nat, U32.to_nat(x8), Nat.add(U32.to_nat(p8), g), Nat.add(c, Nat.add(a, g)), e3,
          Equal.trans(Nat, Nat.add(U32.to_nat(p8), g), Nat.add(Nat.add(c, a), g), Nat.add(c, Nat.add(a, g)), Equal.cong(Nat, Nat, k => Nat.add(k, g), U32.to_nat(p8), Nat.add(c, a), Equal.sym(Nat, Nat.add(c, a), U32.to_nat(p8), fa)), Arr.C4.Nat.add_assoc(c, a, g)))))
  +es = Equal.trans(Nat, U32.to_nat(st), Nat.add(g, s), Nat.add(s, g), Equal.sym(Nat, Nat.add(g, s), U32.to_nat(st), fs), Arr.C4.Nat.add_comm(g, s))
  Lz.ule.of(st, (x8 - bc : U32), (%Equal.sym(Nat, U32.to_nat(st), Nat.add(s, g), es) : {Nat.is_lt(_, 1n+q) == True{} : Bool}; %Equal.sym(Nat, q, Nat.add(a, g), eq) : {Nat.is_lt(Nat.add(s, g), 1n+_) == True{} : Bool}; Nt.add.le.l(s, a, g, Lz.ule.nat((st - b8 : U32), (p8 - bc : U32), h))))

def STOPQ3(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +bp: U32, +base: U32, +hs: {Nat.is_lt(Nat.add(U32.to_nat(bp), U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +e1: {U32.to_nat((bp << 3n : U32)) == Ta.d8(U32.to_nat(bp)) : Nat}, +e2: {U32.to_nat((base << 3n : U32)) == Ta.d8(U32.to_nat(base)) : Nat}) -> {U32.to_nat(((bp + base) << 3n : U32)) == Nat.add(U32.to_nat((bp << 3n : U32)), U32.to_nat((base << 3n : U32))) : Nat}:
  %Equal.sym(Nat, U32.to_nat((bp << 3n : U32)), Ta.d8(U32.to_nat(bp)), e1) : {U32.to_nat(((bp + base) << 3n : U32)) == Nat.add(_, U32.to_nat((base << 3n : U32))) : Nat}
  %Equal.sym(Nat, U32.to_nat((base << 3n : U32)), Ta.d8(U32.to_nat(base)), e2) : {U32.to_nat(((bp + base) << 3n : U32)) == Nat.add(Ta.d8(U32.to_nat(bp)), _) : Nat}
  ADV8(v, hv, bp, base, (bp + base : U32), {==}, hs)

# a stop and a boundary of the view, in the whole input
def STOPQ(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +bp: U32, +base: U32, +bc: U32, +stop: U32, +hs: {Nat.is_lt(Nat.add(U32.to_nat(bp), U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +hb: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}, +ht: {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}, +h: {U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32)) == True{} : Bool}) -> {U32.is_le(stop, (((bp + base) << 3n) - bc : U32)) == True{} : Bool}:
  +e1 = SH3(v, hv, bp, Nt.le.lt(U32.to_nat(bp), Nat.add(U32.to_nat(bp), U32.to_nat(base)), Arr.AR.P2(v), Nt.le.addr(U32.to_nat(bp), U32.to_nat(base)), hs))
  +e2 = SH3(v, hv, base, Nt.le.lt(U32.to_nat(base), Nat.add(U32.to_nat(bp), U32.to_nat(base)), Arr.AR.P2(v), Nt.le.addl(U32.to_nat(bp), U32.to_nat(base)), hs))
  SUBQ((bp << 3n : U32), (base << 3n : U32), ((bp + base) << 3n : U32), bc, stop, STOPQ3(v, hv, bp, base, hs, e1, e2),
    (%Equal.sym(Nat, U32.to_nat((bp << 3n : U32)), Ta.d8(U32.to_nat(bp)), e1) : {Nat.is_lt(_, U32.to_nat(bc)) == False{} : Bool}; hb),
    (%Equal.sym(Nat, U32.to_nat((base << 3n : U32)), Ta.d8(U32.to_nat(base)), e2) : {Nat.is_lt(U32.to_nat(stop), _) == False{} : Bool}; ht), h)

# The place
# ---------

def amem(at: Rr.At) -> Bool:
  match at:
    case Rr.AMem{+seen}:
      True{}
    case _:
      False{}

def hdm(m: Bool, ph: W.Ph) -> Bool:
  match m:
    case True{}:
      Lf.hdf(ph)
    case False{}:
      False{}

def INF(ph: W.Ph) -> {C.in_mem(False{}, ph) == (ph, False{}) : W.Ph & Bool}:
  match ph:
    case W.PFull{q}:
      match q:
        case W.PFull{r}:
          {==}
        case W.PIn{r}:
          {==}
        case W.PEnd{}:
          {==}
        case W.PHead{}:
          {==}
        case W.PHuf{h}:
          {==}
        case W.PSto{l}:
          {==}
    case W.PIn{q}:
      {==}
    case W.PEnd{}:
      {==}
    case W.PHead{}:
      {==}
    case W.PHuf{h}:
      {==}
    case W.PSto{l}:
      {==}

def INQ(m: Bool, ph: W.Ph) -> {C.in_mem(m, ph) == (ph, hdm(m, ph)) : W.Ph & Bool}:
  match m:
    case True{}:
      Lf.INM(ph)
    case False{}:
      INF(ph)

# the place once in_mem is known
def PLS(-at: Rr.At, -st: Rr.Rs, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32, -m: Bool, +i: {C.in_mem(m, ph) == (ph, hdm(m, ph)) : W.Ph & Bool}, +hm: {m == amem(at) : Bool}) -> {C.pp3((st, Lr.isgo(st)), at, C.in_mem(m, ph), D.Br{a, bp, n, buf, bc}, o, pos, last, crc, cnt, total, from, eofr, em, oc, base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(st)} : C.Pp}:
  %hm : {C.pp3((st, Lr.isgo(st)), at, C.in_mem(m, ph), D.Br{a, bp, n, buf, bc}, o, pos, last, crc, cnt, total, from, eofr, em, oc, base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(_, ph), Bool.not(last)), Lr.isgo(st)} : C.Pp}
  %Equal.sym(W.Ph & Bool, C.in_mem(m, ph), (ph, hdm(m, ph)), i) : {C.pp3((st, Lr.isgo(st)), at, _, D.Br{a, bp, n, buf, bc}, o, pos, last, crc, cnt, total, from, eofr, em, oc, base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(m, ph), Bool.not(last)), Lr.isgo(st)} : C.Pp}
  {==}

# Exported: the chain's place
def PLC(at: Rr.At, st: Rr.Rs, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32) -> {C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, base) == C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(st)} : C.Pp}:
  match at:
    case Rr.AMem{+seen}:
      match st:
        case Rr.RGo{}:
          PLS(Rr.AMem{seen}, Rr.RGo{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
        case Rr.RFull{}:
          PLS(Rr.AMem{seen}, Rr.RFull{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
        case Rr.RIn{}:
          PLS(Rr.AMem{seen}, Rr.RIn{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
        case Rr.RDone{}:
          PLS(Rr.AMem{seen}, Rr.RDone{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
        case Rr.RBadCrc{}:
          PLS(Rr.AMem{seen}, Rr.RBadCrc{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
        case Rr.RBadSize{}:
          PLS(Rr.AMem{seen}, Rr.RBadSize{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
        case Rr.RBadData{}:
          PLS(Rr.AMem{seen}, Rr.RBadData{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, True{}, INQ(True{}, ph), {==})
    case Rr.ATrl{}:
      match st:
        case Rr.RGo{}:
          PLS(Rr.ATrl{}, Rr.RGo{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RFull{}:
          PLS(Rr.ATrl{}, Rr.RFull{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RIn{}:
          PLS(Rr.ATrl{}, Rr.RIn{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RDone{}:
          PLS(Rr.ATrl{}, Rr.RDone{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadCrc{}:
          PLS(Rr.ATrl{}, Rr.RBadCrc{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadSize{}:
          PLS(Rr.ATrl{}, Rr.RBadSize{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadData{}:
          PLS(Rr.ATrl{}, Rr.RBadData{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
    case Rr.AHdr{}:
      match st:
        case Rr.RGo{}:
          PLS(Rr.AHdr{}, Rr.RGo{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RFull{}:
          PLS(Rr.AHdr{}, Rr.RFull{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RIn{}:
          PLS(Rr.AHdr{}, Rr.RIn{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RDone{}:
          PLS(Rr.AHdr{}, Rr.RDone{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadCrc{}:
          PLS(Rr.AHdr{}, Rr.RBadCrc{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadSize{}:
          PLS(Rr.AHdr{}, Rr.RBadSize{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadData{}:
          PLS(Rr.AHdr{}, Rr.RBadData{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
    case Rr.AFirst{}:
      match st:
        case Rr.RGo{}:
          PLS(Rr.AFirst{}, Rr.RGo{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RFull{}:
          PLS(Rr.AFirst{}, Rr.RFull{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RIn{}:
          PLS(Rr.AFirst{}, Rr.RIn{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RDone{}:
          PLS(Rr.AFirst{}, Rr.RDone{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadCrc{}:
          PLS(Rr.AFirst{}, Rr.RBadCrc{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadSize{}:
          PLS(Rr.AFirst{}, Rr.RBadSize{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadData{}:
          PLS(Rr.AFirst{}, Rr.RBadData{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
    case Rr.AScan{+flg, +hp}:
      match st:
        case Rr.RGo{}:
          PLS(Rr.AScan{flg, hp}, Rr.RGo{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RFull{}:
          PLS(Rr.AScan{flg, hp}, Rr.RFull{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RIn{}:
          PLS(Rr.AScan{flg, hp}, Rr.RIn{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RDone{}:
          PLS(Rr.AScan{flg, hp}, Rr.RDone{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadCrc{}:
          PLS(Rr.AScan{flg, hp}, Rr.RBadCrc{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadSize{}:
          PLS(Rr.AScan{flg, hp}, Rr.RBadSize{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})
        case Rr.RBadData{}:
          PLS(Rr.AScan{flg, hp}, Rr.RBadData{}, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, False{}, INQ(False{}, ph), {==})

def dn(p: C.Pp, +stop: U32) -> Bool:
  match p:
    case C.Pp{c, +q, +at, +go}:
      Bool.or(Bool.not(go), Bool.and(at, U32.is_le(stop, q)))

def pc(p: C.Pp) -> C.Ch:
  match p:
    case C.Pp{c, +q, +at, +go}:
      c

# its bit position is before its view
def stk(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n, +buf, +bc}:
                  Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc))

# The reader's bytes
# ------------------

def ENV.hE(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q)) -> {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}:
  match env:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      a4

def PLE(eof: Bool, +I: Nat, +N: Nat, +P: Nat, +L: Nat, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), L)) == True{} : Bool}, +h1: {Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == False{} : Bool}, +h2: {Nat.is_lt(Nat.add(12n, Nat.add(I, P)), 1n+Nat.add(L, 8n)) == True{} : Bool}) -> {Nat.is_lt(P, 1n+N) == True{} : Bool}:
  match eof:
    case False{}:
      Nt.nlt.le(P, N, h1)
    case True{}:
      +e1 = Equal.trans(Nat, Nat.add(L, 8n), Nat.add(8n, L), Nat.add(8n, Nat.add(I, N)), Arr.C4.Nat.add_comm(L, 8n), Equal.cong(Nat, Nat, k => 8n+k, L, Nat.add(I, N), Equal.sym(Nat, Nat.add(I, N), L, Pk.eq.true(Nat.add(I, N), L, hE))))
      Nt.nlt.le(P, N, Ge.CNL(I, N, P, Nt.le.nlt(Nat.add(I, P), Nat.add(I, N), Nt.lt.k(4n, Nat.add(I, P), 1n+Nat.add(I, N), Nt.le.rwb(Nat.add(12n, Nat.add(I, P)), Nat.add(L, 8n), Nat.add(8n, Nat.add(I, N)), e1, h2)))))

# in a member: the reader's next byte is in the view or at its end; elsewhere:
# at no block boundary
def zbp(zz: W.Wz) -> U32:
  match zz:
    case W.Wz{br, o, +pos, ph, +last}:
      match br:
        case D.Br{a, +bp, +n, +buf, +bc}:
          bp

def ATF(at: Rr.At, zz: W.Wz, +stop: U32, +N: Nat) -> Data:
  match at:
    case Rr.AMem{+seen}:
      {Nat.is_lt(U32.to_nat(zbp(zz)), 1n+N) == True{} : Bool}
    case _:
      {Sm.atb(zz, stop) == False{} : Bool}

def AF.RM(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, h: R4.RM(K, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(U32.to_nat(zbp(zz)), 1n+N) == True{} : Bool}:
  match h:
    case (+os, +q0):
      match q0:
        case (+pos, +q1):
          match q1:
            case (+s, +q2):
              match q2:
                case (+done, +q3):
                  match q3:
                    case (+D, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+pad, +q8):
                                      match q8:
                                        case (+B, +q9):
                                          match q9:
                                            case (+k, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  match q15:
                                                                    case (+h16, +q16):
                                                                      match q16:
                                                                        case (+h17, +q17):
                                                                          match q17:
                                                                            case (+h18, +q18):
                                                                              match q18:
                                                                                case (+h19, +q19):
                                                                                  match q19:
                                                                                    case (+h20, +q20):
                                                                                      match q20:
                                                                                        case (+h21, +q21):
                                                                                          match q21:
                                                                                            case (+h22, +q22):
                                                                                              match q22:
                                                                                                case (+h23, +q23):
                                                                                                  match q23:
                                                                                                    case (+h24, +q24):
                                                                                                      match q24:
                                                                                                        case (+h25, +q25):
                                                                                                          match q25:
                                                                                                            case (+h26, +q26):
                                                                                                              %Equal.sym(W.Wz, zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), h11) : {Nat.is_lt(U32.to_nat(zbp(_)), 1n+N) == True{} : Bool}
                                                                                                              %Equal.sym(Nat, U32.to_nat(Hb.rpos(Ws.srd(s))), Hb.rP(Ws.srd(s)), Hb.ri.P(Ws.srd(s), Ws.INV.R(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, s, h15))) : {Nat.is_lt(_, 1n+N) == True{} : Bool}
                                                                                                              PLE(eof, I, N, Hb.rP(Ws.srd(s)), Pk.lenn(z), hE, Ws.INV.P(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, s, h15), Dc.VB(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), Wm.menc(Ws.smod(s)), Gb.TM(pad, List.drop(&2, U32, z, B), z), Ws.INV.V(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, s, h15), h17, Hb.ri.c33(Ws.srd(s), Ws.INV.R(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, s, h15))))

def AF.RT(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +stop: U32, h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Sm.atb(zz, stop) == False{} : Bool}:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      match q8:
                                        case (+h9, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  match q15:
                                                                    case (+h16, +q16):
                                                                      match q16:
                                                                        case (+h17, +q17):
                                                                          match q17:
                                                                            case (+h18, +q18):
                                                                              match q18:
                                                                                case (+h19, +q19):
                                                                                  %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), h8) : {Sm.atb(_, stop) == False{} : Bool}
                                                                                  {==}

def AF.RH(+K: R4.Km, -zz: W.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +stop: U32, h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Sm.atb(zz, stop) == False{} : Bool}:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+Y, +q5):
                          match q5:
                            case (+orest, +q6):
                              match q6:
                                case (+h7, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      match q8:
                                        case (+h9, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), h7) : {Sm.atb(_, stop) == False{} : Bool}
                                                                  {==}

def AF.RS(+K: R4.Km, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +stop: U32, h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Sm.atb(zz, stop) == False{} : Bool}:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+X, +q5):
                          match q5:
                            case (+R, +q6):
                              match q6:
                                case (+o, +q7):
                                  match q7:
                                    case (+tl, +q8):
                                      match q8:
                                        case (+o2, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  match q15:
                                                                    case (+h16, +q16):
                                                                      match q16:
                                                                        case (+h17, +q17):
                                                                          match q17:
                                                                            case (+h18, +q18):
                                                                              match q18:
                                                                                case (+h19, +q19):
                                                                                  match q19:
                                                                                    case (+h20, +q20):
                                                                                      match q20:
                                                                                        case (+h21, +q21):
                                                                                          match q21:
                                                                                            case (+h22, +q22):
                                                                                              %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), h10) : {Sm.atb(_, stop) == False{} : Bool}
                                                                                              {==}

def AF(+K: R4.Km, at: Rr.At, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +stop: U32, h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> ATF(at, zz, stop, N):
  match at:
    case Rr.AMem{+seen}:
      AF.RM(K, zz, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, hE, h)
    case Rr.ATrl{}:
      AF.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, stop, h)
    case Rr.AHdr{}:
      AF.RH(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, stop, h)
    case Rr.AFirst{}:
      AF.RH(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, stop, h)
    case Rr.AScan{+flg, +hp}:
      AF.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, stop, h)

# The step
# --------

# the sizes: the view and its place in the input below 2^v bytes, the stop in
# or past the view

def HY(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32) -> Data:
  Sigma<&2, &2, As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), _ => Sigma<&2, &2, Lr.CF(P, e, lim, Q), _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(2n+v, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, _ => {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}>>>>>>>

def HY.env(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q):
  match x:
    case (+a0, +b0):
      a0

def HY.cf(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> Lr.CF(P, e, lim, Q):
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          a1

def HY.hW(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              a2

def HY.hNU(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  a3

def HY.hK(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      a4

def HY.hv(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> {Nat.is_lt(2n+v, 32n) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          a5

def HY.hB(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          match b5:
                            case (+a6, +b6):
                              a6

def HY.ht(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +x: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)) -> {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          match b5:
                            case (+a6, +b6):
                              b6

# the reader's windows, and the bytes put out, as data
type Zf is Data:
  ZM{os: List<&2, U32>, pos: U32, s: Ws.Sp, k: Ws.Sk}
  ZB{p: U32, os: List<&2, U32>, pos: U32}

type Od is Data:
  Od{y: Arr.D.BT, s: U32, l: U32}

def zd(+x: Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> W.Wz:
  match x:
    case ZM{+os, +pos, +s, +k}:
      Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k)
    case ZB{+p, +os, +pos}:
      Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos)

def ocd(+l: List<&2, Od>) -> List<&1, C.Oc>:
  match l:
    case Nil{}:
      []
    case Con{+o, +t}:
      match o:
        case Od{+y, +s, +l1}:
          Con{C.Oc{Arr.AR.toArr(y), s, l1}, ocd(t)}

def OCE1(-a: Array<U32>, +s: U32, +l1: U32, -t: List<&1, C.Oc>, +y: Arr.D.BT, +ea: {a == Arr.AR.toArr(y) : Array<U32>}, r: Sigma<&2, &2, List<&2, Od>, l => {t == ocd(l) : List<&1, C.Oc>}>) -> Sigma<&2, &2, List<&2, Od>, l => {Con{C.Oc{a, s, l1}, t} == ocd(l) : List<&1, C.Oc>}>:
  match r:
    case (+l, +et):
      (Con{Od{y, s, l1}, l}, (%Equal.sym(Array<U32>, a, Arr.AR.toArr(y), ea) : {Con{C.Oc{_, s, l1}, t} == Con{C.Oc{Arr.AR.toArr(y), s, l1}, ocd(l)} : List<&1, C.Oc>}; %Equal.sym(List<&1, C.Oc>, t, ocd(l), et) : {Con{C.Oc{Arr.AR.toArr(y), s, l1}, _} == Con{C.Oc{Arr.AR.toArr(y), s, l1}, ocd(l)} : List<&1, C.Oc>}; {==}))

def OCE(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>, h: Lr.OU(oc, W, Wb)) -> Sigma<&2, &2, List<&2, Od>, l => {oc == ocd(l) : List<&1, C.Oc>}>:
  match oc:
    case Nil{}:
      ([], {==})
    case Con{o, t}:
      match o:
        case C.Oc{a, +s, +l1}:
          match h:
            case (+y, +h0):
              match h0:
                case (+ey, +h1):
                  match h1:
                    case (+Y, +h2):
                      match h2:
                        case (+o0, +h3):
                          match h3:
                            case (+W0, +h4):
                              match h4:
                                case (+ea, +h5):
                                  match h5:
                                    case (+x1, +h6):
                                      match h6:
                                        case (+x2, +h7):
                                          match h7:
                                            case (+x3, +h8):
                                              match h8:
                                                case (+x4, +h9):
                                                  OCE1(a, s, l1, t, y, ea, OCE(t, W0, Wb, h9))

def ZE.RM(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RM(K, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Zf, x => {zz == zd(x, d, z, I, N, n, e) : W.Wz}>:
  match h:
    case (+os, +q0):
      match q0:
        case (+pos, +q1):
          match q1:
            case (+s, +q2):
              match q2:
                case (+done, +q3):
                  match q3:
                    case (+D, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+pad, +q8):
                                      match q8:
                                        case (+B, +q9):
                                          match q9:
                                            case (+k, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  (ZM{os, pos, s, k}, h11)

def ZE.RT(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Zf, x => {zz == zd(x, d, z, I, N, n, e) : W.Wz}>:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      (ZB{p, os, pos}, h8)

def ZE.RH(+K: R4.Km, -zz: W.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Zf, x => {zz == zd(x, d, z, I, N, n, e) : W.Wz}>:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+Y, +q5):
                          match q5:
                            case (+orest, +q6):
                              match q6:
                                case (+h7, +q7):
                                  (ZB{p, os, pos}, h7)

def ZE.RS(+K: R4.Km, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Zf, x => {zz == zd(x, d, z, I, N, n, e) : W.Wz}>:
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+X, +q5):
                          match q5:
                            case (+R, +q6):
                              match q6:
                                case (+o, +q7):
                                  match q7:
                                    case (+tl, +q8):
                                      match q8:
                                        case (+o2, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              (ZB{p, os, pos}, h10)

def ZE(+K: R4.Km, at: Rr.At, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Zf, x => {zz == zd(x, d, z, I, N, n, e) : W.Wz}>:
  match at:
    case Rr.AMem{+seen}:
      ZE.RM(K, zz, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.ATrl{}:
      ZE.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AHdr{}:
      ZE.RH(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AFirst{}:
      ZE.RH(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AScan{+flg, +hp}:
      ZE.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)

# a boundary at or past the view's stop: the chain stands at or past the
# input's, or before its view
def DNK(k: Bool, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32, +N: Nat, +v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +stop: U32, +ht: {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(bp), 1n+N) == True{} : Bool},
    +h: {Bool.and(Bool.not(last), U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32))) == True{} : Bool}, +ek: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == k : Bool}) -> {Bool.or(Bool.and(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))), Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc))) == True{} : Bool}:
  match k:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)), True{}, ek) : {Bool.or(Bool.and(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))), _) == True{} : Bool}
      Lr.ORT(Bool.and(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))))
    case False{}:
      Cs2.ORE(Bool.and(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))), Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)), Arr.BP.and.mk(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32)), Arr.BP.and.l(Bool.not(last), U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32)), h),
        STOPQ(v, hv, bp, base, bc, stop, Nt.le.lt(Nat.add(U32.to_nat(bp), U32.to_nat(base)), Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v), Nt.add.le.l(U32.to_nat(bp), N, U32.to_nat(base), hN), hB), ek, ht, Arr.BP.and.r(Bool.not(last), U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32)), h))))

def DNB(at: Rr.At, ph: W.Ph, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32, +N: Nat, +v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +stop: U32, +ht: {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}, hf: ATF(at, W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32), N), +h: {Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)) == True{} : Bool}) -> {Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      match ph:
        case W.PHead{}:
          DNK(Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)), a, bp, n, buf, bc, o, pos, W.PHead{}, last, crc, cnt, total, from, eofr, em, oc, base, N, v, hv, hB, stop, ht, hf, h, {==})
        case W.PFull{q}:
          Arr.C1.Bool.clash.ft({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PFull{q}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PFull{q}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, h)
        case W.PIn{q}:
          Arr.C1.Bool.clash.ft({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PIn{q}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PIn{q}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, h)
        case W.PEnd{}:
          Arr.C1.Bool.clash.ft({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PEnd{}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PEnd{}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, h)
        case W.PHuf{h0}:
          Arr.C1.Bool.clash.ft({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PHuf{h0}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PHuf{h0}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, h)
        case W.PSto{l0}:
          Arr.C1.Bool.clash.ft({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PSto{l0}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, W.PSto{l0}, last}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, h)
    case Rr.ATrl{}:
      Arr.C1.Bool.clash.tf({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.ATrl{}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.ATrl{}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, Equal.trans(Bool, True{}, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), False{}, Equal.sym(Bool, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), True{}, h), hf))
    case Rr.AHdr{}:
      Arr.C1.Bool.clash.tf({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.AHdr{}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.AHdr{}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, Equal.trans(Bool, True{}, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), False{}, Equal.sym(Bool, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), True{}, h), hf))
    case Rr.AFirst{}:
      Arr.C1.Bool.clash.tf({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.AFirst{}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.AFirst{}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, Equal.trans(Bool, True{}, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), False{}, Equal.sym(Bool, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), True{}, h), hf))
    case Rr.AScan{+flg, +hp}:
      Arr.C1.Bool.clash.tf({Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.AScan{flg, hp}, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Rr.AScan{flg, hp}, eofr, Rr.RGo{}}, em, oc})) == True{} : Bool}, Equal.trans(Bool, True{}, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), False{}, Equal.sym(Bool, Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)), True{}, h), hf))

# Exported: what a step from |G| + pos = L bytes put out and measure m gives
def ONR(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c5: C.Ch, c6: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +L: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Lr.CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m2), _ => {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(Lr.cps(c6), Pk.lenn(G)))), Bool.or(dn(C.place(c4, base), stop), stk(c5))) == True{} : Bool}>>

def WFE(-zz: W.Wz, +from: U32, +G: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, h: Lr.WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim)) -> {from == Ln.wp(zz) : U32}:
  match h:
    case (+os, +h0):
      match h0:
        case (+x0, +h1):
          match h1:
            case (+x1, +h2):
              match h2:
                case (+ef, +h3):
                  ef

def PR1(-b: Bool, +m: Nat, +m2: Nat, +L: Nat, +f2: Nat, +G: List<&2, U32>, +h: {Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))) == True{} : Bool}) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b) == True{} : Bool}:
  Cs2.ORE(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b, h)

def PR3(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Nt.lt.addl.inv(k, a, b, (%Arr.C4.Nat.add_comm(a, k) : {Nat.is_lt(_, Nat.add(k, b)) == True{} : Bool}; %Arr.C4.Nat.add_comm(b, k) : {Nat.is_lt(Nat.add(a, k), _) == True{} : Bool}; h))

def PR2(+from: Nat, +f2: Nat, +lim: Nat, +P: Nat, +hP: {Nat.is_lt(from, 1n+P) == True{} : Bool}, +hl: {Nat.is_lt(Nat.add(P, 258n), 1n+lim) == True{} : Bool}, +ew: {Nat.is_lt(lim, Nat.add(f2, 258n)) == True{} : Bool}) -> {Nat.is_lt(from, f2) == True{} : Bool}:
  +h1 = Nt.le.lt(Nat.add(P, 258n), lim, Nat.add(f2, 258n), hl, ew)
  Nt.le.lt(from, P, f2, hP, PR3(258n, P, f2, h1))

# the measure fell, or the window filled up, or the reader is at a boundary
def PROG(a: Bool, q: Bool, f: Bool, t: Bool, -b: Bool, +m: Nat, +m2: Nat, +L: Nat, +f2: Nat, +G: List<&2, U32>, +from: Nat, +lim: Nat, +P: Nat, +eL: {Nat.add(from, Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(from, 1n+P) == True{} : Bool}, +hl: {Nat.is_lt(Nat.add(P, 258n), 1n+lim) == True{} : Bool}, +hf: {Nat.is_lt(f2, from) == False{} : Bool},
    +ea: {Nat.is_lt(m2, m) == a : Bool}, +eq: {Nat.is_eq(m2, m) == q : Bool}, +ew: {Nat.is_lt(lim, Nat.add(f2, 258n)) == f : Bool}, +et: {Bool.or(Bool.not(t), b) == True{} : Bool}, +h: {Bool.or(a, Bool.and(q, Bool.or(f, t))) == True{} : Bool}) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b) == True{} : Bool}:
  match a:
    case True{}:
      PR1(b, m, m2, L, f2, G, Nt.lt.add2(m2, m, L, Nat.add(f2, Pk.lenn(G)), ea, (%eL : {Nat.is_lt(_, 1n+Nat.add(f2, Pk.lenn(G))) == True{} : Bool}; Nt.add.le.l(from, f2, Pk.lenn(G), Nt.nlt.le(from, f2, hf)))))
    case False{}:
      match q:
        case False{}:
          Arr.C1.Bool.clash.ft({Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b) == True{} : Bool}, h)
        case True{}:
          match f:
            case True{}:
              PR1(b, m, m2, L, f2, G, (%Equal.sym(Nat, m2, m, Pk.eq.true(m2, m, eq)) : {Nat.is_lt(Nat.add(_, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))) == True{} : Bool}; Nt.lt.addl(m, L, Nat.add(f2, Pk.lenn(G)), (%eL : {Nat.is_lt(_, Nat.add(f2, Pk.lenn(G))) == True{} : Bool}; Nt.lt.add2(from, f2, Pk.lenn(G), Pk.lenn(G), PR2(from, f2, lim, P, hP, hl, ew), Nt.le.refl(Pk.lenn(G)))))))
            case False{}:
              match t:
                case True{}:
                  (%Equal.sym(Bool, b, True{}, et) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), _) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G))))))
                case False{}:
                  Arr.C1.Bool.clash.ft({Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b) == True{} : Bool}, h)

# a step's result: live
def OGL(-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +m2: Nat, +from0: U32, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from0)) == False{} : Bool}, +ra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m2),
    +g: {Sm.PG(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}, +t: Bool, +eat: {Sm.atb(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)) == t : Bool}, +eph: {Bool.or(Bool.not(t), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}:
  +efp = WFE(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, from, G, out, d, z, I, N, n, e, lim, Lr.WFL(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m2, ra))
  PROG(Nat.is_lt(m2, m), Nat.is_eq(m2, m), Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), t, Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc})), m, m2, L, U32.to_nat(pos), G, U32.to_nat(from0), U32.to_nat(lim), P, eL, hP, Lr.CF.hL(P, e, lim, Q, HY.cf(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy)), hp, {==}, {==}, {==}, eph,
    (%eat : {Bool.or(Nat.is_lt(m2, m), Bool.and(Nat.is_eq(m2, m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), _))) == True{} : Bool}; %efp : {Bool.or(Nat.is_lt(m2, m), Bool.and(Nat.is_eq(m2, m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(_), 258n)), Sm.atb(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32))))) == True{} : Bool}; g))

def ATB(t: Bool, at: Rr.At, ph: W.Ph, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +N: Nat, +v: Nat, +base: U32, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +stop: U32, +ht: {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}, hf: ATF(at, W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32), N), +et: {Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)) == t : Bool}) -> {Bool.or(Bool.not(t), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}:
  match t:
    case True{}:
      DNB(at, ph, a, bp, n, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, base, N, v, hv, hB, stop, ht, hf, et)
    case False{}:
      {==}

def ATC(at: Rr.At, ph: W.Ph, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +N: Nat, +v: Nat, +base: U32, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +stop: U32, +ht: {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool}, hf: ATF(at, W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32), N)) -> Sigma<&2, &2, Bool, t => Sigma<&2, &2, {Sm.atb(W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)) == t : Bool}, _ => {Bool.or(Bool.not(t), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}>>:
  match at:
    case Rr.AMem{+seen}:
      match ph:
        case W.PHead{}:
          (Bool.and(Bool.not(last), U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32))), ({==}, ATB(Bool.and(Bool.not(last), U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32))), Rr.AMem{seen}, W.PHead{}, a, bp, n, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, N, v, base, hv, hB, stop, ht, hf, {==})))
        case W.PFull{q}:
          (False{}, ({==}, {==}))
        case W.PIn{q}:
          (False{}, ({==}, {==}))
        case W.PEnd{}:
          (False{}, ({==}, {==}))
        case W.PHuf{h0}:
          (False{}, ({==}, {==}))
        case W.PSto{l0}:
          (False{}, ({==}, {==}))
    case Rr.ATrl{}:
      (False{}, (hf, {==}))
    case Rr.AHdr{}:
      (False{}, (hf, {==}))
    case Rr.AFirst{}:
      (False{}, (hf, {==}))
    case Rr.AScan{+flg, +hp}:
      (False{}, (hf, {==}))

def OGP1(-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +m2: Nat, +from0: U32, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from0)) == False{} : Bool}, +ra: R4.RA(K, Lr.pa(p), W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m2), +gp: {Cs2.gp(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}, at: Sigma<&2, &2, Bool, t => Sigma<&2, &2, {Sm.atb(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, (stop - (base << 3n) : U32)) == t : Bool}, _ => {Bool.or(Bool.not(t), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}>>) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}:
  match at:
    case (+t, +h0):
      match h0:
        case (+eat, +eph):
          OGL(a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, Lr.pa(p), eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, m2, from0, eL, hP, hp, ra, gp, t, eat, eph)



def OGP(-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +m2: Nat, +from0: U32, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from0)) == False{} : Bool}, +ra: R4.RA(K, Lr.pa(p), W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m2), +gp: {Cs2.gp(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}:
  OGP1(a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, m2, from0, eL, hP, hp, ra, gp, ATC(Lr.pa(p), ph, a, bp, n1, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, N, v, base, HY.hv(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), HY.hB(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), stop, HY.ht(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy),
       AF(K, Lr.pa(p), W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m2, ENV.hE(z, I, N, n, d, eof, e, lim, Q, HY.env(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy)), (stop - (base << 3n) : U32), ra)))

def OGQ(-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +m2: Nat, +from0: U32, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from0)) == False{} : Bool}, +ra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m2), +gp: {Cs2.gp(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}, pp: Sigma<&2, &2, Lr.Pl, p => {at == Lr.pa(p) : Rr.At}>) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}:
  match pp:
    case (+p, +ep):
      %Equal.sym(Rr.At, at, Lr.pa(p), ep) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}
      OGP(a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, m2, from0, eL, hP, hp, (%ep : R4.RA(K, _, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m2); ra), (%ep : {Cs2.gp(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, _, eofr, Rr.RGo{}}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}; gp))

def OGR(-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +m2: Nat, +from0: U32, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from0)) == False{} : Bool}, ri: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m2), +gp: {Cs2.gp(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}) -> {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}))) == True{} : Bool}:
  match ri:
    case (+ef, +r1):
      match r1:
        case (+sk, +ra):
          OGQ(a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, m2, from0, eL, hP, hp, ra, gp, Lr.PA(at))

def ONG2(-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eofr: Bool, st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +from0: U32, +hem: {Nat.is_lt(U32.to_nat(from0), U32.to_nat(em)) == False{} : Bool}, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +ho: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), +hp: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(from0)) == False{} : Bool}, +m2: Nat, +ri: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m2), +gp: {Cs2.gp(Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}) -> ONR(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, L, m):
  match st:
    case Rr.RGo{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), OGR(a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, m2, from0, eL, hP, hp, ri, gp)))
    case Rr.RFull{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RFull{}}, em, oc}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RFull{}}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(Rr.RFull{})}, PLC(at, Rr.RFull{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RFull{}}, em, oc}))) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
    case Rr.RIn{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RIn{}}, em, oc}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RIn{}}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(Rr.RIn{})}, PLC(at, Rr.RIn{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RIn{}}, em, oc}))) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
    case Rr.RDone{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(Rr.RDone{})}, PLC(at, Rr.RDone{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}))) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
    case Rr.RBadCrc{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadCrc{}}, em, oc}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadCrc{}}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(Rr.RBadCrc{})}, PLC(at, Rr.RBadCrc{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadCrc{}}, em, oc}))) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
    case Rr.RBadSize{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadSize{}}, em, oc}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadSize{}}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(Rr.RBadSize{})}, PLC(at, Rr.RBadSize{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadSize{}}, em, oc}))) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
    case Rr.RBadData{}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadData{}}, em, oc}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadData{}}, em, oc}, (((bp + base) << 3n) - bc : U32), Bool.and(hdm(amem(at), ph), Bool.not(last)), Lr.isgo(Rr.RBadData{})}, PLC(at, Rr.RBadData{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)) : {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadData{}}, em, oc}))) == True{} : Bool}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
def ONG1(r: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +from0: U32, +hem: {Nat.is_lt(U32.to_nat(from0), U32.to_nat(em)) == False{} : Bool}, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +ho: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), +hp: {Nat.is_lt(U32.to_nat(Ln.rpos(r)), U32.to_nat(from0)) == False{} : Bool}, +m2: Nat, +ri: R4.RI(K, r, d, z, I, N, n, eof, e, lim, Q, G, out, m2), +gp: {Cs2.gp(r, lim, (stop - (base << 3n) : U32), m2, m) == True{} : Bool}) -> ONR(C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, L, m):
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
      match zz:
        case W.Wz{br, o, +pos, ph, +last}:
          match br:
            case D.Br{a, +bp, +n1, +buf, +bc}:
              ONG2(a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, from0, hem, eL, hP, ho, hp, m2, ri, gp)

# a step's result, from a window of at most P bytes
def ONG(r: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +L: Nat, +m: Nat, +from0: U32, +hem: {Nat.is_lt(U32.to_nat(from0), U32.to_nat(em)) == False{} : Bool}, +eL: {Nat.add(U32.to_nat(from0), Pk.lenn(G)) == L : Nat}, +hP: {Nat.is_lt(U32.to_nat(from0), 1n+P) == True{} : Bool}, +ho: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), h: Ln.CSX(K, r, r, r, r, d, z, I, N, n, eof, e, lim, Q, G, out, (stop - (base << 3n) : U32), m, from0)) -> ONR(C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, C.Ch{r, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, L, m):
  match h:
    case (+h0, +hp):
      match h0:
        case (+m2, +h1):
          match h1:
            case (+ri, +h2):
              match h2:
                case (+nf, +gp):
                  ONG1(r, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, L, m, from0, hem, eL, hP, ho, hp, m2, ri, gp)

