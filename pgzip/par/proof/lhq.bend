# Where a round leaves the chain's bits (PAR-PLAN.md 10): at the round's
# end (dn at the region's stop 8 inb, not stk, not RFull), the chain's bit
# position is at or past the next view's first byte inb, the hq that lswp's
# SWP takes: 8 bp >= bc + 8 (inb - base). Live: from dn (at a boundary at or
# past the stop); RIn: from its bytes left (fewer than 1024, the view
# 1027 bytes past inb unless at the input's end); RDone: from bp = N and
# bc = 0. Written by gen_lhq.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lswp.bend as Lsw
import ./lnfl.bend as Lnf

# Arithmetic
# ----------

def ANDL(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, h)

def ANDR(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Nt.clash.ft({b == True{} : Bool}, h)

def NOTT(+b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# k + a <= k + b gives a <= b
def CANL(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(k, a), 1n+Nat.add(k, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      CANL(p, a, b, h)

# N - b < K gives N < b + K
def SUBL(+b: Nat, +N: Nat, +K: Nat, +h: {Nat.is_lt(Nat.sub(N, b), K) == True{} : Bool}) -> {Nat.is_lt(N, Nat.add(b, K)) == True{} : Bool}:
  match b N:
    case 0n 0n:
      h
    case 0n 1n+(+x):
      h
    case 1n+(+y) 0n:
      {==}
    case 1n+(+y) 1n+(+x):
      SUBL(y, x, K, h)

# N - b < K and A + K <= N give A < b
def SUBG(+b: Nat, +N: Nat, +K: Nat, +A: Nat, +h1: {Nat.is_lt(Nat.sub(N, b), K) == True{} : Bool}, +h2: {Nat.is_lt(N, Nat.add(A, K)) == False{} : Bool}) -> {Nat.is_lt(A, b) == True{} : Bool}:
  match b N:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(A, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, Nat.add(A, K)), True{}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(A, K)), False{}, h2), Nt.lt.le(K, 0n, Nat.add(A, K), h1, Nt.le.addl(A, K))))
    case 0n 1n+(+x):
      Nt.clash.ft({Nat.is_lt(A, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+x, Nat.add(A, K)), True{}, Equal.sym(Bool, Nat.is_lt(1n+x, Nat.add(A, K)), False{}, h2), Nt.lt.le(K, 1n+x, Nat.add(A, K), h1, Nt.le.addl(A, K))))
    case 1n+(+y) 0n:
      Nt.clash.ft({Nat.is_lt(A, 1n+y) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, Nat.add(A, K)), True{}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(A, K)), False{}, h2), Nt.lt.le(K, 0n, Nat.add(A, K), h1, Nt.le.addl(A, K))))
    case 1n+(+y) 1n+(+x):
      match A:
        case 0n:
          {==}
        case 1n+(+a):
          SUBG(y, x, K, a, h1, h2)

# d8 keeps <=
def D8M(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(a), 1n+Ta.d8(b)) == True{} : Bool}:
  Nt.DM(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)), Nt.DM(Nat.double(a), Nat.double(b), Nt.DM(a, b, h)))


# live: the stop 8 inb at or before the boundary 8 (bp + base) - bc
def ARG(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +bp: U32, +base: U32, +bc: U32, +inb: U32, +Sx: Nat, +N: Nat, +hBp: {Nat.is_lt(U32.to_nat(bp), 1n+N) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hle: {U32.is_le((inb << 3n : U32), (((bp + base) << 3n) - bc : U32)) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}:
  +g = U32.to_nat(base)
  +B = Ta.d8(U32.to_nat(bp))
  +c = U32.to_nat(bc)
  +s = Ta.d8(Sx)
  +g8 = Ta.d8(g)
  +qn = U32.to_nat((((bp + base) << 3n) - bc : U32))
  +ein = Equal.trans(Nat, Nat.add(g, Sx), Nat.add(g, U32.to_nat((inb - base : U32))), U32.to_nat(inb), Equal.cong(Nat, Nat, k => Nat.add(g, k), Sx, U32.to_nat((inb - base : U32)), Equal.sym(Nat, U32.to_nat((inb - base : U32)), Sx, hs)), Lp.SUBN(base, inb, hib))
  +hgN = Nt.lt.rw(Nat.add(g, N), Nat.add(N, g), Arr.AR.P2(v), Arr.C4.Nat.add_comm(g, N), hB)
  +hinb = Nt.le.lt(U32.to_nat(inb), Nat.add(g, N), Arr.AR.P2(v), Nt.le.rw(U32.to_nat(inb), Nat.add(g, Sx), Nat.add(g, N), Equal.sym(Nat, Nat.add(g, Sx), U32.to_nat(inb), ein), Nt.add.le.r(g, Sx, N, hSN)), hgN)
  +est = Lp.SH3(v, hv, inb, hinb)
  +hbg = Nt.le.lt(Nat.add(U32.to_nat(bp), g), Nat.add(N, g), Arr.AR.P2(v), Nt.add.le.l(U32.to_nat(bp), N, g, hBp), hB)
  +ex = Lp.ADV8(v, hv, bp, base, (bp + base : U32), {==}, hbg)
  +hcX = Nt.le.flip(c, U32.to_nat(((bp + base) << 3n : U32)), Nt.le.rwb(c, Nat.add(B, g8), U32.to_nat(((bp + base) << 3n : U32)), Equal.sym(Nat, U32.to_nat(((bp + base) << 3n : U32)), Nat.add(B, g8), ex), Nt.le.trans(c, B, Nat.add(B, g8), Nt.nlt.le(c, B, hsk), Nt.le.addr(B, g8))))
  +eq = Lp.SUBN(bc, ((bp + base) << 3n : U32), hcX)
  +s0 = Lz.ule.nat((inb << 3n : U32), (((bp + base) << 3n) - bc : U32), hle)
  +s1 = Nt.le.rw(Ta.d8(U32.to_nat(inb)), U32.to_nat((inb << 3n : U32)), qn, Equal.sym(Nat, U32.to_nat((inb << 3n : U32)), Ta.d8(U32.to_nat(inb)), est), s0)
  +s2 = Nt.le.rw(Ta.d8(Nat.add(g, Sx)), Ta.d8(U32.to_nat(inb)), qn, Equal.cong(Nat, Nat, k => Ta.d8(k), Nat.add(g, Sx), U32.to_nat(inb), ein), s1)
  +s3 = Nt.le.rw(Nat.add(g8, s), Ta.d8(Nat.add(g, Sx)), qn, Equal.sym(Nat, Ta.d8(Nat.add(g, Sx)), Nat.add(g8, s), Ta.d8.add(g, Sx)), s2)
  +s4 = Nt.add.le.r(c, Nat.add(g8, s), qn, s3)
  +s5 = Nt.le.rwb(Nat.add(c, Nat.add(g8, s)), Nat.add(c, qn), Nat.add(B, g8), Equal.trans(Nat, Nat.add(c, qn), U32.to_nat(((bp + base) << 3n : U32)), Nat.add(B, g8), eq, ex), s4)
  +e6 = Equal.trans(Nat, Nat.add(g8, Nat.add(c, s)), Nat.add(Nat.add(g8, c), s), Nat.add(c, Nat.add(g8, s)), Equal.sym(Nat, Nat.add(Nat.add(g8, c), s), Nat.add(g8, Nat.add(c, s)), Arr.C4.Nat.add_assoc(g8, c, s)), Equal.trans(Nat, Nat.add(Nat.add(g8, c), s), Nat.add(Nat.add(c, g8), s), Nat.add(c, Nat.add(g8, s)), Equal.cong(Nat, Nat, k => Nat.add(k, s), Nat.add(g8, c), Nat.add(c, g8), Arr.C4.Nat.add_comm(g8, c)), Arr.C4.Nat.add_assoc(c, g8, s)))
  +s6 = Nt.le.rwb(Nat.add(g8, Nat.add(c, s)), Nat.add(B, g8), Nat.add(g8, B), Arr.C4.Nat.add_comm(B, g8), Nt.le.rw(Nat.add(g8, Nat.add(c, s)), Nat.add(c, Nat.add(g8, s)), Nat.add(B, g8), e6, s5))
  Nt.le.flip(Nat.add(c, s), B, CANL(g8, Nat.add(c, s), B, s6))

# RIn: fewer than 1024 bytes left, 1027 past inb
def ARI(+bp: U32, +bc: U32, +Sx: Nat, +N: Nat, +hw: {Bool.and(Nat.is_lt(U32.to_nat(bc), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat(bp)), 1024n)) == True{} : Bool}, +hR: {Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}:
  +c = U32.to_nat(bc)
  +b = U32.to_nat(bp)
  +h33 = ANDL(Nat.is_lt(c, 33n), Nat.is_lt(Nat.sub(N, b), 1024n), hw)
  +h24 = ANDR(Nat.is_lt(c, 33n), Nat.is_lt(Nat.sub(N, b), 1024n), hw)
  +t5 = D8M(Nat.add(4n, Sx), b, SUBG(b, N, 1024n, Nat.add(3n, Sx), h24, hR))
  Nt.le.flip(Nat.add(c, Ta.d8(Sx)), Ta.d8(b), Nt.le.trans(Nat.add(c, Ta.d8(Sx)), Nat.add(32n, Ta.d8(Sx)), Ta.d8(b), Nt.add.le.l(c, 32n, Ta.d8(Sx), h33), t5))

# RDone: bp = N, bc = 0
def ARD(+bp: U32, +bc: U32, +Sx: Nat, +N: Nat, +hbN: {U32.to_nat(bp) == N : Nat}, +hbc: {U32.to_nat(bc) == 0n : Nat}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(bc), 0n, hbc) : {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(_, Ta.d8(Sx))) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(bp), N, hbN) : {Nat.is_lt(Ta.d8(_), Nat.add(0n, Ta.d8(Sx))) == False{} : Bool}
  Nt.le.flip(Ta.d8(Sx), Ta.d8(N), D8M(Sx, N, hSN))

# where the round's dn leaves a live reader: at a boundary in a member's
# data, at or past the stop
def DNA(at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32, +stop: U32, +h: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop) == True{} : Bool}) -> {Bool.and(Lp.amem(at), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      match ph:
        case W.PHead{}:
          ANDR(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32)), h)
        case W.PHuf{hs}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PSto{+left}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PEnd{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PFull{q}:
          match q:
            case W.PHead{}:
              ANDR(Bool.not(last), U32.is_le(stop, (((bp + base) << 3n) - bc : U32)), h)
            case W.PHuf{hs}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PSto{+left}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PEnd{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PFull{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PIn{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PIn{q}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AMem{seen}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
    case Rr.ATrl{}:
      match ph:
        case W.PHead{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PHuf{hs}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PSto{+left}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PEnd{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PFull{q}:
          match q:
            case W.PHead{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PHuf{hs}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PSto{+left}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PEnd{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PFull{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PIn{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PIn{q}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.ATrl{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
    case Rr.AHdr{}:
      match ph:
        case W.PHead{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PHuf{hs}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PSto{+left}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PEnd{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PFull{q}:
          match q:
            case W.PHead{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PHuf{hs}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PSto{+left}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PEnd{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PFull{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PIn{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PIn{q}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AHdr{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
    case Rr.AFirst{}:
      match ph:
        case W.PHead{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PHuf{hs}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PSto{+left}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PEnd{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PFull{q}:
          match q:
            case W.PHead{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PHuf{hs}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PSto{+left}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PEnd{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PFull{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PIn{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PIn{q}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AFirst{}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
    case Rr.AScan{+flg, +hp}:
      match ph:
        case W.PHead{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PHuf{hs}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PSto{+left}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PEnd{}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PFull{q}:
          match q:
            case W.PHead{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PHuf{hs}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PSto{+left}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PEnd{}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PFull{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
            case W.PIn{r}:
              Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)
        case W.PIn{q}:
          Nt.clash.ft({Bool.and(Lp.amem(Rr.AScan{flg, hp}), U32.is_le(stop, (((bp + base) << 3n) - bc : U32))) == True{} : Bool}, h)

def isd(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RDone{}:
      True{}
    case _:
      False{}

def KSD(+k: Ws.Sk, +eks: {R4.ks(k) == Rr.RDone{} : Rr.Rs}, -T: Type) -> T:
  match k:
    case Ws.KL{}:
      Nt.clash.ft(T, Equal.cong(Rr.Rs, Bool, isd, Rr.RGo{}, Rr.RDone{}, eks))
    case Ws.KF{}:
      Nt.clash.ft(T, Equal.cong(Rr.Rs, Bool, isd, Rr.RFull{}, Rr.RDone{}, eks))
    case Ws.KI{}:
      Nt.clash.ft(T, Equal.cong(Rr.Rs, Bool, isd, Rr.RIn{}, Rr.RDone{}, eks))

def ZB0(-zz: W.Wz, -A: Array<U32>, +p: U32, +n: U32, -O: Array<U32>, +pos: U32, +ez: {zz == Rr.at_byte(A, p, n, O, pos) : W.Wz}) -> {U32.to_nat(Lv.zbc(zz)) == 0n : Nat}:
  Equal.cong(W.Wz, Nat, x => U32.to_nat(Lv.zbc(x)), zz, Rr.at_byte(A, p, n, O, pos), ez)

# RDone at a byte: no bits held
def HQD(at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RDone{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> {U32.to_nat(bc) == 0n : Nat}:
  match at:
    case Rr.AMem{+seen}:
      match h:
        case (+os, +h0):
          match h0:
            case (+pos2, +h1):
              match h1:
                case (+s, +h2):
                  match h2:
                    case (+done, +h3):
                      match h3:
                        case (+D, +h4):
                          match h4:
                            case (+o2, +h5):
                              match h5:
                                case (+tl, +h6):
                                  match h6:
                                    case (+o3, +h7):
                                      match h7:
                                        case (+pad, +h8):
                                          match h8:
                                            case (+B, +h9):
                                              match h9:
                                                case (+k, +h10):
                                                  match h10:
                                                    case (+ez, +h11):
                                                      match h11:
                                                        case (+eks, +h12):
                                                          KSD(k, eks, {U32.to_nat(bc) == 0n : Nat})
    case Rr.ATrl{}:
      match h:
        case (+P, +h0):
          match h0:
            case (+p, +h1):
              match h1:
                case (+os, +h2):
                  match h2:
                    case (+pos2, +h3):
                      match h3:
                        case (+done, +h4):
                          match h4:
                            case (+o2, +h5):
                              match h5:
                                case (+tl, +h6):
                                  match h6:
                                    case (+o3, +h7):
                                      match h7:
                                        case (+ez, +h8):
                                          ZB0(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos2, ez)
    case Rr.AHdr{}:
      match h:
        case (+P, +h0):
          match h0:
            case (+p, +h1):
              match h1:
                case (+os, +h2):
                  match h2:
                    case (+pos2, +h3):
                      match h3:
                        case (+done, +h4):
                          match h4:
                            case (+Y, +h5):
                              match h5:
                                case (+orest, +h6):
                                  match h6:
                                    case (+ez, +h7):
                                      ZB0(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos2, ez)
    case Rr.AFirst{}:
      match h:
        case (+P, +h0):
          match h0:
            case (+p, +h1):
              match h1:
                case (+os, +h2):
                  match h2:
                    case (+pos2, +h3):
                      match h3:
                        case (+done, +h4):
                          match h4:
                            case (+Y, +h5):
                              match h5:
                                case (+orest, +h6):
                                  match h6:
                                    case (+ez, +h7):
                                      ZB0(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos2, ez)
    case Rr.AScan{+flg, +hp}:
      match h:
        case (+P, +h0):
          match h0:
            case (+p, +h1):
              match h1:
                case (+os, +h2):
                  match h2:
                    case (+pos2, +h3):
                      match h3:
                        case (+done, +h4):
                          match h4:
                            case (+X, +h5):
                              match h5:
                                case (+R, +h6):
                                  match h6:
                                    case (+o2, +h7):
                                      match h7:
                                        case (+tl, +h8):
                                          match h8:
                                            case (+o3, +h9):
                                              match h9:
                                                case (+ez, +h10):
                                                  ZB0(W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos2, ez)

def HQG(at: Rr.At, ph: W.Ph, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +hra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m), +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop) == True{} : Bool}, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      ARG(v, Lp.HY.hv(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), bp, base, bc, inb, Sx, N, Lp.AF.RM(K, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy)), hra), Lp.HY.hB(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), hsk, hib, hs, hSN, (%hst : {U32.is_le(_, (((bp + base) << 3n) - bc : U32)) == True{} : Bool}; DNA(Rr.AMem{seen}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)))
    case Rr.ATrl{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, DNA(Rr.ATrl{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn))
    case Rr.AHdr{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, DNA(Rr.AHdr{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn))
    case Rr.AFirst{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, DNA(Rr.AFirst{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn))
    case Rr.AScan{+flg, +hp}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, DNA(Rr.AScan{flg, hp}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn))

def HQI(+eof: Bool, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +K: R4.Km, +N: Nat, +lim: U32, +Sx: Nat, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hsok: {R4.sok(K, Rr.RIn{}, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}:
  match eof:
    case True{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, hsok)
    case False{}:
      ARI(bp, bc, Sx, N, hsok, NOTT(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)), hr))

def HQS(st: Rr.Rs, at: Rr.At, ph: W.Ph, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +hsok: {R4.sok(K, st, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}) == True{} : Bool}, +hra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m), +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, base), stop) == True{} : Bool}, +hnf: {Lnf.nf(st) == True{} : Bool}, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}:
  match st:
    case Rr.RGo{}:
      HQG(at, ph, a, bp, n1, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, hra, hdn, hsk)
    case Rr.RFull{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, hnf)
    case Rr.RIn{}:
      HQI(eof, a, bp, n1, buf, bc, o, pos, ph, last, K, N, lim, Sx, hr, hsok)
    case Rr.RDone{}:
      +h2 = ANDR(R4.isok(K), Bool.and(eof, R4.wend(N, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last})), hsok)
      ARD(bp, bc, Sx, N, Pk.eq.true(U32.to_nat(bp), N, ANDR(eof, R4.wend(N, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}), h2)), HQD(at, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, K, eof, d, z, I, N, n, e, lim, Q, G, out, m, hra), hSN)
    case Rr.RBadCrc{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hsok))
    case Rr.RBadSize{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hsok))
    case Rr.RBadData{}:
      Nt.clash.ft({Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hsok))

# Exported: at a round's end (dn at its stop 8 inb, not stk, not RFull, in
# a gzip file's mode), the chain's bits are at or past the next view's
# first byte inb (lswp's SWP's hq)
def HQ(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(c))), Nat.add(U32.to_nat(Lsw.cbc(c)), Ta.d8(Sx))) == False{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n1, +buf, +bc}:
                  match hci:
                    case (+hr0, +h2):
                      match hr0:
                        case (+r1, +r2):
                          match r2:
                            case (+hsok, +hra):
                              HQS(st, at, ph, a, bp, n1, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, hsok, hra, hdn, hnf, hsk)

# Exported: in a gzip file's mode, a chain with CI is not damaged
def HBK(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Lsw.cnb(c) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match hci:
            case (+hr0, +h2):
              match hr0:
                case (+r1, +r2):
                  match r2:
                    case (+hsok, +hra):
                      Lsw.NBK(K, st, eof, N, lim, zz, hk, hsok)
