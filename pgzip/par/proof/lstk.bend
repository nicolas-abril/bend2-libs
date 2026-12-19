# The reader a run leaves is not mid-byte (PAR-PLAN.md 10, step 6 (d)):
# lplace's stk of the chain a run leaves (lwin's RCR, roomy over lput2's
# fco at lhit2's crx) is the stk of the run's last region end, nx(x) (xstk:
# a stored or Huffman end keeps hblock's reader, a member's end is at a
# byte); xstk(nx(x)) is False when the region's view (lft's gsx at lgr's
# xw(x)) is not mid-byte (sxk; lxk's XAK gives it from a run's records). Also the chain is not
# at RFull (lnfl's nfc).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../crc32/crc32.bend as Crc32
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/array.bend as Arr
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lnfl.bend as Lnf
import ./lgr.bend as Lg1
import ./lft.bend as Lft
import ./lac.bend as La
import ./lacc.bend as Lacc
import ./lhit2.bend as Lh2
import ./lput2.bend as Lput2

# The parts
# ---------

# Exported: a window state's reader is mid-byte
def bstkw(w: W.Wz) -> Bool:
  match w:
    case W.Wz{br, o, +pos, ph, +last}:
      match br:
        case D.Br{a, +bp, +n, +buf, +bc}:
          Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc))

# Exported: a view's region is mid-byte (SGot's reader)
def sxk(s: C.Sx) -> Bool:
  match s:
    case C.SNone{vw}:
      False{}
    case C.SOn{+st}:
      False{}
    case C.SGot{vw, x, +key}:
      match x:
        case C.Xs{w, t, cs, ms}:
          bstkw(w)

# Exported: the reader lacc's crd leaves at a region end x is mid-byte
def xstk(x: Lg1.Xd) -> Bool:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(Ws.srd(s)))), U32.to_nat(Hb.rcnt(Ws.srd(s))))
    case Lg1.XE{+t, +pos, +p}:
      False{}

# a reader's
def rstk(R: Rr.Rd) -> Bool:
  match R:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      bstkw(zz)

# Exported: gsx keeps the reader
def GSK(w: W.Wz, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> {sxk(Lft.gsx(w, ks, ms, vn, inb, eof, vs, key)) == bstkw(w) : Bool}:
  match w:
    case W.Wz{br, o, +pos, ph, +last}:
      match br:
        case D.Br{a, +bp, +n, +buf, +bc}:
          {==}

# crd's reader
def CRK(+x: Lg1.Xd, O: Array<U32>, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat) -> {rstk(Lacc.crd(x, O, crc, cnt, total, eof, z, I, N, n, d)) == xstk(x) : Bool}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      {==}
    case Lg1.XE{+t, +pos, +p}:
      Pk.lt0(Ta.d8(U32.to_nat(p)))

# Exported: xstk at nx(x) from the view's reader xw(x)
def NXK(+x: Lg1.Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +h: {bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}) -> {xstk(Lacc.nx(x)) == False{} : Bool}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      match s:
        case Ws.SH{+r, +o, +fs, +ps, +last}:
          match k:
            case Ws.KL{}:
              h
            case Ws.KF{}:
              h
            case Ws.KI{}:
              h
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          match k:
            case Ws.KL{}:
              h
            case Ws.KF{}:
              h
            case Ws.KI{}:
              h
        case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
          match k:
            case Ws.KL{}:
              h
            case Ws.KF{}:
              h
            case Ws.KI{}:
              h
        case Ws.SE{+r, +o, +ps}:
          match k:
            case Ws.KL{}:
              {==}
            case Ws.KF{}:
              h
            case Ws.KI{}:
              h
    case Lg1.XE{+t, +pos, +p}:
      {==}

# roomy keeps the reader
def RMF(cw: W.Cw, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.rm_fin(cw, D.Br{a, bp, n, buf, bc}, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc)) == Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) : Bool}:
  match cw:
    case W.Cw{src, dst}:
      {==}

def RMG(cut: Bool, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +e: Nat) -> {Lp.stk(C.rm_go(cut, D.Br{a, bp, n, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)) == Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) : Bool}:
  match cut:
    case True{}:
      RMF(C.lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, 0, 0), a, bp, n, buf, bc, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc)
    case False{}:
      {==}

def NMF(cw: W.Cw, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {Lnf.nfc(C.rm_fin(cw, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc)) == Lnf.nf(st) : Bool}:
  match cw:
    case W.Cw{src, dst}:
      {==}

def NMG(cut: Bool, -br: D.Br, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +e: Nat) -> {Lnf.nfc(C.rm_go(cut, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)) == Lnf.nf(st) : Bool}:
  match cut:
    case True{}:
      NMF(C.lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, 0, 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc)
    case False{}:
      {==}

# roomy over fco at R: R's reader and status
def FRK(s: La.Sm, -oc: List<&1, C.Oc>, R: Rr.Rd, +e: Nat) -> {Lp.stk(C.roomy(Lput2.fco(s, oc, R), e)) == rstk(R) : Bool}:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      match R:
        case Rr.Rd{zz, +crc, +cnt2, +total, +from2, at, +eof2, st}:
          match zz:
            case W.Wz{br, o, +pos2, ph, +last}:
              match br:
                case D.Br{a, +bq, +nn, +buf, +bc}:
                  RMG(U32.is_eq(pos2, C.hist()), a, bq, nn, buf, bc, o, pos2, ph, last, crc, cnt2, total, from2, at, eof2, st, C.hist(), Con{C.Oc{Arr.AR.toArr(to), em, (pos - em : U32)}, La.ocs(outs, oc)}, e)

def FRN(s: La.Sm, -oc: List<&1, C.Oc>, R: Rr.Rd, +e: Nat) -> {Lnf.nfc(C.roomy(Lput2.fco(s, oc, R), e)) == Lnf.nfr(R) : Bool}:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      match R:
        case Rr.Rd{zz, +crc, +cnt2, +total, +from2, at, +eof2, st}:
          match zz:
            case W.Wz{br, o, +pos2, ph, +last}:
              NMG(U32.is_eq(pos2, C.hist()), br, o, pos2, ph, last, crc, cnt2, total, from2, at, eof2, st, C.hist(), Con{C.Oc{Arr.AR.toArr(to), em, (pos - em : U32)}, La.ocs(outs, oc)}, e)

def CRN(+x: Lg1.Xd, O: Array<U32>, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat) -> {Lnf.nfr(Lacc.crd(x, O, crc, cnt, total, eof, z, I, N, n, d)) == True{} : Bool}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      {==}
    case Lg1.XE{+t, +pos, +p}:
      {==}

# The chain a run leaves
# ----------------------

# Exported: its stk is its last region end's (lwin's RCR)
def CXS(+s: La.Sm, -oc: List<&1, C.Oc>, +x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +e: Nat) -> {Lp.stk(C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e)) == xstk(Lacc.nx(x)) : Bool}:
  Equal.trans(Bool, Lp.stk(C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e)), rstk(Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), xstk(Lacc.nx(x)),
    FRK(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), e),
    CRK(Lacc.nx(x), Arr.AR.toArr(y), Crc32.list(0, Dz), U32.from_nat(List.length(&2, U32, Dz)), (Lh2.stot(s) + (Lacc.xpos(x) - C.hist()) : U32), eof, z, I, N, n, d))

# Exported: it is not at RFull
def CXN(+s: La.Sm, -oc: List<&1, C.Oc>, +x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +e: Nat) -> {Lnf.nfc(C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e)) == True{} : Bool}:
  Equal.trans(Bool, Lnf.nfc(C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e)), Lnf.nfr(Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), True{},
    FRN(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), e),
    CRN(Lacc.nx(x), Arr.AR.toArr(y), Crc32.list(0, Dz), U32.from_nat(List.length(&2, U32, Dz)), (Lh2.stot(s) + (Lacc.xpos(x) - C.hist()) : U32), eof, z, I, N, n, d))
