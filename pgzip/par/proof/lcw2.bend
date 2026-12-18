# Swap and the rounds from CW (PAR-PLAN.md 10, step 6). Written by
# gen_lcw2.py.
# SWCW: the swap into the next view keeps CW (lswp's SWP for CI; for CJ the
# swap changes only the reader's input, so SWP on the packed twin gives the
# new reader's invariant). ENONE/EGOT/ESON: the round's equations for any
# chain. RNONEW, RSONW, RGOTW: lrnx's RNONE/RGOT and lrnd's RSON from CW
# (with lcw1's ONEW for the step).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/stream.bend as St
import ../../../proof-kit/lists.bend as Lk
import ../../../deflate/proof/hblock.bend as Hb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ./lons.bend as On
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladvn.bend as Ladvn
import ./lnfl.bend as Lnf
import ./lview.bend as Lv
import ./lswp.bend as Lsw
import ./lswp2.bend as Lsw2
import ./lhq.bend as Lhq
import ./lrnd.bend as Lrnd
import ./lres.bend as Rs
import ./lwin.bend as Lw
import ./lcw1.bend as Lcw1

# The swap
# --------

# Exported: after the swap: CW in the new view (some j, m2 < 4 + N2), not stk
# CW as data
# ----------

type Cw is Data:
  WI{cs: Lsw2.Cs}
  WJ{cj: Lcw1.Cj}

# Exported: the chain of w (lswp2's chs or lcw1's chj)
def chw(+w: Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match w:
    case WI{+cs}:
      Lsw2.chs(cs, d, z, I, N, n, e)
    case WJ{+cj}:
      Lcw1.chj(cj, d, z, I, N, n, e)

def CWDI(-c: C.Ch, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, r: Sigma<&2, &2, Lsw2.Cs, cs => {c == Lsw2.chs(cs, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, Cw, w => {c == chw(w, d, z, I, N, n, e) : C.Ch}>:
  match r:
    case (+cs, +ec):
      (WI{cs}, ec)

def CWDJ(-c: C.Ch, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, r: Sigma<&2, &2, Lcw1.Cj, cj => {c == Lcw1.chj(cj, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, Cw, w => {c == chw(w, d, z, I, N, n, e) : C.Ch}>:
  match r:
    case (+cj, +ec):
      (WJ{cj}, ec)

# Exported: a live chain with CW is chw of data
def CWD(+j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Sigma<&2, &2, Cw, w => {c == chw(w, d, z, I, N, n, e) : C.Ch}>:
  match j:
    case True{}:
      CWDJ(c, d, z, I, N, n, e, Lcw1.CJD(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case False{}:
      CWDI(c, d, z, I, N, n, e, Lsw2.DESCK(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw))

def SWW(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, j => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N) == True{} : Bool}, _ => Sigma<&2, &2, Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m2), _ => {Lp.stk(c) == False{} : Bool}>>>>

# SWP's result as SWW (j = False)
def SWQW(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +h: Lsw.SWQ(c, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G)) -> SWW(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G):
  match h:
    case (+m2, +h1):
      match h1:
        case (+hm, +h2):
          match h2:
            case (+ci, +hk):
              (m2, (False{}, (hm, (ci, hk))))

# The chain as data, its buffer written out (lful3's)
def ztv(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat) -> Arr.D.BT:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Pk.packr(d, Wp.win(z, I, N))
    case Lp.ZB{+p, +os, +pos}:
      Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), []))

def zbq(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Hb.rpos(Ws.srd(s))
    case Lp.ZB{+p, +os, +pos}:
      p

def zbf(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Hb.rbuf(Ws.srd(s))
    case Lp.ZB{+p, +os, +pos}:
      0

def zbc(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Hb.rcnt(Ws.srd(s))
    case Lp.ZB{+p, +os, +pos}:
      0

def ZBR(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {On.zbr(x, d, z, I, N, n, e) == D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)} : D.Br}:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      {==}
    case Lp.ZB{+p, +os, +pos}:
      {==}

# CJ's swap, from SWP on the packed twin (its CI)
def CJSW2(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +p1: Lr.Pl, +os: List<&2, U32>, +ey: Nat, +y1: Arr.D.BT, +ho: {Arr.AR.toArr(y) == Arr.AR.toArr(y1) : Array<U32>}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +efp: {from == On.zps(x) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hpf: {Arr.AR.perf(ey, y1) == True{} : Bool}, +hOB: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hBA: {Rs.BA(ey, y1, os) == True{} : Bool}, +hh: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}, +base: U32, +stop: U32, +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +sq: Lsw.SWQ(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)) -> SWW(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match sq:
    case (+m2, +h1):
      match h1:
        case (+hm, +h2):
          match h2:
            case (+ci, +hk):
              match ci:
                case (+ri, +c1):
                  match c1:
                    case (+hem, +hou):
                      (m2, (True{}, (hm, ((p1, ({==}, ({==}, (os, (ey, (y1, (ho, (hp, (efp, (hO, (sv, (h2y, (hpf, (hOB, (hBA, (hem, (hou, (ri, hh)))))))))))))))))), hk))))

def CJSW3(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +p1: Lr.Pl, +hat: {Lr.pa(p) == Lr.pa(p1) : Rr.At}, +os: List<&2, U32>, +ey: Nat, +y1: Arr.D.BT, +ho: {Arr.AR.toArr(y) == Arr.AR.toArr(y1) : Array<U32>}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +efp: {from == On.zps(x) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hpf: {Arr.AR.perf(ey, y1) == True{} : Bool}, +hOB: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hBA: {Rs.BA(ey, y1, os) == True{} : Bool}, +hh: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool},
    +hem: {Nat.is_lt(U32.to_nat(On.zps(x)), U32.to_nat(em)) == False{} : Bool}, +hou: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m),
    +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop) == True{} : Bool}, +hsk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> SWW(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  %Equal.sym(Rr.At, Lr.pa(p), Lr.pa(p1), hat) : SWW(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, _, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
  CJSW2(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, x, p, l, y, crc, cnt, total, from, em, eofr, p1, os, ey, y1, ho, hp, efp, hO, sv, h2y, hpf, hOB, hBA, hh, base, stop, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, Lsw.SWP(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, (inb - base : U32), eof2, hs, hN, he, Lhq.HBK(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, (ri, (hem, hou))), Lhq.HQ(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, (ri, (hem, hou)), (%Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), Ladvn.pat(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), Ladvn.pgo(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)})}, Ladvn.PLG(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base)) : {Lp.dn(_, stop) == True{} : Bool}; (%Ladvn.PLG(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base) : {Lp.dn(_, stop) == True{} : Bool}; (%hat : {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, _, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop) == True{} : Bool}; hdn))), {==}, hsk), (ri, (hem, hou))))

# CJ taken apart
def CJSW1(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +h: Lw.CJ(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop) == True{} : Bool}, +hsk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> SWW(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match h:
    case (+p1, +h1):
      match h1:
        case (+hat, +h2):
          match h2:
            case (+hgo, +h3):
              match h3:
                case (+os, +h4):
                  match h4:
                    case (+ey, +h5):
                      match h5:
                        case (+y1, +h6):
                          match h6:
                            case (+ho, +h7):
                              match h7:
                                case (+hp, +h8):
                                  match h8:
                                    case (+efp, +h9):
                                      match h9:
                                        case (+hO, +h10):
                                          match h10:
                                            case (+sv, +h11):
                                              match h11:
                                                case (+h2y, +h12):
                                                  match h12:
                                                    case (+hpf, +h13):
                                                      match h13:
                                                        case (+hOB, +h14):
                                                          match h14:
                                                            case (+hBA, +h15):
                                                              match h15:
                                                                case (+hem, +h16):
                                                                  match h16:
                                                                    case (+hou, +h17):
                                                                      match h17:
                                                                        case (+ri, +hh):
                                                                          CJSW3(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, x, p, l, y, crc, cnt, total, from, em, eofr, p1, hat, os, ey, y1, ho, hp, efp, hO, sv, h2y, hpf, hOB, hBA, hh, hem, hou, ri, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, hdn, hsk)

# the buffer written out
def SWCJ3(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +h: Lw.CJ(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop) == True{} : Bool}, +hsk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> SWW(C.swap(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  %Equal.sym(D.Br, On.zbr(x, d, z, I, N, n, e), D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, ZBR(x, d, z, I, N, n, e)) : SWW(C.swap(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
  CJSW1(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, x, p, l, y, crc, cnt, total, from, em, eofr, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, (%ZBR(x, d, z, I, N, n, e) : Lw.CJ(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); h), (%ZBR(x, d, z, I, N, n, e) : {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop) == True{} : Bool}; hdn), (%ZBR(x, d, z, I, N, n, e) : {Lp.stk(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hsk))

def SWCJ2(+cj: Lcw1.Cj, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +h: Lw.CJ(Lcw1.chj(cj, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(Lcw1.chj(cj, d, z, I, N, n, e), base), stop) == True{} : Bool}, +hsk: {Lp.stk(Lcw1.chj(cj, d, z, I, N, n, e)) == False{} : Bool}) -> SWW(C.swap(Lcw1.chj(cj, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match cj:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      SWCJ3(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, x, p, l, y, crc, cnt, total, from, em, eofr, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, h, hdn, hsk)

def SWCJ(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +h: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}, r: Sigma<&2, &2, Lcw1.Cj, cj => {c == Lcw1.chj(cj, d, z, I, N, n, e) : C.Ch}>) -> SWW(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match r:
    case (+cj, +ec):
      %Equal.sym(C.Ch, c, Lcw1.chj(cj, d, z, I, N, n, e), ec) : SWW(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)
      SWCJ2(cj, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, (%ec : Lw.CJ(_, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); h), (%ec : {Lp.dn(C.place(_, base), stop) == True{} : Bool}; hdn), (%ec : {Lp.stk(_) == False{} : Bool}; hsk))

# Exported: the swap from CW
def SWCW(+w: Cw, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
    +hcw: Lw.CW(j, chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hsk: {Lp.stk(chw(w, d, z, I, N, n, e)) == False{} : Bool}) -> SWW(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G):
  match j:
    case True{}:
      SWCJ(chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, hcw, hdn, hsk, Lcw1.CJD(chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case False{}:
      SWQW(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G, Lsw.SWP(chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, (inb - base : U32), eof2, hs, hN, he, Lhq.HBK(chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw), Lhq.HQ(chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, hcw, hdn, hnf, hsk), hcw))

# The rounds
# ----------

# Exported: the round at SNone{view} (n2 not 0) for any chain: ch_if after
# one step of the chain swapped into the view
def ENONE(c: C.Ch, A: Array<U32>, +n2: U32, +inb: U32, +eof2: Bool, +stop2: U32, +base: U32, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat, +hne: {U32.is_eq(n2, 0) == False{} : Bool}) -> {C.ch_round(C.Cr{c, base, Con{C.SNone{C.Vw{A, n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}:
  %Equal.sym(Bool, U32.is_eq(n2, 0), False{}, hne) : {C.ch_none(_, c, A, n2, inb, eof2, stop2, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}
  Lrnd.CEND(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), inb, stop2, t)

# Exported: the round at an empty SNone{view} leaves the chain
def EZERO(-c: C.Ch, -A: Array<U32>, +n2: U32, +inb: U32, -eof2: Bool, +stop2: U32, +base: U32, -t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat, +hz: {U32.is_eq(n2, 0) == True{} : Bool}) -> {C.ch_round(C.Cr{c, base, Con{C.SNone{C.Vw{A, n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.Cr{c, base, t, False{}} : C.Cr}:
  %Equal.sym(Bool, U32.is_eq(n2, 0), True{}, hz) : {C.ch_none(_, c, A, n2, inb, eof2, stop2, base, t, fuel, lim, e) == C.Cr{c, base, t, False{}} : C.Cr}
  {==}

# Exported: the round at SGot{view, x, key} for any chain: ch_hit on the
# chain swapped into the view and stepped once towards the key
def EGOT(c: C.Ch, A: Array<U32>, +n2: U32, +inb: U32, +eof2: Bool, +stop2: U32, -x: C.Xs, +key: U32, +base: U32, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_round(C.Cr{c, base, Con{C.SGot{C.Vw{A, n2, inb, eof2, stop2}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop2, key, t, fuel, lim, e) : C.Cr}:
  Lsw2.CAT(C.adv(1n, C.adv_go(C.place(C.swap(c, A, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), x, n2, inb, eof2, stop2, key, t, fuel, lim, e)

# Exported: ch_hit with no hit: ch_if after one step to the view's stop
def EMISS(c: C.Ch, -x: C.Xs, +n2: U32, +inb: U32, +eof2: Bool, +stop2: U32, +key: U32, t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_hit(False{}, c, x, n2, inb, eof2, stop2, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(c, inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(c, inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}:
  Lrnd.CEND(C.adv(1n, C.adv_go(C.place(c, inb), stop2), lim, e, stop2, inb), inb, stop2, t)

# the round at SOn from data
def RSONY(+w: Cw, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(chw(w, d, z, I, N, n, e)) == True{} : Bool}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> Sigma<&2, &2, {C.ch_round(C.Cr{chw(w, d, z, I, N, n, e), base, Con{C.SOn{stop}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base)), base, stop, t) : C.Cr}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base))) == True{} : Bool}>>:
  (Lrnd.RSON(chw(w, d, z, I, N, n, e), base, stop, t, h, fuel, lim, e), (Lcw1.ONEW(j, chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hcw, hsk), Lnf.NFA(chw(w, d, z, I, N, n, e), lim, e, stop, base, hnf)))

def RSONX(-c: C.Ch, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(c) == False{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, r: Sigma<&2, &2, Cw, w => {c == chw(w, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, {C.ch_round(C.Cr{c, base, Con{C.SOn{stop}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base)), base, stop, t) : C.Cr}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base))) == True{} : Bool}>>:
  match r:
    case (+w, +ec):
      %Equal.sym(C.Ch, c, chw(w, d, z, I, N, n, e), ec) : Sigma<&2, &2, {C.ch_round(C.Cr{_, base, Con{C.SOn{stop}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base)), base, stop, t) : C.Cr}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base))) == True{} : Bool}>>
      RSONY(w, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, (%ec : Lw.CW(j, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {Lp.stk(_) == False{} : Bool}; hsk), (%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), t, h, fuel)

# Exported: the round at SOn{stop} from CW: ch_if after one step (ONEW)
def RSONW(+j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(c) == False{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> Sigma<&2, &2, {C.ch_round(C.Cr{c, base, Con{C.SOn{stop}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base)), base, stop, t) : C.Cr}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base))) == True{} : Bool}>>:
  RSONX(c, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hcw, hsk, hnf, t, h, fuel, CWD(j, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw))

# the step from the swapped chain
def RNONE3(+w: Cw, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +base: U32, +stop: U32, +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, stop2), +hnf: {Lnf.nfc(chw(w, d, z, I, N, n, e)) == True{} : Bool}, +sw: SWW(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb))) == True{} : Bool}>>>:
  match sw:
    case (+m2, +s1):
      match s1:
        case (+j2, +s2):
          match s2:
            case (+hm, +s3):
              match s3:
                case (+cw2, +hk2):
                  (m2, (hm, (Lcw1.ONEW(j2, C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, P2, v2, inb, stop2, hy2, G, m2, cw2, hk2), Lnf.NFA(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), lim, e, stop2, inb, Lnf.NFS(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2, hnf)))))

def RNONEY(+w: Cw, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, stop2), +hne: {U32.is_eq(n2, 0) == False{} : Bool},
    +hcw: Lw.CW(j, chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hsk: {Lp.stk(chw(w, d, z, I, N, n, e)) == False{} : Bool}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> Sigma<&2, &2, {C.ch_round(C.Cr{chw(w, d, z, I, N, n, e), base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}, _ => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb))) == True{} : Bool}>>>>:
  (ENONE(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop2, base, t, h, fuel, lim, e, hne), RNONE3(w, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, base, stop, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, v2, stop2, hy2, hnf, SWCW(w, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, hcw, hdn, hnf, hsk)))

def RNONEX(-c: C.Ch, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, stop2), +hne: {U32.is_eq(n2, 0) == False{} : Bool},
    +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, r: Sigma<&2, &2, Cw, w => {c == chw(w, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, {C.ch_round(C.Cr{c, base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}, _ => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb))) == True{} : Bool}>>>>:
  match r:
    case (+w, +ec):
      %Equal.sym(C.Ch, c, chw(w, d, z, I, N, n, e), ec) : Sigma<&2, &2, {C.ch_round(C.Cr{_, base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}, _ => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb))) == True{} : Bool}>>>>
      RNONEY(w, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, v2, stop2, hy2, hne, (%ec : Lw.CW(j, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {Lp.dn(C.place(_, base), stop) == True{} : Bool}; hdn), (%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), (%ec : {Lp.stk(_) == False{} : Bool}; hsk), t, h, fuel)

# Exported: the round at SNone{view} (not empty) from CW (lrnx's RNONE)
def RNONEW(+j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, stop2), +hne: {U32.is_eq(n2, 0) == False{} : Bool},
    +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat) -> Sigma<&2, &2, {C.ch_round(C.Cr{c, base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb)), inb, stop2, t) : C.Cr}, _ => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop2), lim, e, stop2, inb))) == True{} : Bool}>>>>:
  RNONEX(c, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, v2, stop2, hy2, hne, hcw, hdn, hnf, hsk, t, h, fuel, CWD(j, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw))

# the step towards the key from the swapped chain
def RGOT3(+w: Cw, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +base: U32, +stop: U32, +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, key), +hnf: {Lnf.nfc(chw(w, d, z, I, N, n, e)) == True{} : Bool}, +sw: SWW(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb))) == True{} : Bool}>>>:
  match sw:
    case (+m2, +s1):
      match s1:
        case (+j2, +s2):
          match s2:
            case (+hm, +s3):
              match s3:
                case (+cw2, +hk2):
                  (m2, (hm, (Lcw1.ONEW(j2, C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, P2, v2, inb, key, hyk, G, m2, cw2, hk2), Lnf.NFA(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), lim, e, key, inb, Lnf.NFS(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2, hnf)))))

def RGOTY(+w: Cw, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, key),
    +hcw: Lw.CW(j, chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hsk: {Lp.stk(chw(w, d, z, I, N, n, e)) == False{} : Bool}) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb))) == True{} : Bool}>>>:
  RGOT3(w, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, base, stop, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, v2, key, hyk, hnf, SWCW(w, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, hcw, hdn, hnf, hsk))

def RGOTX(-c: C.Ch, +j: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, key),
    +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}, r: Sigma<&2, &2, Cw, w => {c == chw(w, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb))) == True{} : Bool}>>>:
  match r:
    case (+w, +ec):
      %Equal.sym(C.Ch, c, chw(w, d, z, I, N, n, e), ec) : Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb))) == True{} : Bool}>>>
      RGOTY(w, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, v2, key, hyk, (%ec : Lw.CW(j, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {Lp.dn(C.place(_, base), stop) == True{} : Bool}; hdn), (%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), (%ec : {Lp.stk(_) == False{} : Bool}; hsk))

# Exported: the round at SGot{view, x, key} from CW, its first step: the
# chain swapped in and stepped once towards the key (lrnx's RGOT before the
# hit test); EGOT gives the round, EMISS the miss
def RGOTW(+j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, key),
    +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb))) == True{} : Bool}>>>:
  RGOTX(c, j, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, v2, key, hyk, hcw, hdn, hnf, hsk, CWD(j, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw))
