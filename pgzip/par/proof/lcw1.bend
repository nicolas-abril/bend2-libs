# CJ as data and one adv step from CW (PAR-PLAN.md 10, step 6). Written by
# gen_lcw1.py.
# A chain the round left after a run may hold the run's window (lwin's CJ)
# rather than its packed twin (CI); CW is either.
# CJD: a live chain with CJ is chj of data (Cj: lplace's Zf for the reader
# and its buffer, the window y, the output list as Od), so lemmas can use
# it more than once. ONEW: adv with fuel 1 (few()) from a chain with CW
# that is not stk gives place(c', base) for a chain c' with CW (some j2,
# G2, m2), not stk, done at stop or with progress (lrnd's AQ1 with CW for
# CI). From CJ: the step cuts the window (lwin's RB.JC) and is then lons's
# step; a CJ chain done at stop stays.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lons.bend as On
import ./ladv.bend as Ladv
import ./ladvn.bend as Ladvn
import ./lmstep.bend as Lm
import ./lrnd.bend as Lrnd
import ./lwin.bend as Lw

# CJ as data
# ----------

type Cj is Data:
  Cj{x: Lp.Zf, p: Lr.Pl, l: List<&2, Lp.Od>, y: Arr.D.BT, crc: U32, cnt: U32, total: U32, from: U32, em: U32, eofr: Bool}

# Exported: the chain of cj in the view z[I, I + N): ladvn's chd with the
# window y
def chj(+c: Cj, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match c:
    case Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}

# a window put in
def wrep(w: W.Wz, a: Array<U32>) -> W.Wz:
  match w:
    case W.Wz{br, o, pos, ph, last}:
      W.Wz{br, a, pos, ph, last}

# the equation
def CJEQ(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +os: List<&2, U32>, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +hat: {at == Lr.pa(p) : Rr.At}, +hst: {st == Rr.RGo{} : Rr.Rs}, +ho: {o == Arr.AR.toArr(y) : Array<U32>}, +eW: {W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last} == W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)} : W.Wz}, +eo: {oc == Lp.ocd(l) : List<&1, C.Oc>}) -> {C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc} == C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}:
  %Equal.sym(Rr.Rs, st, Rr.RGo{}, hst) : {C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, _}, em, oc} == C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}
  %Equal.sym(Rr.At, at, Lr.pa(p), hat) : {C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, _, eofr, Rr.RGo{}}, em, oc} == C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}
  %Equal.sym(Array<U32>, o, Arr.AR.toArr(y), ho) : {C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc} == C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}
  %Equal.sym(List<&1, C.Oc>, oc, Lp.ocd(l), eo) : {C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, _} == C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}
  %Equal.sym(W.Wz, W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, Equal.cong(W.Wz, W.Wz, w => wrep(w, Arr.AR.toArr(y)), W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, eW)) : {C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} == C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}
  {==}

def CJD2(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +p: Lr.Pl, +hat: {at == Lr.pa(p) : Rr.At}, +hst: {st == Rr.RGo{} : Rr.Rs}, +os: List<&2, U32>, +y: Arr.D.BT, +ho: {o == Arr.AR.toArr(y) : Array<U32>}, zx: Sigma<&2, &2, Lp.Zf, x => {W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last} == Lp.zd(x, d, z, I, N, n, e) : W.Wz}>, ol: Sigma<&2, &2, List<&2, Lp.Od>, l => {oc == Lp.ocd(l) : List<&1, C.Oc>}>) -> Sigma<&2, &2, Cj, cj => {C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc} == chj(cj, d, z, I, N, n, e) : C.Ch}>:
  match zx:
    case (+x, +ez):
      match ol:
        case (+l, +eo):
          (Cj{x, p, l, y, crc, cnt, total, from, em, eofr}, CJEQ(d, z, I, N, n, e, br, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, os, x, p, l, y, hat, hst, ho, Equal.trans(W.Wz, W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Lp.zd(x, d, z, I, N, n, e), W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, ez, On.ZSPL(x, d, z, I, N, n, e)), eo))

def CJD3(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, oc: List<&1, C.Oc>, +p: Lr.Pl, +hat: {at == Lr.pa(p) : Rr.At}, +hst: {st == Rr.RGo{} : Rr.Rs}, +os: List<&2, U32>, +y: Arr.D.BT, +ho: {o == Arr.AR.toArr(y) : Array<U32>}, +hou: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Cj, cj => {C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc} == chj(cj, d, z, I, N, n, e) : C.Ch}>:
  match hou:
    case (+W0, +u1):
      match u1:
        case (+ou, +u2):
          match ri:
            case (+he2, +r1):
              match r1:
                case (+hs, +ra):
                  CJD2(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, br, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, p, hat, hst, os, y, ho, Lp.ZE(K, Lr.pa(p), W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m, ra), Lp.OCE(oc, W0, Wb, ou))

def CJD1(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, oc: List<&1, C.Oc>, +h: Lw.CJ(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Sigma<&2, &2, Cj, cj => {C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc} == chj(cj, d, z, I, N, n, e) : C.Ch}>:
  match h:
    case (+p, +h1):
      match h1:
        case (+hat, +h2):
          match h2:
            case (+hst, +h3):
              match h3:
                case (+os, +h4):
                  match h4:
                    case (+ey, +h5):
                      match h5:
                        case (+y, +h6):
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
                                                                          CJD3(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, br, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, p, hat, hst, os, y, ho, hou, ri)

# Exported: a live chain with CJ is chj of data
def CJD(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +h: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Sigma<&2, &2, Cj, cj => {c == chj(cj, d, z, I, N, n, e) : C.Ch}>:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              CJD1(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, br, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, h)

# Statements
# ----------

# Exported: AQ1 (lrnd's) with CW
def AQW(p: C.Pp, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, Lw.CW(j2, Lp.pc(p), Lp.pc(p), Lp.pc(p), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), _ => Sigma<&2, &2, {Lp.stk(Lp.pc(p)) == False{} : Bool}, _ => Sigma<&2, &2, {p == C.place(Lp.pc(p), base) : C.Pp}, _ => {Bool.or(Lp.dn(p, stop), Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(c), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{} : Bool}>>>>>>

# Exported: AQ1 gives AQW (j2 = False)
def AQ1W(-p: C.Pp, -c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +h: Lrnd.AQ1(p, p, p, p, p, p, p, p, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)) -> AQW(p, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match h:
    case (+G2, +h1):
      match h1:
        case (+m2, +h2):
          match h2:
            case (+ci, +h3):
              match h3:
                case (+hk, +h4):
                  match h4:
                    case (+ep, +hor):
                      (G2, (m2, (False{}, (ci, (hk, (ep, hor))))))

# The step from any chain: adv with fuel 1+f2 not done is adv with f2 from
# the cut chain one step on (ladvn's STEPEQ, for any chain)
def STEPG(+f2: Nat, -c: C.Ch, +lim: U32, +e: Nat, +base: U32, +stop: U32, +e1: {C.place(c, base) == C.Pp{c, Ladvn.pq(c, base), Ladvn.pat(c), True{}} : C.Pp}, +eb: {Bool.and(Ladvn.pat(c), U32.is_le(stop, Ladvn.pq(c, base))) == False{} : Bool}) -> {C.adv(1n+f2, C.adv_go(C.place(c, base), stop), lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base) : C.Pp}:
  %Equal.sym(C.Pp, C.place(c, base), C.Pp{c, Ladvn.pq(c, base), Ladvn.pat(c), True{}}, e1) : {C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base) : C.Pp}
  %Equal.sym(Bool, Bool.and(Ladvn.pat(c), U32.is_le(stop, Ladvn.pq(c, base))), False{}, eb) : {C.adv(1n+f2, C.Av{c, Ladvn.pq(c, base), Ladvn.pat(c), True{}, _}, lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base) : C.Pp}
  {==}

# the step taken (lrnd's ONF1, for any chain; ep is ladvn's PLG)
def ONF1G(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +G2: List<&2, U32>, +m2: Nat, +ci2: Lr.CI(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), +hk2: {Lp.stk(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32))) == False{} : Bool}, +hor: {Bool.or(Lp.dn(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(c), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2))))) == True{} : Bool}, +ep: {C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base) == C.Pp{C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), Ladvn.pq(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), Ladvn.pat(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32))), Ladvn.pgo(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)))} : C.Pp}) -> Lrnd.AQ1(C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  %Equal.sym(C.Pp, C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), C.Pp{C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), Ladvn.pq(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), Ladvn.pat(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32))), Ladvn.pgo(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)))}, ep) : Lrnd.AQ1(C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
  (G2, (m2, (ci2, (hk2, (Equal.sym(C.Pp, C.place(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), C.Pp{C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), Ladvn.pq(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)), base), Ladvn.pat(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32))), Ladvn.pgo(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32)))}, ep), (%ep : {Bool.or(Lp.dn(_, stop), Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(c), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(c, e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2))))) == True{} : Bool}; hor))))))

# From CJ: lons's step on the cut chain
def ONJ4(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +G2: List<&2, U32>, r: Ladv.ONP(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G2, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m)) -> Lrnd.AQ1(C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match r:
    case (+onq, +hk3):
      match onq:
        case (+m2, +q1):
          match q1:
            case (+ci2, +hor):
              ONF1G(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, G2, m2, ci2, hk3, Lrnd.ORC(Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2)))), Lp.dn(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), hor), Ladvn.PLG(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base))

# From CJ: the cut (lwin's RB.JC) then the step
def ONJ3(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +hk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}, rb: Lr.RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m)) -> Lrnd.AQ1(C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match rb:
    case (+G2, +r0):
      match r0:
        case (+ci, +r1):
          match r1:
            case (+hP, +r2):
              match r2:
                case (+eL, +hg):
                  ONJ4(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, x, p, l, y, crc, cnt, total, from, em, eofr, G2, Ladv.ONC(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G2, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m, C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), ci, hP, eL, hg, Equal.trans(Bool, Lp.stk(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e)), Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), False{}, Lm.RBK(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), hk)))

# From CJ, by whether the step is done at stop
def ONJ2(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +h: Lw.CJ(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}, +e1: {C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base) == C.Pp{C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), True{}} : C.Pp}, b: Bool, +eb: {Bool.and(Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), U32.is_le(stop, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base))) == b : Bool}) -> AQW(C.adv(1n, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop), lim, e, stop, base), C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match b:
    case True{}:
      %Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), True{}}, e1) : AQW(C.adv(1n, C.adv_go(_, stop), lim, e, stop, base), C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
      %Equal.sym(Bool, Bool.and(Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), U32.is_le(stop, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base))), True{}, eb) : AQW(C.adv(1n, C.Av{C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), True{}, _}, lim, e, stop, base), C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
      (G, (m, (True{}, (h, (hk, (Equal.sym(C.Pp, C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), C.Pp{C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), True{}}, e1), (%Equal.sym(Bool, Bool.and(Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), U32.is_le(stop, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base))), True{}, eb) : {Bool.or(_, Nat.is_lt(Nat.add(m, Nat.add(Lr.cps(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), Pk.lenn(G))))) == True{} : Bool}; {==})))))))
    case False{}:
      %Equal.sym(C.Pp, C.adv(1n, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), STEPG(0n, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, lim, e, base, stop, e1, eb)) : AQW(_, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
      AQ1W(C.adv(0n, C.adv_go(C.place(C.on(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, ONJ3(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, x, p, l, y, crc, cnt, total, from, em, eofr, hk, Lw.RB.JC(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), G, m, On.zbr(x, d, z, I, N, n, e), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, eofr, em, Lp.ocd(l), Lr.pa(p), Rr.RGo{}, Arr.AR.toArr(y), h)))

# From CJ as data
def ONJ1(+cj: Cj, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +h: Lw.CJ(chj(cj, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chj(cj, d, z, I, N, n, e)) == False{} : Bool}) -> AQW(C.adv(1n, C.adv_go(C.place(chj(cj, d, z, I, N, n, e), base), stop), lim, e, stop, base), chj(cj, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match cj:
    case Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      ONJ2(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, x, p, l, y, crc, cnt, total, from, em, eofr, h, hk, Ladvn.PLG(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), Bool.and(Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), U32.is_le(stop, Ladvn.pq(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base))), {==})

# From CJ
def ONJ(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +h: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, r: Sigma<&2, &2, Cj, cj => {c == chj(cj, d, z, I, N, n, e) : C.Ch}>) -> AQW(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match r:
    case (+cj, +ec):
      %Equal.sym(C.Ch, c, chj(cj, d, z, I, N, n, e), ec) : AQW(C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
      ONJ1(cj, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, (%ec : Lw.CJ(_, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); h), (%ec : {Lp.stk(_) == False{} : Bool}; hk))

# Exported: adv with fuel 1 (few()) from a chain with CW that is not stk
def ONEW(j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}) -> AQW(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match j:
    case True{}:
      ONJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hcw, hk, CJD(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case False{}:
      AQ1W(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, Lrnd.ONE(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hcw, hk))
