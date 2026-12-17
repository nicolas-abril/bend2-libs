# The chain into its next view, a round at SNone and at SGot (chain.bend's
# ch_none, ch_round, ch_at, ch_hit; PAR-PLAN.md 10). Written by gen_lswp2.py.
# DESC: a chain with CI, its status not damage, is chs(cs) for data cs (so
# lemmas can share it). NONE: ch_none on a view that is not empty is ch_if
# after one step (lrnd's ONE) of the chain swapped into the view (lswp's
# SWP). SGOT: a round at SGot is ch_hit after one step of the swapped chain
# to the region's key. HIT0: ch_hit not hit is ch_if after one more step.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lrnd.bend as Lrnd
import ./lswp.bend as Lsw

# The chain as data
# -----------------

# a status that is not damage
type Sd is Data:
  SGo{}
  SFull{}
  SIn{}
  SDone{}

def sd(+s: Sd) -> Rr.Rs:
  match s:
    case SGo{}:
      Rr.RGo{}
    case SFull{}:
      Rr.RFull{}
    case SIn{}:
      Rr.RIn{}
    case SDone{}:
      Rr.RDone{}

def NBS(+s: Sd) -> {Lsw.nbad(sd(s)) == True{} : Bool}:
  match s:
    case SGo{}:
      {==}
    case SFull{}:
      {==}
    case SIn{}:
      {==}
    case SDone{}:
      {==}

def SDE(st: Rr.Rs, +hb: {Lsw.nbad(st) == True{} : Bool}) -> Sigma<&2, &2, Sd, s => {st == sd(s) : Rr.Rs}>:
  match st:
    case Rr.RGo{}:
      (SGo{}, {==})
    case Rr.RFull{}:
      (SFull{}, {==})
    case Rr.RIn{}:
      (SIn{}, {==})
    case Rr.RDone{}:
      (SDone{}, {==})
    case Rr.RBadCrc{}:
      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.RBadCrc{} == sd(s) : Rr.Rs}>, hb)
    case Rr.RBadSize{}:
      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.RBadSize{} == sd(s) : Rr.Rs}>, hb)
    case Rr.RBadData{}:
      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.RBadData{} == sd(s) : Rr.Rs}>, hb)

# in a gzip file's mode the status is not damage
def SDK(+K: R4.Km, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: W.Wz, +hk: {R4.isok(K) == True{} : Bool}, +h: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}) -> Sigma<&2, &2, Sd, s => {st == sd(s) : Rr.Rs}>:
  match st:
    case Rr.RGo{}:
      (SGo{}, {==})
    case Rr.RFull{}:
      (SFull{}, {==})
    case Rr.RIn{}:
      (SIn{}, {==})
    case Rr.RDone{}:
      (SDone{}, {==})
    case Rr.RBadCrc{}:
      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.RBadCrc{} == sd(s) : Rr.Rs}>, Lsw.NBK(K, Rr.RBadCrc{}, eof, N, lim, zz, hk, h))
    case Rr.RBadSize{}:
      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.RBadSize{} == sd(s) : Rr.Rs}>, Lsw.NBK(K, Rr.RBadSize{}, eof, N, lim, zz, hk, h))
    case Rr.RBadData{}:
      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.RBadData{} == sd(s) : Rr.Rs}>, Lsw.NBK(K, Rr.RBadData{}, eof, N, lim, zz, hk, h))

# the reader's place, input and output windows, status, pieces put out
type Cs is Data:
  Cs{x: Lp.Zf, p: Lr.Pl, l: List<&2, Lp.Od>, crc: U32, cnt: U32, total: U32, from: U32, em: U32, eofr: Bool, s: Sd}

# Exported: the chain of cs in the view z[I, I + N)
def chs(+c: Cs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match c:
    case Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
      C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, sd(s)}, em, Lp.ocd(l)}

# Exported: its status is not damage
def NBC(+c: Cs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {Lsw.cnb(chs(c, d, z, I, N, n, e)) == True{} : Bool}:
  match c:
    case Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
      NBS(s)

# lplace's ZE.RM at any status
def ZEM(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Lp.Zf, x => {zz == Lp.zd(x, d, z, I, N, n, e) : W.Wz}>:
  match h:
    case (+os, +h0):
      match h0:
        case (+pos, +h1):
          match h1:
            case (+s, +h2):
              match h2:
                case (+done, +h3):
                  match h3:
                    case (+D, +h4):
                      match h4:
                        case (+o, +h5):
                          match h5:
                            case (+tl, +h6):
                              match h6:
                                case (+o2, +h7):
                                  match h7:
                                    case (+pad, +h8):
                                      match h8:
                                        case (+B, +h9):
                                          match h9:
                                            case (+k, +h10):
                                              match h10:
                                                case (+ez, +hz):
                                                  (Lp.ZM{os, pos, s, k}, ez)

# the reader's place in its window, at any status that is not damage
def ZEA(+p: Lr.Pl, +s: Sd, +K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RA(K, Lr.pa(p), zz, crc, cnt, from, eof, sd(s), d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Lp.Zf, x => {zz == Lp.zd(x, d, z, I, N, n, e) : W.Wz}>:
  match p:
    case Lr.PMem{+seen}:
      ZEM(K, zz, from, crc, cnt, eof, sd(s), seen, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Lr.PTrl{}:
      match s:
        case SGo{}:
          Lp.ZE.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
        case SFull{}:
          Lp.ZE.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
        case SIn{}:
          Lp.ZE.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
        case SDone{}:
          Lp.ZE.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Lr.PHdr{}:
      Lp.ZE.RH(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Lr.PFst{}:
      Lp.ZE.RH(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Lr.PScan{+flg, +hp}:
      match s:
        case SGo{}:
          Lp.ZE.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
        case SFull{}:
          Lp.ZE.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
        case SIn{}:
          Lp.ZE.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
        case SDone{}:
          Lp.ZE.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)

def DESC2(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +p: Lr.Pl, +s: Sd, +l: List<&2, Lp.Od>, +ea: {at == Lr.pa(p) : Rr.At}, +es: {st == sd(s) : Rr.Rs}, +el: {oc == Lp.ocd(l) : List<&1, C.Oc>}, +rx: Sigma<&2, &2, Lp.Zf, x => {zz == Lp.zd(x, d, z, I, N, n, e) : W.Wz}>) -> Sigma<&2, &2, Cs, cs => {C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, st}, em, oc} == chs(cs, d, z, I, N, n, e) : C.Ch}>:
  match rx:
    case (+x, +ez):
      (Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, (%Equal.sym(W.Wz, zz, Lp.zd(x, d, z, I, N, n, e), ez) : {C.Ch{Rr.Rd{_, crc, cnt, total, from, at, eofr, st}, em, oc} == chs(Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, d, z, I, N, n, e) : C.Ch}; (%Equal.sym(Rr.At, at, Lr.pa(p), ea) : {C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, _, eofr, st}, em, oc} == chs(Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, d, z, I, N, n, e) : C.Ch}; (%Equal.sym(Rr.Rs, st, sd(s), es) : {C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc} == chs(Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, d, z, I, N, n, e) : C.Ch}; (%Equal.sym(List<&1, C.Oc>, oc, Lp.ocd(l), el) : {C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, sd(s)}, em, _} == chs(Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, d, z, I, N, n, e) : C.Ch}; {==})))))

def DESC1(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hr: R4.RI(K, Rr.Rd{zz, crc, cnt, total, from, at, eofr, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +ra: Sigma<&2, &2, Lr.Pl, p => {at == Lr.pa(p) : Rr.At}>, +rs: Sigma<&2, &2, Sd, s => {st == sd(s) : Rr.Rs}>, +rl: Sigma<&2, &2, List<&2, Lp.Od>, l => {oc == Lp.ocd(l) : List<&1, C.Oc>}>) -> Sigma<&2, &2, Cs, cs => {C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, st}, em, oc} == chs(cs, d, z, I, N, n, e) : C.Ch}>:
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +r4):
          match ra:
            case (+p, +ea):
              match rs:
                case (+s, +es):
                  match rl:
                    case (+l, +el):
                      DESC2(zz, crc, cnt, total, from, at, eofr, st, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, p, s, l, ea, es, el, ZEA(p, s, K, zz, crc, cnt, from, eof, d, z, I, N, n, e, lim, Q, G, out, m, (%ea : R4.RA(K, _, zz, crc, cnt, from, eof, sd(s), d, z, I, N, n, e, lim, Q, G, out, m); (%es : R4.RA(K, at, zz, crc, cnt, from, eof, _, d, z, I, N, n, e, lim, Q, G, out, m); r4))))

# Exported: a chain with CI whose status is not damage is chs(cs) for data cs
def DESC(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hb: {Lsw.cnb(c) == True{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Sigma<&2, &2, Cs, cs => {c == chs(cs, d, z, I, N, n, e) : C.Ch}>:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match hci:
            case (+hr, +h2):
              match h2:
                case (+hE, +hO):
                  match hO:
                    case (+W0, +h3):
                      match h3:
                        case (+ou, +h4):
                          DESC1(zz, crc, cnt, total, from, at, eofr, st, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hr, Lr.PA(at), SDE(st, hb), Lp.OCE(oc, W0, Wb, ou))

# Exported: a chain with CI whose status is not damage (any, in a gzip file's mode) is chs(cs) for data cs
def DESCK(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Sigma<&2, &2, Cs, cs => {c == chs(cs, d, z, I, N, n, e) : C.Ch}>:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match hci:
            case (+hr, +h2):
              match hr:
                case (+r1, +r2):
                  match r2:
                    case (+r3, +r4):
                      match h2:
                        case (+hE, +hO):
                          match hO:
                            case (+W0, +h3):
                              match h3:
                                case (+ou, +h4):
                                  DESC1(zz, crc, cnt, total, from, at, eofr, st, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, (r1, (r3, r4)), Lr.PA(at), SDK(K, st, eof, N, lim, zz, hk, r3), Lp.OCE(oc, W0, Wb, ou))

# A round at SNone
# ----------------

def NONE3(+cs: Cs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, stop), t: List<&1, C.Sx>, +fuel: Nat, +sq: Lsw.SWQ(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop, G, m2)>>>:
  match sq:
    case (+m2, +q1):
      match q1:
        case (+hm, +q2):
          match q2:
            case (+ci2, +hk2):
              (m2, (hm, (Lrnd.CEND(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), inb, stop, t), Lrnd.ONE(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, P, v, inb, stop, hy, G, m2, ci2, hk2))))

def NONE2(+cs: Cs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, stop), +hb: {Lsw.cnb(chs(cs, d, z, I, N, n, e)) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(chs(cs, d, z, I, N, n, e)))), Nat.add(U32.to_nat(Lsw.cbc(chs(cs, d, z, I, N, n, e))), Ta.d8(Sx))) == False{} : Bool}, +hci: Lr.CI(chs(cs, d, z, I, N, n, e), chs(cs, d, z, I, N, n, e), chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), t: List<&1, C.Sx>, +fuel: Nat) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop, G, m2)>>>:
  NONE3(cs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P, v, stop, hy, t, fuel, Lsw.SWP(chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, (inb - base : U32), eof2, hs, hN, he, hb, hq, hci))

def NONE1(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, stop), +hb: {Lsw.cnb(c) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(c))), Nat.add(U32.to_nat(Lsw.cbc(c)), Ta.d8(Sx))) == False{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), t: List<&1, C.Sx>, +fuel: Nat, +r: Sigma<&2, &2, Cs, cs => {c == chs(cs, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop, G, m2)>>>:
  match r:
    case (+cs, +ec):
      %Equal.sym(C.Ch, c, chs(cs, d, z, I, N, n, e), ec) : Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, _, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop, G, m2)>>>
      NONE2(cs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P, v, stop, hy, (%ec : {Lsw.cnb(_) == True{} : Bool}; hb), (%ec : {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(_))), Nat.add(U32.to_nat(Lsw.cbc(_)), Ta.d8(Sx))) == False{} : Bool}; hq), (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci), t, fuel)

# Exported: ch_none on a view that is not empty, from a chain c with CI, its
# status not damage, its unused bits at or past the view's first byte inb:
# ch_if after one step of the chain swapped into the view (with CI there
# and not stk: lswp's SWQ)
def NONE(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, stop), +hb: {Lsw.cnb(c) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(c))), Nat.add(U32.to_nat(Lsw.cbc(c)), Ta.d8(Sx))) == False{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), t: List<&1, C.Sx>, +fuel: Nat) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop, base, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), stop), lim, e, stop, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, stop, G, m2)>>>:
  NONE1(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P, v, stop, hy, hb, hq, hci, t, fuel, DESC(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hb, hci))

# A round at SGot
# ---------------

# Exported: the region is hit: the chain is live, at a boundary, at its key
def hitf(p: C.Pp, +key: U32) -> Bool:
  match p:
    case C.Pp{c, +q, +at, +go}:
      go && at && U32.is_eq(q, key)

def CAT(p: C.Pp, -x: C.Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_at(p, x, n, base, eof, stop, key, t, fuel, lim, e) == C.ch_hit(hitf(p, key), Lp.pc(p), x, n, base, eof, stop, key, t, fuel, lim, e) : C.Cr}:
  match p:
    case C.Pp{c, +q, +at, +go}:
      {==}

def SGOT3(+cs: Cs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +key: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, key), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +sq: Lsw.SWQ(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{chs(cs, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(hitf(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2)>>>:
  match sq:
    case (+m2, +q1):
      match q1:
        case (+hm, +q2):
          match q2:
            case (+ci2, +hk2):
              (m2, (hm, (CAT(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), x, n2, inb, eof2, stop, key, t, fuel, lim, e), Lrnd.ONE(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, P, v, inb, key, hy, G, m2, ci2, hk2))))

def SGOT2(+cs: Cs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +key: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, key), +hb: {Lsw.cnb(chs(cs, d, z, I, N, n, e)) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(chs(cs, d, z, I, N, n, e)))), Nat.add(U32.to_nat(Lsw.cbc(chs(cs, d, z, I, N, n, e))), Ta.d8(Sx))) == False{} : Bool}, +hci: Lr.CI(chs(cs, d, z, I, N, n, e), chs(cs, d, z, I, N, n, e), chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{chs(cs, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(hitf(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(chs(cs, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2)>>>:
  SGOT3(cs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P, v, stop, key, hy, x, t, h, fuel, Lsw.SWP(chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, (inb - base : U32), eof2, hs, hN, he, hb, hq, hci))

def SGOT1(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +key: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, key), +hb: {Lsw.cnb(c) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(c))), Nat.add(U32.to_nat(Lsw.cbc(c)), Ta.d8(Sx))) == False{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +r: Sigma<&2, &2, Cs, cs => {c == chs(cs, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{c, base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(hitf(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2)>>>:
  match r:
    case (+cs, +ec):
      %Equal.sym(C.Ch, c, chs(cs, d, z, I, N, n, e), ec) : Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{_, base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(hitf(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2)>>>
      SGOT2(cs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P, v, stop, key, hy, (%ec : {Lsw.cnb(_) == True{} : Bool}; hb), (%ec : {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(_))), Nat.add(U32.to_nat(Lsw.cbc(_)), Ta.d8(Sx))) == False{} : Bool}; hq), (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci), x, t, h, fuel)

# Exported: a round at SGot{view, x, key}, from a chain c with CI, its
# status not damage, its unused bits at or past the view's first byte inb:
# ch_hit (hit or not) after one step to the key of the chain swapped into
# the view
def SGOT(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P: Nat, +v: Nat, +stop: U32, +key: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, key), +hb: {Lsw.cnb(c) == True{} : Bool}, +hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(c))), Nat.add(U32.to_nat(Lsw.cbc(c)), Ta.d8(Sx))) == False{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{c, base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb, eof2, stop}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(hitf(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)), x, n2, inb, eof2, stop, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.adv(1n, C.adv_go(C.place(C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), C.swap(c, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb, key, G, m2)>>>:
  SGOT1(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P, v, stop, key, hy, hb, hq, hci, x, t, h, fuel, DESC(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hb, hci))

# The region not hit
# ------------------

def HIT2(+cs: Cs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hci: Lr.CI(chs(cs, d, z, I, N, n, e), chs(cs, d, z, I, N, n, e), chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk2: {Lp.stk(chs(cs, d, z, I, N, n, e)) == False{} : Bool}, -x: C.Xs, +nv: U32, +eofv: Bool, +key: U32, t: List<&1, C.Sx>, +fuel: Nat) -> Sigma<&2, &2, {C.ch_hit(False{}, chs(cs, d, z, I, N, n, e), x, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G, m)>:
  (Lrnd.CEND(C.adv(1n, C.adv_go(C.place(chs(cs, d, z, I, N, n, e), inb), stop), lim, e, stop, inb), inb, stop, t), Lrnd.ONE(chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, hy, G, m, hci, hk2))

def HIT1(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk2: {Lp.stk(c) == False{} : Bool}, -x: C.Xs, +nv: U32, +eofv: Bool, +key: U32, t: List<&1, C.Sx>, +fuel: Nat, +r: Sigma<&2, &2, Cs, cs => {c == chs(cs, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, {C.ch_hit(False{}, c, x, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G, m)>:
  match r:
    case (+cs, +ec):
      %Equal.sym(C.Ch, c, chs(cs, d, z, I, N, n, e), ec) : Sigma<&2, &2, {C.ch_hit(False{}, _, x, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(_, inb), stop), lim, e, stop, inb), _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G, m)>
      HIT2(cs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, inb, stop, hy, (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci), (%ec : {Lp.stk(_) == False{} : Bool}; hk2), x, nv, eofv, key, t, fuel)

# Exported: ch_hit not hit (in a gzip file's mode), from a chain with CI
# that is not stk: ch_if after one more step to the view's stop
def HIT0(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hk: {R4.isok(K) == True{} : Bool}, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk2: {Lp.stk(c) == False{} : Bool}, -x: C.Xs, +nv: U32, +eofv: Bool, +key: U32, t: List<&1, C.Sx>, +fuel: Nat) -> Sigma<&2, &2, {C.ch_hit(False{}, c, x, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G, m)>:
  HIT1(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, inb, stop, hy, hci, hk2, x, nv, eofv, key, t, fuel, DESCK(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hci))
