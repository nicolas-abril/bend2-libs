# The rounds' invariant, measure, ch_rounds and chain (PAR-PLAN.md 10,
# step 6). Written by gen_lcr2.py.
# A Cr between rounds is crz(cz) of data Cz: the chain (lcw2's Cw), its
# view, history G and measure m, whether it is under way to the view's stop
# (son: the rest starts with SOn{stop}), and the views left as lrg's Vd
# (the rest is their vsxs). CRI: HY at the view's base and stop, CW, not
# stk, nfc, done at the stop unless son, and VR: the views left, each
# related to the one before (lcw2's view change, HY at its stop and key,
# 4 + N2 + |out| < B), empty SNone views skipped. The measure mes: B a view
# left, and at SOn 1 + (m + |out|) - (cps + |G|) (lcr1's LOW, CWM, SUBP).
# ROUND: from CRI, a round gives CRI again and the measure falls, or no
# view is left (fin); the hit (ch_hit True) is the hypothesis hh. ROUNDS,
# CHAIN: n rounds (C.ch_rounds, C.chain) by induction on n, the measure
# never up, and down unless n = 0 or fin.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/wrun.bend as Wr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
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
import ./lswp2.bend as Lsw2
import ./lwin.bend as Lw
import ./lcw1.bend as Lcw1
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lgr.bend as Lg1
import ./lrg.bend as Lrg

# The rest of a round's views
# ---------------------------

# an empty SNone view
def ZE(s: C.Sx) -> Data:
  match s:
    case C.SNone{vw}:
      match vw:
        case C.Vw{a, +n2, +inb, eof2, +stop2}:
          {U32.is_eq(n2, 0) == True{} : Bool}
    case C.SOn{+st}:
      {False{} == True{} : Bool}
    case C.SGot{vw, x, +key}:
      {False{} == True{} : Bool}

# an SGot view with its fields
def SGE(s: C.Sx, -A: Array<U32>, +n2: U32, +inb2: U32, +eof2: Bool, +stop2: U32, +key: U32) -> Data:
  match s:
    case C.SNone{vw}:
      {False{} == True{} : Bool}
    case C.SOn{+st}:
      {False{} == True{} : Bool}
    case C.SGot{vw, x, +k}:
      Sigma<&2, &2, {vw == C.Vw{A, n2, inb2, eof2, stop2} : C.Vw}, _ => {k == key : U32}>

# Exported: lrg's VN facts of a view I2 = I + Sx whose spec_go runs (0 <
# Sx unless it is the first view, hd), its region's EV at the regions' lim
# pl_lim(e0), at most the chain's lim (hLL: run.bend's chain runs at
# pl_lim(1 + E0), its regions at pl_lim(E0))
type VX<-z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -e32: Nat, -hd: Bool, -I2: Nat, -Sx: Nat, -N2: Nat, -n2: U32, -d2: Nat, -k2: U32, -inb2: U32> is Data:
  VX{hP1: {Bool.or(hd, Nat.is_lt(0n, Sx)) == True{} : Bool}, hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, hK2: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
     hE2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, hS2: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
     ev2: Lg1.EV<z, I2, N2, n2, d2, Q, C.pl_lim(e0), e0, m, P, Q6>, h6: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, hEd: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool},
     hLL: {U32.is_lt(lim, C.pl_lim(e0)) == False{} : Bool}}

# Exported: VX if ok2 (spec_go runs), nothing otherwise
def OX(+hd: Bool, +ok2: Bool, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +e32: Nat, +I2: Nat, +Sx: Nat, +N2: Nat, +n2: U32, +d2: Nat, +k2: U32, +inb2: U32) -> Data:
  match ok2:
    case True{}:
      VX<z, Q, lim, e0, m, P, Q6, e32, hd, I2, Sx, N2, n2, d2, k2, inb2>
    case False{}:
      {False{} == False{} : Bool}

# Exported: the bound the views' weight B is over (hB): the output's
# length and what of Q the bytes taken before (Wb) leave, so that a hit's
# junk J (out' = rev(J) ++ out, Wb' = Wb ++ J, |Wb| + |J| <= Q) keeps it
def obn(+out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat) -> Nat:
  Nat.add(Pk.lenn(out), Nat.sub(Q, Pk.lenn(Wb)))

# Exported: hB for the output alone
def OBW(+N2: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(4n+N2, Pk.lenn(out)), B) == True{} : Bool}:
  Nt.le.lt(Nat.add(4n+N2, Pk.lenn(out)), Nat.add(4n+N2, obn(out, Wb, Q)), B, Nt.le.add3(4n+N2, Pk.lenn(out), Nat.sub(Q, Pk.lenn(Wb))), h)

# Exported: a view as the chain is at it (I, N, eof, base, stop)
type Vq is Data:
  Vq{I: Nat, N: Nat, eof: Bool, base: U32, stop: U32}

# Exported: the views vds left after the view [I, I + N) (eof, base, stop):
# none (RE), an empty SNone view (RZ), or a view in the input whose region is
# SNone (RN) or SGot (RG), related to the one before as lcw2's rounds take it.
# Each carries its Vd's fields (hvd: the round's stop2 is the Vd's vs, the
# view's own stop, which its region keeps; vs2 is the Vd's stop, where its
# spec_go's segment ends) and, if its spec_go runs (ok2), lrg's VN facts
# (vx: VX), so that VR gives lrg's VC (lvr's VRC); RZ's view has ok False
# (lrg's VZ). hd: the head of vds is the first view a chain meets (lfst's
# FIRST: Sx = 0 there); the views after a view are at hd False. Tq: the
# view the chain is at once every view is gone (RE: the last view's own),
# so a batch's rounds end at a view known before (its last in the input)
type VR<-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -hd: Bool, -I: Nat, -N: Nat, -eof: Bool, -base: U32, -stop: U32, -vds: List<&2, Lrg.Vd>, -Tq: Vq> is Data:
  RE{ev: {vds == [] : List<&2, Lrg.Vd>}, et: {Vq{I, N, eof, base, stop} == Tq : Vq}}
  RZ{vd2: Lrg.Vd, vt: List<&2, Lrg.Vd>, ev: {vds == Con{vd2, vt} : List<&2, Lrg.Vd>}, hz: ZE(Lrg.vsx(z, vd2, ml, e0)), pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd, I, N, eof, base, stop, vt, Tq>, zI: Nat, zN: Nat, zn: U32, zd: Nat, zk: U32, zinb: U32, zeof: Bool, zvs: U32, zstop: U32, hvd: {vd2 == Lrg.Vd{zI, zN, zn, zd, False{}, zk, zinb, zeof, zvs, zstop} : Lrg.Vd}}
  RN{vd2: Lrg.Vd, vt: List<&2, Lrg.Vd>, ev: {vds == Con{vd2, vt} : List<&2, Lrg.Vd>}, inb2: U32, Sx: Nat, hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, hst: {stop == (inb2 << 3n : U32) : U32}, hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, N2: Nat, d2: Nat, n2: U32, eof2: Bool, hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, he: Lv.EOK(eof, eof2, N, Sx, N2), P2: Nat, vv2: Nat, stop2: U32, hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), hB: {Nat.is_lt(Nat.add(4n+N2, ob), B) == True{} : Bool}, hsx: {Lrg.vsx(z, vd2, ml, e0) == C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}} : C.Sx}, hne: {U32.is_eq(n2, 0) == False{} : Bool}, pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, ok2: Bool, k2: U32, vs2: U32, hvd: {vd2 == Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2} : Lrg.Vd}, vx: OX(hd, ok2, z, Q, lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2)}
  RG{vd2: Lrg.Vd, vt: List<&2, Lrg.Vd>, ev: {vds == Con{vd2, vt} : List<&2, Lrg.Vd>}, inb2: U32, Sx: Nat, hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, hst: {stop == (inb2 << 3n : U32) : U32}, hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, N2: Nat, d2: Nat, n2: U32, eof2: Bool, hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, he: Lv.EOK(eof, eof2, N, Sx, N2), P2: Nat, vv2: Nat, stop2: U32, hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), hB: {Nat.is_lt(Nat.add(4n+N2, ob), B) == True{} : Bool}, key: U32, hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), hsg: SGE(Lrg.vsx(z, vd2, ml, e0), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, key), pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, ok2: Bool, k2: U32, vs2: U32, hvd: {vd2 == Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2} : Lrg.Vd}, vx: OX(hd, ok2, z, Q, lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2)}

# The state
# ---------

# Exported: a Cr between rounds as data
type Cz is Data:
  Cz{w: Lcw2.Cw, j: Bool, d: Nat, I: Nat, N: Nat, n: U32, eof: Bool, P: Nat, v: Nat, base: U32, stop: U32, G: List<&2, U32>, m: Nat, son: Bool, vds: List<&2, Lrg.Vd>}

def rst(+son: Bool, +stop: U32, t: List<&1, C.Sx>) -> List<&1, C.Sx>:
  match son:
    case True{}:
      Con{C.SOn{stop}, t}
    case False{}:
      t

# Exported: its Cr
def crz(+cz: Cz, +z: List<&2, U32>, +e: Nat, +ml: Nat, +e0: Nat, +h: Bool) -> C.Cr:
  match cz:
    case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, rst(son, stop, Lrg.vsxs(z, vds, ml, e0)), h}

# the views' part of the measure
def mesv(+B: Nat, +vs: List<&2, Lrg.Vd>) -> Nat:
  match vs:
    case Nil{}:
      0n
    case Con{+x, +t}:
      Nat.add(B, mesv(B, t))

# SOn's part
def mso(+son: Bool, +m: Nat, +o: Nat, +L: Nat) -> Nat:
  match son:
    case True{}:
      1n+Nat.sub(Nat.add(m, o), L)
    case False{}:
      0n

# Exported: the measure
def mes(+cz: Cz, +z: List<&2, U32>, +e: Nat, +out: List<&2, U32>, +B: Nat) -> Nat:
  match cz:
    case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      Nat.add(mso(son, m, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w, d, z, I, N, n, e)), Pk.lenn(G))), mesv(B, vds))

# Exported: no view left
def fin(+cz: Cz) -> Bool:
  match cz:
    case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      match son:
        case True{}:
          False{}
        case False{}:
          match vds:
            case Nil{}:
              True{}
            case Con{+x, +t}:
              False{}

# the round at s is a hit (ch_hit True)
def hitv(s: C.Sx, c: C.Ch, +base: U32, +lim: U32, +e: Nat) -> Bool:
  match s:
    case C.SNone{vw}:
      False{}
    case C.SOn{+st}:
      False{}
    case C.SGot{vw, x, +key}:
      match vw:
        case C.Vw{a, +n2, +inb, eof2, +stop2}:
          Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(c, a, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key)

# Exported: the next round is a hit
def hitr(+cz: Cz, +z: List<&2, U32>, +e: Nat, +lim: U32, +ml: Nat, +e0: Nat) -> Bool:
  match cz:
    case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      match son:
        case True{}:
          False{}
        case False{}:
          match vds:
            case Nil{}:
              False{}
            case Con{+vd2, +vt}:
              hitv(Lrg.vsx(z, vd2, ml, e0), Lcw2.chw(w, d, z, I, N, n, e), base, lim, e)

# Exported: the invariant
def CRI(+cz: Cz, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq) -> Data:
  match cz:
    case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      Sigma<&2, &2, Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), _ => Sigma<&2, &2, Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), _ => Sigma<&2, &2, {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, _ => Sigma<&2, &2, {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, _ => Sigma<&2, &2, {Bool.or(son, Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop)) == True{} : Bool}, _ => VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vds, Tq>>>>>>

# Exported: a round from cr (measure mo, fin fo) gives some cz2 with CRI,
# the measure not up, and down unless fo
def RRX(-cr: C.Cr, +mo: Nat, +fo: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat) -> Data:
  Sigma<&2, &2, Cz, cz2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_round(cr, fuel, lim, e) == crz(cz2, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, CRI(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(mo, mes(cz2, z, e, out, B)) == False{} : Bool}, _ => {Bool.or(fo, Nat.is_lt(mes(cz2, z, e, out, B), mo)) == True{} : Bool}>>>>>

# Exported: the round from cz
def RR(+cz: Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat) -> Data:
  RRX(crz(cz, z, e, ml, e0, h), mes(cz, z, e, out, B), fin(cz), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)

# The step's outcome
# ------------------

# a chain not done is going on
def DNG(+w: Lcw2.Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +base: U32, +stop: U32, +h: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == False{} : Bool}) -> {Ladvn.pgo(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}:
  Lcr1.DNX(Ladvn.pgo(Lcw2.chw(w, d, z, I, N, n, e)), Bool.and(Ladvn.pat(Lcw2.chw(w, d, z, I, N, n, e)), U32.is_le(stop, Ladvn.pq(Lcw2.chw(w, d, z, I, N, n, e), base))), (%Ladvn.PLG(Lcw2.chw(w, d, z, I, N, n, e), base) : {Lp.dn(_, stop) == False{} : Bool}; h))

def STEPB(+b: Bool, -p: C.Pp, +L0: Nat, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G0: List<&2, U32>, +m0: Nat, +vt: List<&2, Lrg.Vd>, +vr: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vt, Tq>, +eb: {Lp.dn(p, stop) == b : Bool}, +G2: List<&2, U32>, +m2: Nat, +j2: Bool, +hcw2: Lw.CW(j2, Lp.pc(p), Lp.pc(p), Lp.pc(p), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), +hsk2: {Lp.stk(Lp.pc(p)) == False{} : Bool}, +hpe: {p == C.place(Lp.pc(p), base) : C.Pp}, +hor: {Bool.or(Lp.dn(p, stop), Nat.is_lt(Nat.add(m2, L0), Nat.add(m0, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{} : Bool}, +hnf: {Lnf.nfc(Lp.pc(p)) == True{} : Bool}, +r: Sigma<&2, &2, Lcw2.Cw, w2 => {Lp.pc(p) == Lcw2.chw(w2, d, z, I, N, n, e) : C.Ch}>) -> Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_if(Lp.dn(p, stop), Lp.pc(p), base, stop, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vt}, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, CRI(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), 1n+Nat.add(4n+N, Pk.lenn(out))) == True{} : Bool}, _ => {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), 1n+Nat.sub(Nat.add(m0, Pk.lenn(out)), L0)) == True{} : Bool}>>>>>>>>>:
  match b:
    case True{}:
      match r:
        case (+w2, +ec):
          (w2, (j2, (G2, (m2, (False{}, (False{}, ((%Equal.sym(Bool, Lp.dn(p, stop), True{}, eb) : {C.ch_if(_, Lp.pc(p), base, stop, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, False{}, vt}, z, e, ml, e0, False{}) : C.Cr}; (%Equal.sym(C.Ch, Lp.pc(p), Lcw2.chw(w2, d, z, I, N, n, e), ec) : {C.ch_if(True{}, _, base, stop, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, False{}, vt}, z, e, ml, e0, False{}) : C.Cr}; {==})), ((hy, ((%ec : Lw.CW(j2, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2); hcw2), ((%ec : {Lp.stk(_) == False{} : Bool}; hsk2), ((%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), ((%ec : {Lp.dn(C.place(_, base), stop) == True{} : Bool}; (%hpe : {Lp.dn(_, stop) == True{} : Bool}; eb)), vr))))), ({==}, {==})))))))))
    case False{}:
      match r:
        case (+w2, +ec):
          +hg = DNG(w2, d, z, I, N, n, e, base, stop, (%ec : {Lp.dn(C.place(_, base), stop) == False{} : Bool}; (%hpe : {Lp.dn(_, stop) == False{} : Bool}; eb)))
          +hL = Lcr1.LOW(j2, Lcw2.chw(w2, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2, (%ec : Lw.CW(j2, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2); hcw2), hg)
          +hmb = Lcr1.CWM(j2, Lcw2.chw(w2, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2, hk, (%ec : Lw.CW(j2, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2); hcw2))
          +i1 = Nt.le.lt(Nat.sub(Nat.add(m2, Pk.lenn(out)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), Nat.add(m2, Pk.lenn(out)), Nat.add(4n+N, Pk.lenn(out)), Lcr1.SUBLE(Nat.add(m2, Pk.lenn(out)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), Nt.lt.add2(m2, 4n+N, Pk.lenn(out), Pk.lenn(out), hmb, Nt.le.refl(Pk.lenn(out))))
          +i2 = Lcr1.SUBP(m2, m0, Pk.lenn(out), L0, Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2)), hL, (%ec : {Nat.is_lt(Nat.add(m2, L0), Nat.add(m0, Nat.add(Lr.cps(_), Pk.lenn(G2)))) == True{} : Bool}; (%eb : {Bool.or(_, Nat.is_lt(Nat.add(m2, L0), Nat.add(m0, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{} : Bool}; hor)))
          (w2, (j2, (G2, (m2, (True{}, (True{}, ((%Equal.sym(Bool, Lp.dn(p, stop), False{}, eb) : {C.ch_if(_, Lp.pc(p), base, stop, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, True{}, vt}, z, e, ml, e0, True{}) : C.Cr}; (%Equal.sym(C.Ch, Lp.pc(p), Lcw2.chw(w2, d, z, I, N, n, e), ec) : {C.ch_if(False{}, _, base, stop, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, True{}, vt}, z, e, ml, e0, True{}) : C.Cr}; {==})), ((hy, ((%ec : Lw.CW(j2, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2); hcw2), ((%ec : {Lp.stk(_) == False{} : Bool}; hsk2), ((%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), ({==}, vr))))), (i1, i2)))))))))

# Exported: after a step p from c0 to the view's stop: the next state, with
# CRI; its SOn part at most 4 + N + |out|, and below c0's
def STEPR(p: C.Pp, p2: C.Pp, +ep: {p == p2 : C.Pp}, -c0: C.Ch, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G0: List<&2, U32>, +m0: Nat, +vt: List<&2, Lrg.Vd>, +vr: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vt, Tq>, +L0: Nat, +hL0: {Nat.add(Lr.cps(c0), Pk.lenn(G0)) == L0 : Nat}, +aqw: Lcw1.AQW(p, c0, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G0, m0), +hnf: {Lnf.nfc(Lp.pc(p)) == True{} : Bool}) -> Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_if(Lp.dn(p, stop), Lp.pc(p), base, stop, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vt}, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, CRI(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), 1n+Nat.add(4n+N, Pk.lenn(out))) == True{} : Bool}, _ => {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), 1n+Nat.sub(Nat.add(m0, Pk.lenn(out)), L0)) == True{} : Bool}>>>>>>>>>:
  match aqw:
    case (+G2, +aqw1):
      match aqw1:
        case (+m2, +aqw2):
          match aqw2:
            case (+j2, +aqw3):
              match aqw3:
                case (+hcw2, +aqw4):
                  match aqw4:
                    case (+hsk2, +aqw5):
                      match aqw5:
                        case (+hpe, +hor):
                          STEPB(Lp.dn(p2, stop), p, L0, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, d, I, N, n, eof, P, v, base, stop, hy, G0, m0, vt, vr, Equal.cong(C.Pp, Bool, q => Lp.dn(q, stop), p, p2, ep), G2, m2, j2, hcw2, hsk2, hpe, (%hL0 : {Bool.or(Lp.dn(p, stop), Nat.is_lt(Nat.add(m2, _), Nat.add(m0, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{} : Bool}; hor), hnf, Lcw2.CWD(j2, Lp.pc(p), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2, hk, hcw2))

# The rounds
# ----------

def RSO2(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +vds: List<&2, Lrg.Vd>, +h: Bool, +eq: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SOn{stop}, Lrg.vsxs(z, vds, ml, e0)}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base)), base, stop, Lrg.vsxs(z, vds, ml, e0)) : C.Cr}, +sr: Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base)), base, stop, Lrg.vsxs(z, vds, ml, e0)) == crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vds}, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, CRI(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), 1n+Nat.add(4n+N, Pk.lenn(out))) == True{} : Bool}, _ => {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), 1n+Nat.sub(Nat.add(m, Pk.lenn(out)), Nat.add(Lr.cps(Lcw2.chw(w, d, z, I, N, n, e)), Pk.lenn(G)))) == True{} : Bool}>>>>>>>>>) -> RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match sr:
    case (+w2, +sr1):
      match sr1:
        case (+j2, +sr2):
          match sr2:
            case (+G2, +sr3):
              match sr3:
                case (+m2, +sr4):
                  match sr4:
                    case (+son2, +sr5):
                      match sr5:
                        case (+h2, +sr6):
                          match sr6:
                            case (+eq2, +sr7):
                              match sr7:
                                case (+cri2, +sr8):
                                  match sr8:
                                    case (+hi, +hii):
                                      (Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vds}, (h2, (Equal.trans(C.Cr, C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SOn{stop}, Lrg.vsxs(z, vds, ml, e0)}, h}, fuel, lim, e), C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base)), base, stop, Lrg.vsxs(z, vds, ml, e0)), crz(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vds}, z, e, ml, e0, h2), eq, eq2), (cri2, (Lcr1.LTLE(mes(Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vds}, z, e, out, B), mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, z, e, out, B), Nt.lt.add2(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), mso(True{}, m, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w, d, z, I, N, n, e)), Pk.lenn(G))), mesv(B, vds), mesv(B, vds), hii, Nt.le.refl(mesv(B, vds)))), Nt.lt.add2(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G2))), mso(True{}, m, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w, d, z, I, N, n, e)), Pk.lenn(G))), mesv(B, vds), mesv(B, vds), hii, Nt.le.refl(mesv(B, vds))))))))

def RSO1(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +vds: List<&2, Lrg.Vd>, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +vr: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vds, Tq>, +h: Bool, +r: Sigma<&2, &2, {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SOn{stop}, Lrg.vsxs(z, vds, ml, e0)}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base)), base, stop, Lrg.vsxs(z, vds, ml, e0)) : C.Cr}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base))) == True{} : Bool}>>) -> RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match r:
    case (+eq, +r1):
      match r1:
        case (+aqw, +nf2):
          RSO2(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, vds, h, eq, STEPR(C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), lim, e, stop, base), {==}, Lcw2.chw(w, d, z, I, N, n, e), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, d, I, N, n, eof, P, v, base, stop, hy, G, m, vds, vr, Nat.add(Lr.cps(Lcw2.chw(w, d, z, I, N, n, e)), Pk.lenn(G)), {==}, aqw, nf2))

# Exported: the round at SOn
def RSO(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +vds: List<&2, Lrg.Vd>, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +vr: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vds, Tq>, +h: Bool) -> RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  RSO1(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, vds, hy, hcw, hsk, hnf, vr, h, Lcw2.RSONW(j, Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hk, hcw, hsk, hnf, Lrg.vsxs(z, vds, ml, e0), h, fuel))

def RN3(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +h: Bool, +m2s: Nat, +eq: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) : C.Cr}, +sr: Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, CRI(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), 1n+Nat.add(4n+N2, Pk.lenn(out))) == True{} : Bool}, _ => {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), 1n+Nat.sub(Nat.add(m2s, Pk.lenn(out)), Nat.add(Lr.cps(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2)), Pk.lenn(G)))) == True{} : Bool}>>>>>>>>>) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match sr:
    case (+w2, +sr1):
      match sr1:
        case (+j2, +sr2):
          match sr2:
            case (+G2, +sr3):
              match sr3:
                case (+m2, +sr4):
                  match sr4:
                    case (+son2, +sr5):
                      match sr5:
                        case (+h2, +sr6):
                          match sr6:
                            case (+eq2, +sr7):
                              match sr7:
                                case (+cri2, +sr8):
                                  match sr8:
                                    case (+hi, +hii):
                                      (Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, (h2, (Equal.trans(C.Cr, C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e), C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)), crz(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2), eq, eq2), (cri2, (Lcr1.LTLE(mes(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, out, B), Nat.add(B, mesv(B, vt)), Nt.lt.add2(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), B, mesv(B, vt), mesv(B, vt), Nt.le.lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), Nat.add(4n+N2, Pk.lenn(out)), B, hi, OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl(mesv(B, vt)))), Nt.lt.add2(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), B, mesv(B, vt), mesv(B, vt), Nt.le.lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), Nat.add(4n+N2, Pk.lenn(out)), B, hi, OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl(mesv(B, vt))))))))

def RN2(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +r: Sigma<&2, &2, {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) : C.Cr}, _ => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb2, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2))) == True{} : Bool}>>>>) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match r:
    case (+eq, +r1):
      match r1:
        case (+m2s, +r2):
          match r2:
            case (+hm, +r3):
              match r3:
                case (+aqw, +nf2):
                  RN3(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, h, m2s, eq, STEPR(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), stop2), lim, e, stop2, inb2), {==}, C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, hy2, G, m2s, vt, pv, Nat.add(Lr.cps(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2)), Pk.lenn(G)), {==}, aqw, nf2))

# Exported: the round at a view whose region is SNone, not empty
def RN1(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vd2: Lrg.Vd, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +hsx: {Lrg.vsx(z, vd2, ml, e0) == C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}} : C.Sx}, +hne: {U32.is_eq(n2, 0) == False{} : Bool}, +pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{Lrg.vsx(z, vd2, ml, e0), Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  %Equal.sym(C.Sx, Lrg.vsx(z, vd2, ml, e0), C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, hsx) : RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{_, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
  RN2(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, pv, h, Lcw2.RNONEW(j, Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb2, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hne, hcw, hdn, hnf, hsk, Lrg.vsxs(z, vt, ml, e0), h, fuel))

# the round at an empty SNone view
def ROUNDZ(s: C.Sx, +w: Lcw2.Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +base: U32, +vt: List<&2, Lrg.Vd>, +ml: Nat, +e0: Nat, +h: Bool, +fuel: Nat, +lim: U32, +hz: ZE(s)) -> {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{s, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Lrg.vsxs(z, vt, ml, e0), False{}} : C.Cr}:
  match s:
    case C.SNone{vw}:
      match vw:
        case C.Vw{a, +n2, +inb2, eof2, +stop2}:
          Lcw2.EZERO(Lcw2.chw(w, d, z, I, N, n, e), a, n2, inb2, eof2, stop2, base, Lrg.vsxs(z, vt, ml, e0), h, fuel, lim, e, hz)
    case C.SOn{+st}:
      Nt.clash.ft({C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SOn{st}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Lrg.vsxs(z, vt, ml, e0), False{}} : C.Cr}, hz)
    case C.SGot{vw, x, +key}:
      Nt.clash.ft({C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{vw, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Lrg.vsxs(z, vt, ml, e0), False{}} : C.Cr}, hz)

def RG3(-x: C.Xs, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +G1: List<&2, U32>, +m1: Nat, +hnh2: {Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key) == False{} : Bool}, +eg: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e) : C.Cr}, +em: {C.ch_hit(False{}, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) : C.Cr}, +sr: Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) == crz(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, CRI(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), 1n+Nat.add(4n+N2, Pk.lenn(out))) == True{} : Bool}, _ => {Nat.is_lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), 1n+Nat.sub(Nat.add(m1, Pk.lenn(out)), Nat.add(Lr.cps(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))), Pk.lenn(G1)))) == True{} : Bool}>>>>>>>>>) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match sr:
    case (+w2, +sr1):
      match sr1:
        case (+j2, +sr2):
          match sr2:
            case (+G2, +sr3):
              match sr3:
                case (+m2, +sr4):
                  match sr4:
                    case (+son2, +sr5):
                      match sr5:
                        case (+h2, +sr6):
                          match sr6:
                            case (+eq2, +sr7):
                              match sr7:
                                case (+cri2, +sr8):
                                  match sr8:
                                    case (+hi, +hii):
                                      (Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, (h2, (Equal.trans(C.Cr, C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e), C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), crz(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2), eg, Equal.trans(C.Cr, C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), C.ch_hit(False{}, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), crz(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2), Equal.cong(Bool, C.Cr, bb => C.ch_hit(bb, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), False{}, hnh2), Equal.trans(C.Cr, C.ch_hit(False{}, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)), crz(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2), em, eq2))), (cri2, (Lcr1.LTLE(mes(Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, out, B), Nat.add(B, mesv(B, vt)), Nt.lt.add2(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), B, mesv(B, vt), mesv(B, vt), Nt.le.lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), Nat.add(4n+N2, Pk.lenn(out)), B, hi, OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl(mesv(B, vt)))), Nt.lt.add2(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), B, mesv(B, vt), mesv(B, vt), Nt.le.lt(mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), Nat.add(4n+N2, Pk.lenn(out)), B, hi, OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl(mesv(B, vt))))))))

def RG2(-x: C.Xs, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hnh2: {Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key) == False{} : Bool}, +eg: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e) : C.Cr}, +r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb2, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))) == True{} : Bool}>>>) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match r:
    case (+m1s, +r1):
      match r1:
        case (+hm, +r2):
          match r2:
            case (+aqw1, +nf1):
              match aqw1:
                case (+G1, +aqw11):
                  match aqw11:
                    case (+m1, +aqw12):
                      match aqw12:
                        case (+j1, +aqw13):
                          match aqw13:
                            case (+hcw1, +aqw14):
                              match aqw14:
                                case (+hsk1, +aqw15):
                                  match aqw15:
                                    case (+hpe1, +hor1):
                                      RG3(x, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, G1, m1, hnh2, eg, Lcw2.EMISS(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), STEPR(C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2), C.adv(1n, C.adv_go(C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), stop2), lim, e, stop2, inb2), {==}, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, hy2, G1, m1, vt, pv, Nat.add(Lr.cps(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))), Pk.lenn(G1)), {==}, Lcw1.ONEW(j1, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, P2, vv2, inb2, stop2, hy2, G1, m1, hcw1, hsk1), Lnf.NFA(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), lim, e, stop2, inb2, nf1)))

def RG1(-x: C.Xs, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hnh2: {Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key) == False{} : Bool}) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  RG2(x, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, hnh2, Lcw2.EGOT(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, x, key, base, Lrg.vsxs(z, vt, ml, e0), h, fuel, lim, e), Lcw2.RGOTW(j, Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb2, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, vv2, key, hyk, hcw, hdn, hnf, hsk))

# Exported: the round at a view whose region is SGot, when it is not a hit
def ROUNDG(s: C.Sx, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hsg: SGE(s, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, key), +hnh: {hitv(s, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == False{} : Bool}) -> RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{s, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match s:
    case C.SNone{vw}:
      Nt.clash.ft(RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{vw}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), hsg)
    case C.SOn{+st}:
      Nt.clash.ft(RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SOn{st}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), hsg)
    case C.SGot{vw, x, +k}:
      match hsg:
        case (+evw, +ek):
          %Equal.sym(C.Vw, vw, C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, evw) : RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{_, x, k}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
          %Equal.sym(U32, k, key, ek) : RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, _}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
          RG1(x, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, (%ek : {hitv(C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, _}, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == False{} : Bool}; (%evw : {hitv(C.SGot{_, x, k}, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == False{} : Bool}; hnh)))

# Exported: a round that is not a hit, from CRI
def ROUNDN(+cz: Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +hnh: {hitr(cz, z, e, lim, ml, e0) == False{} : Bool}, +cri: CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> RR(cz, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match cz:
    case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      match son:
        case True{}:
          match cri:
            case (+hy, +cri1):
              match cri1:
                case (+hcw, +cri2):
                  match cri2:
                    case (+hsk, +cri3):
                      match cri3:
                        case (+hnf, +cri4):
                          match cri4:
                            case (+hdn, +vr):
                              RSO(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, vds, hy, hcw, hsk, hnf, vr, h)
        case False{}:
          match cri:
            case (+hy, +cri1):
              match cri1:
                case (+hcw, +cri2):
                  match cri2:
                    case (+hsk, +cri3):
                      match cri3:
                        case (+hnf, +cri4):
                          match cri4:
                            case (+hdn, +vr):
                              match vr:
                                case RE{+ev, +et}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, [], ev) : RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  (Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, (False{}, ({==}, ((hy, (hcw, (hsk, (hnf, (hdn, RE{{==}, et}))))), (Lcr1.LTIRR(mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, z, e, out, B)), {==})))))
                                case RZ{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  (Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vt}, (False{}, (ROUNDZ(Lrg.vsx(z, vd2, ml, e0), w, d, z, I, N, n, e, base, vt, ml, e0, h, fuel, lim, hz), ((hy, (hcw, (hsk, (hnf, (hdn, pv))))), (Lcr1.LTLE(mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vt}, z, e, out, B), mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, Con{vd2, vt}}, z, e, out, B), Nt.lt.add2(0n, B, mesv(B, vt), mesv(B, vt), hB0, Nt.le.refl(mesv(B, vt)))), Nt.lt.add2(0n, B, mesv(B, vt), mesv(B, vt), hB0, Nt.le.refl(mesv(B, vt))))))))
                                case RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  RN1(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vd2, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, hsx, hne, pv, h)
                                case RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  ROUNDG(Lrg.vsx(z, vd2, ml, e0), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, hsg, (%ev : {hitr(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, z, e, lim, ml, e0) == False{} : Bool}; hnh))

# n rounds
# --------

# no round is sure to be made: n = 0 or the chain halted
def nr(+n: Nat, +h: Bool) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      h

# Exported: n rounds (C.ch_rounds) from cz: done (RD), a state cz2 with
# CRI, the measure not up, and down unless no round was sure to be made
# (nr) or no view was left (fin); or stopped at a hit (RH): the n rounds
# are 1 + p2 rounds from a state cz2 with CRI whose next round is a hit
# (ch_hit True), the measure not up
type RO<-n: Nat, -cz: Cz, -h: Bool, -K: R4.Km, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -out: List<&2, U32>, -Wb: List<&2, U32>, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -B: Nat, -Tq: Vq, -fuel: Nat> is Data:
  RD{cz2: Cz, h2: Bool, eq: {C.ch_rounds(n, crz(cz, z, e, ml, e0, h), fuel, lim, e) == crz(cz2, z, e, ml, e0, h2) : C.Cr}, cri: CRI(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), le: {Nat.is_lt(mes(cz, z, e, out, B), mes(cz2, z, e, out, B)) == False{} : Bool}, st: {Bool.or(nr(n, h), Bool.or(fin(cz), Nat.is_lt(mes(cz2, z, e, out, B), mes(cz, z, e, out, B)))) == True{} : Bool}}
  RH{p2: Nat, cz2: Cz, eq: {C.ch_rounds(n, crz(cz, z, e, ml, e0, h), fuel, lim, e) == C.ch_rounds(1n+p2, crz(cz2, z, e, ml, e0, False{}), fuel, lim, e) : C.Cr}, cri: CRI(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), hit: {hitr(cz2, z, e, lim, ml, e0) == True{} : Bool}, le: {Nat.is_lt(mes(cz, z, e, out, B), mes(cz2, z, e, out, B)) == False{} : Bool}}

def ROUNDSY(+p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +cz1: Cz, +h1: Bool, +eq1: {C.ch_round(crz(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e) == crz(cz1, z, e, ml, e0, h1) : C.Cr}, +le1: {Nat.is_lt(mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), mes(cz1, z, e, out, B)) == False{} : Bool}, +st1: {Bool.or(fin(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), Nat.is_lt(mes(cz1, z, e, out, B), mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B))) == True{} : Bool}, +r2: RO<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO<1n+p, Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match r2:
    case RD{+cz2, +h2, +eq2, +cri2, +le2, +st2}:
      RD{cz2, h2, Equal.trans(C.Cr, C.ch_rounds(1n+p, crz(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), C.ch_rounds(p, crz(cz1, z, e, ml, e0, h1), fuel, lim, e), crz(cz2, z, e, ml, e0, h2), Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round(crz(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), crz(cz1, z, e, ml, e0, h1), eq1), eq2), cri2, Lcr1.LET(mes(cz2, z, e, out, B), mes(cz1, z, e, out, B), mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), le2, le1), Lcr1.STR(fin(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), mes(cz2, z, e, out, B), mes(cz1, z, e, out, B), mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), st1, le2)}
    case RH{+p2, +cz2, +eq2, +cri2, +hit2, +le2}:
      RH{p2, cz2, Equal.trans(C.Cr, C.ch_rounds(1n+p, crz(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), C.ch_rounds(p, crz(cz1, z, e, ml, e0, h1), fuel, lim, e), C.ch_rounds(1n+p2, crz(cz2, z, e, ml, e0, False{}), fuel, lim, e), Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round(crz(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), crz(cz1, z, e, ml, e0, h1), eq1), eq2), cri2, hit2, Lcr1.LET(mes(cz2, z, e, out, B), mes(cz1, z, e, out, B), mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), le2, le1)}

def ROUNDSX(+p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +r1: RR(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), f: @cz1: Cz -> @h1: Bool -> CRI(cz1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq) -> RO<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO<1n+p, Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match r1:
    case (+cz1, +r11):
      match r11:
        case (+h1, +r12):
          match r12:
            case (+eq1, +r13):
              match r13:
                case (+cri1, +r14):
                  match r14:
                    case (+le1, +st1):
                      ROUNDSY(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, cz1, h1, eq1, le1, st1, f(cz1, h1, cri1))

def ROUNDSB(+b: Bool, +p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +eb: {hitr(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == b : Bool}, +cri: CRI(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), f: @cz1: Cz -> @h1: Bool -> CRI(cz1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq) -> RO<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO<1n+p, Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match b:
    case True{}:
      RH{p, Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, {==}, cri, eb, Lcr1.LTIRR(mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B))}
    case False{}:
      ROUNDSX(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, ROUNDN(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, eb, cri), f)

# Exported: k rounds (C.ch_rounds) from CRI, by induction on k
def ROUNDS(+k: Nat, +cz: Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +cri: CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> RO<k, cz, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match k:
    case 0n:
      RD{cz, h, {==}, cri, Lcr1.LTIRR(mes(cz, z, e, out, B)), {==}}
    case 1n+(+p):
      match cz:
        case Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
          match h:
            case True{}:
              RD{Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, {==}, cri, Lcr1.LTIRR(mes(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B)), {==}}
            case False{}:
              ROUNDSB(hitr(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0), p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, {==}, cri, cz1 => h1 => c1 => ROUNDS(p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, c1))

# Exported: the chain (C.chain) through k rounds from the state cz with CRI
# is ch_rounds from crz(cz), so ROUNDS's outcome
def CHAIN(+k: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +cri: CRI(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> Sigma<&2, &2, {C.chain(k, fuel, rst(son, stop, Lrg.vsxs(z, vds, ml, e0)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e) == C.ch_rounds(k, crz(Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e) : C.Cr}, _ => RO<k, Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>>:
  ({==}, ROUNDS(k, Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, cri))
