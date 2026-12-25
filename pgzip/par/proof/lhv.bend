# The round at a hit whose `ready` flag is True, from CRI to CRI (PAR-PLAN.md
# 10, step 6 (d); written by gen_lhv.py). lhu's ROUNDT gives lhr's FTO: the
# junk J, the run r over the state's views and the chain it leaves (lwin's
# RCR, at r's last region rlh(r)). VW walks lcr2's VR along r: each view of
# the run is an SGot view (RG; RE, RZ and RN clash with lrg's RS/RX hs), and
# the last one gives HY at its stop (vs: SGE against lft's gsx), hB, its
# reader not mid-byte (from the run's records: lxk's XAK) and VR over the views after the run
# rvt(r). HTR: the chain left is CRI with son = True at out' = rev(J) ++
# out, Wb' = Wb ++ J (lstk's xstk, obn kept), the measure below
# B + mesv(rvt(r)) <= mesv(vds) (lhu's RVM). ROUNDHT: lcr2's round, with
# the junk (RRJ).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wout.bend as Wo
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lnfl.bend as Lnf
import ./lround.bend as Lr
import ./lwin.bend as Lw
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lcr2.bend as Lcr2
import ./lgr.bend as Lg1
import ./lft.bend as Lft
import ./lacc.bend as Lacc
import ./lrg.bend as Lrg
import ./lhf.bend as Lhf
import ./lhr.bend as Lhr
import ./lhu.bend as Lhu
import ./lrun1.bend as Lrn1
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./ljr1.bend as Ljr
import ./lstk.bend as Lsk
import ./lxk.bend as Lxk

# Lists and views
# ---------------

def vnil(l: List<&2, Lrg.Vd>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      False{}

def vhd(l: List<&2, Lrg.Vd>, +dv: Lrg.Vd) -> Lrg.Vd:
  match l:
    case Nil{}:
      dv
    case Con{+h, +t}:
      h

def vtl(l: List<&2, Lrg.Vd>) -> List<&2, Lrg.Vd>:
  match l:
    case Nil{}:
      []
    case Con{+h, +t}:
      t

def issg(s: C.Sx) -> Bool:
  match s:
    case C.SNone{vw}:
      False{}
    case C.SOn{+st}:
      False{}
    case C.SGot{vw, x, +key}:
      True{}

def vwst(v: C.Vw) -> U32:
  match v:
    case C.Vw{a, +n, +inb, eof, +stop}:
      stop

# a view's fields
def vdd(v: Lrg.Vd) -> Nat:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      d

def vdI(v: Lrg.Vd) -> Nat:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      I

def vdN(v: Lrg.Vd) -> Nat:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      N

def vdn(v: Lrg.Vd) -> U32:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      n

def vde(v: Lrg.Vd) -> Bool:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      eof

def vdb(v: Lrg.Vd) -> U32:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      inb

def VE.vdd(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1} == Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2} : Lrg.Vd}) -> {d1 == d2 : Nat}:
  Equal.cong(Lrg.Vd, Nat, v => vdd(v), Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}, Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}, h)

def VE.vdI(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1} == Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2} : Lrg.Vd}) -> {I1 == I2 : Nat}:
  Equal.cong(Lrg.Vd, Nat, v => vdI(v), Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}, Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}, h)

def VE.vdN(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1} == Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2} : Lrg.Vd}) -> {N1 == N2 : Nat}:
  Equal.cong(Lrg.Vd, Nat, v => vdN(v), Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}, Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}, h)

def VE.vdn(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1} == Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2} : Lrg.Vd}) -> {n1 == n2 : U32}:
  Equal.cong(Lrg.Vd, U32, v => vdn(v), Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}, Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}, h)

def VE.vde(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1} == Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2} : Lrg.Vd}) -> {e1 == e2 : Bool}:
  Equal.cong(Lrg.Vd, Bool, v => vde(v), Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}, Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}, h)

def VE.vdb(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1} == Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2} : Lrg.Vd}) -> {i1 == i2 : U32}:
  Equal.cong(Lrg.Vd, U32, v => vdb(v), Lrg.Vd{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}, Lrg.Vd{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}, h)

# a view's hB, VR after it at stop s
def NBV(v: Lrg.Vd, +ob: Nat, +B: Nat) -> Data:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      {Nat.is_lt(Nat.add(4n+N, ob), B) == True{} : Bool}

def VRV(v: Lrg.Vd, +s: U32, +vt: List<&2, Lrg.Vd>, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +ob: Nat, +B: Nat, +Tq: Lcr2.Vq) -> Data:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, s, vt, Tq>

# Exported: what VR gives at a run's region h (lrun1's rlh), the views vt
# after it: HY at its view's stop, hB, its reader not mid-byte, VR over vt
def LV(h: Ljr.Hr, +vt: List<&2, Lrg.Vd>, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +ob: Nat, +B: Nat, +Tq: Lcr2.Vq) -> Data:
  match h:
    case Ljr.Hr{+x, +I, +N, +n, +d, +ks, +ms, +vn, +inb, +eof, +vs, +kk}:
      Sigma<&2, &2, Nat, P2 => Sigma<&2, &2, Nat, vv2 => Sigma<&2, &2, Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, vs), _ =>
      Sigma<&2, &2, {Nat.is_lt(Nat.add(4n+N, ob), B) == True{} : Bool}, _ => Sigma<&2, &2, {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}, _ =>
      Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, vs, vt, Tq>>>>>>

# gsx at a region end x is an SGot view
def GSZ(-A: Type, +x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +hz: Lcr2.ZE(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key))) -> A:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Nt.clash.ft(A, hz)
    case Lg1.XE{+t, +pos, +p}:
      Nt.clash.ft(A, hz)

def GSN(-A: Type, +x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -vw: C.Vw, +h: {Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) == C.SNone{vw} : C.Sx}) -> A:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Nt.clash.ft(A, Equal.sym(Bool, True{}, False{}, Equal.cong(C.Sx, Bool, q => issg(q), Lft.gsx(Lg1.xw(Lg1.XL{t, pos, s, k}, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key), C.SNone{vw}, h)))
    case Lg1.XE{+t, +pos, +p}:
      Nt.clash.ft(A, Equal.sym(Bool, True{}, False{}, Equal.cong(C.Sx, Bool, q => issg(q), Lft.gsx(Lg1.xw(Lg1.XE{t, pos, p}, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key), C.SNone{vw}, h)))

# Exported: SGE at gsx: the view's stop is gsx's vs
def GSE(+x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -A2: Array<U32>, +n2: U32, +inb2: U32, +eof2: Bool, +stop2: U32, +key2: U32,
    +h: Lcr2.SGE(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key), A2, n2, inb2, eof2, stop2, key2)) -> {vs == stop2 : U32}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      match h:
        case (+e1, +e2):
          Equal.cong(C.Vw, U32, v => vwst(v), C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), vn, inb, eof, vs}, C.Vw{A2, n2, inb2, eof2, stop2}, e1)
    case Lg1.XE{+t, +pos, +p}:
      match h:
        case (+e1, +e2):
          Equal.cong(C.Vw, U32, v => vwst(v), C.Vw{H2.AZ(d, Gj.ZW(z, I, N)), vn, inb, eof, vs}, C.Vw{A2, n2, inb2, eof2, stop2}, e1)

# gsx keeps the reader
def GXK(+x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> {Lsk.sxk(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key)) == Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) : Bool}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      {==}
    case Lg1.XE{+t, +pos, +p}:
      {==}

# The walk
# --------

# Exported: VR at a run view (lrg's hs: its region is gsx at x) gives LV
def VHZ(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, +hs: {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0) == Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}) : C.Sx}, +vd2: Lrg.Vd, +vt2: List<&2, Lrg.Vd>, +ev: {Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt} == Con{vd2, vt2} : List<&2, Lrg.Vd>}, +hz: Lcr2.ZE(Lrg.vsx(z, vd2, ml, e0))) -> LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq):
  GSZ(LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq), x, z, I, N, n, d, ks, ms, n, inb, eof, vs, kk, (%hs : Lcr2.ZE(_); (%Equal.sym(Lrg.Vd, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vd2, Equal.cong(List<&2, Lrg.Vd>, Lrg.Vd, l => vhd(l, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}), Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, Con{vd2, vt2}, ev)) : Lcr2.ZE(Lrg.vsx(z, _, ml, e0)); hz)))

def VHN(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, +hs: {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0) == Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}) : C.Sx}, +vd2: Lrg.Vd, +vt2: List<&2, Lrg.Vd>, +ev: {Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt} == Con{vd2, vt2} : List<&2, Lrg.Vd>},
    +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +inb2: U32, +eof2: Bool, +stop2: U32, +hsx: {Lrg.vsx(z, vd2, ml, e0) == C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2}} : C.Sx}) -> LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq):
  GSN(LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq), x, z, I, N, n, d, ks, ms, n, inb, eof, vs, kk, C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2},
    Equal.trans(C.Sx, Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0), C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2}}, Equal.sym(C.Sx, Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0), Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), hs), (%Equal.sym(Lrg.Vd, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vd2, Equal.cong(List<&2, Lrg.Vd>, Lrg.Vd, l => vhd(l, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}), Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, Con{vd2, vt2}, ev)) : {Lrg.vsx(z, _, ml, e0) == C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2}} : C.Sx}; hsx)))

def VHG(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, +hs: {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0) == Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}) : C.Sx}, +vd2: Lrg.Vd, +vt2: List<&2, Lrg.Vd>, +ev: {Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt} == Con{vd2, vt2} : List<&2, Lrg.Vd>},
    +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +inb2: U32, +eof2: Bool, +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I0, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2),
    +hB: {Nat.is_lt(Nat.add(4n+N2, ob), B) == True{} : Bool}, +key: U32, +hsg: Lcr2.SGE(Lrg.vsx(z, vd2, ml, e0), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2, key), +hx: {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool},
    +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, Nat.add(I0, Sx), N2, eof2, inb2, stop2, vt2, Tq>, +ok2: Bool, +k2: U32, +vs2: U32, +hvd: {vd2 == Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2} : Lrg.Vd}) -> LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq):
  +ev2 = Equal.trans(Lrg.Vd, Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vd2, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, Equal.sym(Lrg.Vd, vd2, Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, hvd), Equal.sym(Lrg.Vd, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vd2, Equal.cong(List<&2, Lrg.Vd>, Lrg.Vd, l => vhd(l, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}), Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, Con{vd2, vt2}, ev)))
  +ets = Equal.sym(U32, vs, stop2, GSE(x, z, I, N, n, d, ks, ms, n, inb, eof, vs, kk, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2, key, (%hs : Lcr2.SGE(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2, key); (%Equal.sym(Lrg.Vd, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vd2, Equal.cong(List<&2, Lrg.Vd>, Lrg.Vd, l => vhd(l, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}), Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, Con{vd2, vt2}, ev)) : Lcr2.SGE(Lrg.vsx(z, _, ml, e0), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2, key); hsg))))
  +etv = Equal.cong(List<&2, Lrg.Vd>, List<&2, Lrg.Vd>, l => vtl(l), Con{vd2, vt2}, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, Equal.sym(List<&2, Lrg.Vd>, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, Con{vd2, vt2}, ev))
  (P2, (vv2, ((%ets : Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, _); (%VE.vdb(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, _, stop2); (%VE.vde(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, N, n, _, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdn(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, N, _, eof2, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdN(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, _, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdI(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, _, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdd(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(_, z, Nat.add(I0, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2); hy2))))))), ((%ev2 : NBV(_, ob, B); hB), (hx,
    (%etv : Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, vs, _, Tq>; (%ets : Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, _, vt2, Tq>; (%ev2 : VRV(_, stop2, vt2, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq); pv))))))))

# Exported: VR at a run view (lrg's hs: its region is gsx at x) gives LV
def VH(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool,
    +hs: {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0) == Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}) : C.Sx}, +hx: {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}, -vds: List<&2, Lrg.Vd>, +evd: {vds == Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt} : List<&2, Lrg.Vd>}, vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd0, I0, N0, eof0, base0, stop0, vds, Tq>) -> LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq):
  match vr:
    case Lcr2.RE{+ev, +et}:
      Nt.clash.ft(LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq), Equal.cong(List<&2, Lrg.Vd>, Bool, l => vnil(l), Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, [], Equal.trans(List<&2, Lrg.Vd>, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, vds, [], Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd), ev)))
    case Lcr2.RZ{+vd2, +vt2, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
      VHZ(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, hs, vd2, vt2, Equal.trans(List<&2, Lrg.Vd>, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, vds, Con{vd2, vt2}, Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd), ev), hz)
    case Lcr2.RN{+vd2, +vt2, +ev, +inb2, +Sx, +hs2, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      VHN(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, hs, vd2, vt2, Equal.trans(List<&2, Lrg.Vd>, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, vds, Con{vd2, vt2}, Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd), ev), Sx, N2, d2, n2, inb2, eof2, stop2, hsx)
    case Lcr2.RG{+vd2, +vt2, +ev, +inb2, +Sx, +hs2, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      VHG(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, hs, vd2, vt2, Equal.trans(List<&2, Lrg.Vd>, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, vds, Con{vd2, vt2}, Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd), ev), Sx, N2, d2, n2, inb2, eof2, P2, vv2, stop2, hy2, hB, key, hsg, hx, pv, ok2, k2, vs2, hvd)

# LV's VR
def LVR(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +inb: U32, +eof: Bool, +vs: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, +lv: LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq)) -> Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, vs, vt, Tq>:
  match lv:
    case (+P2, +l1):
      match l1:
        case (+vv2, +l2):
          match l2:
            case (+hy, +l3):
              match l3:
                case (+hB, +l4):
                  match l4:
                    case (+hx, +vr):
                      vr

# VR after a run view
def VWT(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, +hs: {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, ml, e0) == Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}) : C.Sx}, +hx: {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}, -vds: List<&2, Lrg.Vd>, +evd: {vds == Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt} : List<&2, Lrg.Vd>}, vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd0, I0, N0, eof0, base0, stop0, vds, Tq>) -> Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, vs, vt, Tq>:
  LVR(x, I, N, n, d, ks, ms, kk, inb, eof, vs, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, VH(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, hs, hx, vds, evd, vr))

# Exported: VR over a run's views gives LV at the run's last region
# LV behind an indexed type: the checker compares the indices (the region,
# the views) instead of unfolding LV's HY
type LVB<-h: Ljr.Hr, -vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq> is Data:
  LB{lv: LV(h, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq)}

def MKB(+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +inb: U32, +eof: Bool, +vs: U32, +vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, +lv: LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq)) -> LVB<Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq>:
  LB{lv}

def UNB(-h: Ljr.Hr, -vt: List<&2, Lrg.Vd>, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, b: LVB<h, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq>) -> LV(h, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq):
  match b:
    case LB{+lv}:
      lv

def VWB(-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, -K: R4.Km, -out: List<&2, U32>, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd0, I0, N0, eof0, base0, stop0, vds, Tq>) -> LVB<Lrn1.rlh(K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), Lrn1.rvt(K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq>:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      MKB(x, I, N, n, d, ks, ms, kk, inb, eof, vs, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, VH(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, hs, Lxk.XAK(K, out, z, I, N, Q, x, G, os, done, Dz, n, d, xa), vds, evd, vr))
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      VWB(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I, N, eof, inb, vs, False{}, K, out, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, VWT(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, hs, Lxk.XAK(K, out, z, I, N, Q, x, G, os, done, Dz, n, d, xa), vds, evd, vr))

def VW(-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, -K: R4.Km, -out: List<&2, U32>, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd0, I0, N0, eof0, base0, stop0, vds, Tq>) -> LV(Lrn1.rlh(K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), Lrn1.rvt(K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq):
  UNB(Lrn1.rlh(K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), Lrn1.rvt(K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, VWB(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq, I0, N0, eof0, base0, stop0, hd0, K, out, T0, W0, G0, done0, D0, kc, rs0, vds, r, vr))

# The chain the run leaves
# ------------------------

# Exported: a round's outcome lhs from a state with measure mo and fin fo:
# some cz2 with CRI at (out, Wb), the measure not up, and down unless fo
def HRT(-lhs: C.Cr, +mo: Nat, +fo: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq) -> Data:
  Sigma<&2, &2, Lcr2.Cz, cz2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {lhs == Lcr2.crz(cz2, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, Lcr2.CRI(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ =>
  Sigma<&2, &2, {Nat.is_lt(mo, Lcr2.mes(cz2, z, e, out, B)) == False{} : Bool}, _ => {Bool.or(fo, Nat.is_lt(Lcr2.mes(cz2, z, e, out, B), mo)) == True{} : Bool}>>>>>

# Exported: HRT with the junk J: at out' = rev(J) ++ out, Wb' = Wb ++ J
def RRJ(-lhs: C.Cr, +mo: Nat, +fo: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq) -> Data:
  Sigma<&2, &2, List<&2, U32>, J => HRT(lhs, mo, fo, K, z, e, lim, Q, List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), ml, e0, Pv, Q6, e32, B, Tq)>

def ORR(+f: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(f, b) == True{} : Bool}:
  match f:
    case True{}:
      {==}
    case False{}:
      h

def CREQ(-c: C.Ch, -c2: C.Ch, +base: U32, +b2: U32, -rs: List<&1, C.Sx>, -rs2: List<&1, C.Sx>, -halt: Bool, -h2: Bool, +ec: {c == c2 : C.Ch}, +eb: {base == b2 : U32}, +er: {rs == rs2 : List<&1, C.Sx>}, +eh: {halt == h2 : Bool}) -> {C.Cr{c, base, rs, halt} == C.Cr{c2, b2, rs2, h2} : C.Cr}:
  Equal.trans(C.Cr, C.Cr{c, base, rs, halt}, C.Cr{c2, base, rs, halt}, C.Cr{c2, b2, rs2, h2}, Equal.cong(C.Ch, C.Cr, q => C.Cr{q, base, rs, halt}, c, c2, ec),
    Equal.trans(C.Cr, C.Cr{c2, base, rs, halt}, C.Cr{c2, b2, rs, halt}, C.Cr{c2, b2, rs2, h2}, Equal.cong(U32, C.Cr, q => C.Cr{c2, q, rs, halt}, base, b2, eb),
      Equal.trans(C.Cr, C.Cr{c2, b2, rs, halt}, C.Cr{c2, b2, rs2, halt}, C.Cr{c2, b2, rs2, h2}, Equal.cong(List<&1, C.Sx>, C.Cr, q => C.Cr{c2, b2, q, halt}, rs, rs2, er),
        Equal.cong(Bool, C.Cr, q => C.Cr{c2, b2, rs2, q}, halt, h2, eh))))

# the state after the run: CRI (son True, the run's last view), the measure
# below M
def HT2(-c: C.Ch, +base: U32, -rs: List<&1, C.Sx>, -halt: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out2: List<&2, U32>, +Wb2: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +ob: Nat, +hk: {R4.isok(K) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +M: Nat, +fo: Bool, +hob: {Lcr2.obn(out2, Wb2, Q) == ob : Nat}, +hM: {Nat.is_lt(Nat.add(B, Lcr2.mesv(B, vt)), 1n+M) == True{} : Bool}, +x: Lg1.Xd, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U32, +vs: U32, +G: List<&2, U32>, +m: Nat, +j: Bool, +eb: {base == inb : U32}, +er: {rs == Con{C.SOn{vs}, Lrg.vsxs(z, vt, ml, e0)} : List<&1, C.Sx>}, +eh: {halt == False{} : Bool}, +hst: {Lp.stk(c) == Lsk.xstk(Lacc.nx(x)) : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m), +P2: Nat, +vv2: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, vs), +hB: {Nat.is_lt(Nat.add(4n+N, ob), B) == True{} : Bool}, +hx: {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}, +vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, vs, vt, Tq>, wr: Sigma<&2, &2, Lcw2.Cw, w => {c == Lcw2.chw(w, d, z, I, N, n, e) : C.Ch}>) -> HRT(C.Cr{c, base, rs, halt}, M, fo, K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq):
  match wr:
    case (+w2, +ec):
      +hm = Lcr1.CWM(j, Lcw2.chw(w2, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m, hk, (%ec : Lw.CW(j, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m); hcw))
      +h3 = Nt.le.trans(1n+Nat.sub(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G))), Nat.add(1n+m, Pk.lenn(out2)), Nat.add(4n+N, Pk.lenn(out2)), Lcr1.SUBLE(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G))), Nt.add.le.l(1n+m, 4n+N, Pk.lenn(out2), hm))
      +h5 = Nt.le.lt(1n+Nat.sub(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G))), Nat.add(4n+N, Pk.lenn(out2)), B, h3, Lcr2.OBW(N, out2, Wb2, Q, B, (%Equal.sym(Nat, Lcr2.obn(out2, Wb2, Q), ob, hob) : {Nat.is_lt(Nat.add(4n+N, _), B) == True{} : Bool}; hB)))
      +h7 = Nt.lt.le(Nat.add(B, Lcr2.mesv(B, vt)), Nat.add(1n+Nat.sub(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G))), Lcr2.mesv(B, vt)), M, Nt.lt.add2(1n+Nat.sub(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps(Lcw2.chw(w2, d, z, I, N, n, e)), Pk.lenn(G))), B, Lcr2.mesv(B, vt), Lcr2.mesv(B, vt), h5, Nt.le.refl(Lcr2.mesv(B, vt))), hM)
      (Lcr2.Cz{w2, j, d, I, N, n, eof, P2, vv2, inb, vs, G, m, True{}, vt}, (False{}, (CREQ(c, Lcw2.chw(w2, d, z, I, N, n, e), base, inb, rs, Con{C.SOn{vs}, Lrg.vsxs(z, vt, ml, e0)}, halt, False{}, ec, eb, er, eh),
        ((hy, ((%ec : Lw.CW(j, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m); hcw), ((%ec : {Lp.stk(_) == False{} : Bool}; Equal.trans(Bool, Lp.stk(c), Lsk.xstk(Lacc.nx(x)), False{}, hst, Lsk.NXK(x, z, I, N, n, d, hx))),
          ((%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), ({==}, (%Equal.sym(Nat, Lcr2.obn(out2, Wb2, Q), ob, hob) : Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, _, B, False{}, I, N, eof, inb, vs, vt, Tq>; vr)))))),
        (Lcr1.LTLE(Lcr2.mes(Lcr2.Cz{w2, j, d, I, N, n, eof, P2, vv2, inb, vs, G, m, True{}, vt}, z, e, out2, B), M, h7), ORR(fo, Nat.is_lt(Lcr2.mes(Lcr2.Cz{w2, j, d, I, N, n, eof, P2, vv2, inb, vs, G, m, True{}, vt}, z, e, out2, B), M), h7))))))

def HT3(-c: C.Ch, +base: U32, -rs: List<&1, C.Sx>, -halt: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out2: List<&2, U32>, +Wb2: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +ob: Nat, +hk: {R4.isok(K) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +M: Nat, +fo: Bool, +hob: {Lcr2.obn(out2, Wb2, Q) == ob : Nat}, +hM: {Nat.is_lt(Nat.add(B, Lcr2.mesv(B, vt)), 1n+M) == True{} : Bool}, +x: Lg1.Xd, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U32, +vs: U32, +G: List<&2, U32>, +m: Nat, +j: Bool, +eb: {base == inb : U32}, +er: {rs == Con{C.SOn{vs}, Lrg.vsxs(z, vt, ml, e0)} : List<&1, C.Sx>}, +eh: {halt == False{} : Bool}, +hst: {Lp.stk(c) == Lsk.xstk(Lacc.nx(x)) : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m), +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +lv: LV(Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq), wr: Sigma<&2, &2, Lcw2.Cw, w => {c == Lcw2.chw(w, d, z, I, N, n, e) : C.Ch}>) -> HRT(C.Cr{c, base, rs, halt}, M, fo, K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq):
  match lv:
    case (+P2, +l1):
      match l1:
        case (+vv2, +l2):
          match l2:
            case (+hy, +l3):
              match l3:
                case (+hB, +l4):
                  match l4:
                    case (+hx, +vr):
                      HT2(c, base, rs, halt, K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq, ob, hk, vt, M, fo, hob, hM, x, d, I, N, n, eof, inb, vs, G, m, j, eb, er, eh, hst, hnf, hcw, P2, vv2, hy, hB, hx, vr, wr)

# Exported: lwin's RCR with LV at its last region: HRT (CRI with son True)
def HTR(lhs: C.Cr, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out2: List<&2, U32>, +Wb2: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +ob: Nat,
    +hk: {R4.isok(K) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +lh: Ljr.Hr, +M: Nat, +fo: Bool, +hob: {Lcr2.obn(out2, Wb2, Q) == ob : Nat}, +hM: {Nat.is_lt(Nat.add(B, Lcr2.mesv(B, vt)), 1n+M) == True{} : Bool},
    +rcr: Lw.RCR(lhs, K, z, e, lim, Q, out2, Wb2, Lrg.vsxs(z, vt, ml, e0), lh), +lv: LV(lh, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq)) -> HRT(lhs, M, fo, K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq):
  match lhs:
    case C.Cr{c, +base, rs, halt}:
      match rcr:
        case (+d, +q0):
          match q0:
            case (+I, +q1):
              match q1:
                case (+N, +q2):
                  match q2:
                    case (+n, +q3):
                      match q3:
                        case (+eof, +q4):
                          match q4:
                            case (+inb, +q5):
                              match q5:
                                case (+vs, +q6):
                                  match q6:
                                    case (+eb, +q7):
                                      match q7:
                                        case (+er, +q8):
                                          match q8:
                                            case (+eh, +q9):
                                              match q9:
                                                case (+x, +q10):
                                                  match q10:
                                                    case (+ks, +q11):
                                                      match q11:
                                                        case (+ms, +q12):
                                                          match q12:
                                                            case (+kk, +q13):
                                                              match q13:
                                                                case (+hlh, +q14):
                                                                  match q14:
                                                                    case (+hst, +q15):
                                                                      match q15:
                                                                        case (+hnf, +q16):
                                                                          match q16:
                                                                            case (+G, +q17):
                                                                              match q17:
                                                                                case (+m, +q18):
                                                                                  match q18:
                                                                                    case (+j, +hcw):
                                                                                      HT3(c, base, rs, halt, K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq, ob, hk, vt, M, fo, hob, hM, x, d, I, N, n, eof, inb, vs, G, m, j, eb, er, eh, hst, hnf, hcw, ks, ms, kk, (%hlh : LV(_, vt, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Tq); lv), Lcw2.CWD(j, c, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m, hk, hcw))

# The round
# ---------

# FTO and VR over its views: RRJ, the measure below mesv(B, vds)
def HTF(lhs: C.Cr, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +hk: {R4.isok(K) == True{} : Bool}, -I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool, +vds: List<&2, Lrg.Vd>, +fo: Bool, +fto: Lhr.FTO(lhs, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, vds), +vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, hd0, I0, N0, eof0, base0, stop0, vds, Tq>) -> RRJ(lhs, Lcr2.mesv(B, vds), fo, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq):
  match fto:
    case (+J, +f1):
      match f1:
        case (+hob, +f2):
          match f2:
            case (+T0, +f3):
              match f3:
                case (+W0, +f4):
                  match f4:
                    case (+G0, +f5):
                      match f5:
                        case (+done0, +f6):
                          match f6:
                            case (+D0, +f7):
                              match f7:
                                case (+kc, +f8):
                                  match f8:
                                    case (+r, +rcr):
                                      (J, HTR(lhs, K, z, e, lim, Q, List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), ml, e0, Pv, Q6, e32, B, Tq, Lcr2.obn(out, Wb, Q), hk, Lrn1.rvt(K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), Lrn1.rlh(K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), Lcr2.mesv(B, vds), fo, hob, Lhu.RVM(B, K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), rcr,
                                        VW(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, Tq, I0, N0, eof0, base0, stop0, hd0, K, List.append(&2, U32, Lk.rev_onto(J, []), out), T0, W0, G0, done0, D0, kc, [], vds, r, vr)))

# Exported: the round from CRI at a hit whose flag is True: CRI again (son
# True, the run's last view) with the run's junk, the measure down
def ROUNDHT(+cz: Lcr2.Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +hh: {Lcr2.hitr(cz, z, e, lim, ml, e0) == True{} : Bool}, +hf: {Lhf.hflr(cz, z, e, lim, ml, e0) == True{} : Bool}, +cri: Lcr2.CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> RRJ(C.ch_round(Lcr2.crz(cz, z, e, ml, e0, h), fuel, lim, e), Lcr2.mes(cz, z, e, out, B), Lcr2.fin(cz), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq):
  match cz:
    case Lcr2.Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      match son:
        case True{}:
          Nt.clash.ft(RRJ(C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, z, e, ml, e0, h), fuel, lim, e), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, z, e, out, B), Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), hh)
        case False{}:
          match cri:
            case (+hy, +c1):
              match c1:
                case (+hcw, +c2):
                  match c2:
                    case (+hsk, +c3):
                      match c3:
                        case (+hnf, +c4):
                          match c4:
                            case (+hdn, +vr):
                              HTF(C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vds}, z, e, ml, e0, h), fuel, lim, e), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hk, I, N, eof, base, stop, False{}, vds, Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vds}),
                                Lhu.ROUNDT(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vds}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, hh, hf, (hy, (hcw, (hsk, (hnf, (hdn, vr)))))), vr)
