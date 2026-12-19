# A region's records for the run (PAR-PLAN.md 10, item 2), from lgr's RG
# (lok's GO): RJ, lar's RGD parts and JST step for its jobs, and XM, how
# it ends: at a block head, not the last block, with lgr's MT there (what
# lok2's NXO takes for the next region), or such that no region may
# follow it (lfin's xh false).
import Base
import ../../../deflate/window.bend as W
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lacc.bend as Lacc
import ./lfin.bend as Lfin
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ./lar.bend as Lar

# How a region ends
# -----------------

# Exported: at a block head, not the last block, with lgr's MT (XM1); or
# no region may follow (XM0)
type XM<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, -x: Lg1.Xd, -G: List<&2, U32>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  XM1{t: Arr.D.BT, pos: U32, r: Hb.RS, oN: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, k: Ws.Sk, hx: {x == Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k} : Lg1.Xd}, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>}
  XM0{hx: {Lfin.xh(x) == False{} : Bool}}

# a phase that is not a block head: the flag is down
def NKF(+k: Ws.Sk, -ph: W.Ph, +l: Bool, +h: {Lfin.hdf(Ws.wrap(k, ph)) == False{} : Bool}) -> {Bool.and(Lfin.hdf(Ws.wrap(k, ph)), l) == False{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.and(b, l), Lfin.hdf(Ws.wrap(k, ph)), False{}, h)

# Exported: a region stopped at the snapshot s
def XMS(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +k: Ws.Sk, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> XM<K, out, z, I, N, Q, Lg1.XL{t, pos, s, k}, G, os, done, D>:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      match last:
        case False{}:
          XM1{t, pos, r, o, fs, ps, k, {==}, mt}
        case True{}:
          XM0{Ljr3.ANDF(Lfin.hdf(Ws.wrap(k, W.PHead{})))}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      XM0{NKF(k, Ws.sph(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Bool.not(fin), Ljr3.HKN(k, Ws.sph(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), {==}, {==}))}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      XM0{NKF(k, W.PSto{left}, Bool.not(fin), Ljr3.HKN(k, W.PSto{left}, {==}, {==}))}
    case Ws.SE{+r, +o, +ps}:
      XM0{NKF(k, W.PEnd{}, False{}, Ljr3.HKN(k, W.PEnd{}, {==}, {==}))}

# Exported: a region that may be followed ends at a block head with its MT
type XH<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, -x: Lg1.Xd, -G: List<&2, U32>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  XH{t: Arr.D.BT, pos: U32, r: Hb.RS, oN: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, k: Ws.Sk, hx: {x == Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k} : Lg1.Xd}, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>}

def XHT(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +x: Lg1.Xd, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +xm: XM<K, out, z, I, N, Q, x, G, os, done, D>, +h: {Lfin.xh(x) == True{} : Bool}) -> XH<K, out, z, I, N, Q, x, G, os, done, D>:
  match xm:
    case XM1{+t, +pos, +r, +oN, +fs, +ps, +k, +hx, +mt}:
      XH{t, pos, r, oN, fs, ps, k, hx, mt}
    case XM0{+hx}:
      Arr.C1.Bool.clash.ft(XH<K, out, z, I, N, Q, x, G, os, done, D>, Equal.trans(Bool, False{}, Lfin.xh(x), True{}, Equal.sym(Bool, Lfin.xh(x), False{}, hx), h))

# Exported: the region's end as lacc's AXL / AXF take it: lgr's MT at
# the reader it stopped at (XAL), or ME after a member's end (XAE)
type XA<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, -x: Lg1.Xd, -G: List<&2, U32>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  XAL{t: Arr.D.BT, pos: U32, s: Ws.Sp, k: Ws.Sk, hx: {x == Lg1.XL{t, pos, s, k} : Lg1.Xd}, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>}
  XAE{t: Arr.D.BT, pos: U32, p: U32, tl: List<&2, U32>, hx: {x == Lg1.XE{t, pos, p} : Lg1.Xd}, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>}

# The region's records
# --------------------

def MAT(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> {U32.to_nat(pos) == Pk.lenn(os) : Nat}:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hTT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      Ga.IAT(0, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI)

# Exported: lar's RGD parts, JST's step from the jobs of rs0 at the
# chain's key kc (the region's kk), and how the region ends
type RJ<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -x: Lg1.Xd, -ks: List<&2, Lg1.Cr>, -ms: List<&2, C.Mk>, -vn: U32, -inb: U32, -eof: Bool, -vs: U32, -kk: U32, -kc: U32, -rs0: List<&2, Ljr.Rg>> is Data:
  RJ{T: Arr.D.BT, W: List<&2, U32>, G: List<&2, U32>, os: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, done: List<&2, U32>, Dz: List<&2, U32>,
     cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, hT: {Tb.TW(T, W) == True{} : Bool},
     hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool},
     hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>,
     js: Lar.JS<z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, rs0, e0, lim, Q, T0, W0, G0, done0, D0, T, W, G, done1, D1, os>, xm: XM<K, out, z, I, N, Q, x, G, os, done, Dz>, xa: XA<K, out, z, I, N, Q, x, G, os, done, Dz>}

# Exported: a good region's records
def GOJ(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +x: Lg1.Xd, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32}, +rs0: List<&2, Ljr.Rg>,
    rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>) -> RJ<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms, vn, inb, eof, vs, kk, kc, rs0>:
  match rg:
    case Lg1.RL{+t, +T, +G, +os, +pos, +s, +k, +done, +D, +hx, Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, +mt}:
      %Equal.sym(Lg1.Xd, x, Lg1.XL{t, pos, s, k}, hx) : RJ<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, _, ks, ms, vn, inb, eof, vs, kk, kc, rs0>
      +hat = MAT(K, out, z, I, N, Q, G, os, pos, s, done, D, mt)
      RJ{T, W, G, os, done1, D1, done, D, cs, hT, hr, hO, hB, hat, ps, Lar.JST(z, Lg1.XL{t, pos, s, k}, I, N, n, d, e0, lim, Q, m, P, Q6, ev, ks, ms, vn, inb, eof, vs, kk, kc, hk, rs0, T0, W0, G0, done0, D0, T, W, G, done1, D1, os, cs, hT, hr, hO, hB, hat), XMS(K, out, z, I, N, Q, t, pos, s, k, G, os, done, D, mt), XAL{t, pos, s, k, {==}, mt}}
    case Lg1.RE{+t, +T, +G, +os, +pos, +p, +done, +D, +tl, +hx, Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}}:
      %Equal.sym(Lg1.Xd, x, Lg1.XE{t, pos, p}, hx) : RJ<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, _, ks, ms, vn, inb, eof, vs, kk, kc, rs0>
      RJ{T, W, G, os, done1, D1, done, D, cs, hT, hr, hO, hB, hat, ps, Lar.JST(z, Lg1.XE{t, pos, p}, I, N, n, d, e0, lim, Q, m, P, Q6, ev, ks, ms, vn, inb, eof, vs, kk, kc, hk, rs0, T0, W0, G0, done0, D0, T, W, G, done1, D1, os, cs, hT, hr, hO, hB, hat), XM0{{==}}, XAE{t, pos, p, tl, {==}, Lg1.ME{o2, M, hp, hPN, hat, hgk, hD, htl, hob, hout, gz}}}
