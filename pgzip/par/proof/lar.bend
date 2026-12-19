# A good region's records for the run (PAR-PLAN.md 10, item 2): what
# lgr's RG (the region spec_go found, lft's GS) gives the chain. RGD: its
# chunks (CS), table, window, member pieces (PS) and the end byte, the
# same for a region that stops at a block head (RL) or at a member's end
# (RE). JST: its step in ja_loop (ljr2's HJ from lja's JCK and lfin's
# LAST), with its jobs' JL (for lhit2's ACR) and the next table T2, the
# window table of its last Q bytes.
import Base
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./ljr1.bend as Ljr
import ./ljr2.bend as Ljr2

# The region's parts
# ------------------

type RD<-e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -x: Lg1.Xd, -ks: List<&2, Lg1.Cr>, -ms: List<&2, C.Mk>> is Data:
  RD{T: Arr.D.BT, W: List<&2, U32>, G: List<&2, U32>, os: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, done: List<&2, U32>, Dz: List<&2, U32>,
     cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, hT: {Tb.TW(T, W) == True{} : Bool},
     hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool},
     hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>}

# Exported: a region's parts, from lgr's RG
def RGD(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +x: Lg1.Xd, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>,
    rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>) -> RD<e0, lim, Q, T0, W0, G0, done0, D0, x, ks, ms>:
  match rg:
    case Lg1.RL{+t, +T, +G, +os, +pos, +s, +k, +done, +D, +hx, Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hTT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}}:
      %Equal.sym(Lg1.Xd, x, Lg1.XL{t, pos, s, k}, hx) : RD<e0, lim, Q, T0, W0, G0, done0, D0, _, ks, ms>
      RD{T, W, G, os, done1, D1, done, D, cs, hT, hr, hO, hB, Ga.IAT(0, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI), ps}
    case Lg1.RE{+t, +T, +G, +os, +pos, +p, +done, +D, +tl, +hx, Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}}:
      %Equal.sym(Lg1.Xd, x, Lg1.XE{t, pos, p}, hx) : RD<e0, lim, Q, T0, W0, G0, done0, D0, _, ks, ms>
      RD{T, W, G, os, done1, D1, done, D, cs, hT, hr, hO, hB, hat, ps}

# The region's step in ja_loop
# ----------------------------

# its jobs jl (JL from key kk, the region's key), the next table T2 (for
# its last Q bytes), and the step from the jobs of rs0 at the chain's key kc
type JS<-z: List<&2, U32>, -x: Lg1.Xd, -I: Nat, -N: Nat, -n: U32, -d: Nat, -ks: List<&2, Lg1.Cr>, -ms: List<&2, C.Mk>, -vn: U32, -inb: U32, -eof: Bool, -vs: U32, -kk: U32, -kc: U32, -rs0: List<&2, Ljr.Rg>,
    -e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done1: List<&2, U32>, -D1: List<&2, U32>, -os: List<&2, U32>> is Data:
  JS{jl: List<&2, Lj.Jm>, key: U32, T2: Arr.D.BT, hT2: {Tb.TW(T2, Wo.tk(Q, os)) == True{} : Bool}, jr: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key>,
     es: {C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), []} : C.Ja}}

def JST.f(+z: List<&2, U32>, +x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32}, +rs0: List<&2, Ljr.Rg>,
    +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +os: List<&2, U32>,
    +jl: List<&2, Lj.Jm>, +key: U32, +ej: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kk, True{}, []}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, Ljr.acc(rs0)))), Arr.AR.toArr(T), key, True{}, []} : C.Ja},
    +jr: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key>,
    fx: Lfin.FX<x, z, I, N, n, d, ms, Lj.lap(jl, Ljr.acc(rs0)), T, key, True{}, [], inb, eof, vs, Wo.tk(Q, os)>)
    -> JS<z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, rs0, e0, lim, Q, T0, W0, G0, done0, D0, T, W, G, done1, D1, os>:
  match fx:
    case Lfin.FX{+T2, +hT2, +ef}:
      JS{jl, key, T2, hT2, jr, Ljr2.HJ(z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, hk, rs0, T0, jl, T, key, T2, Lfin.xk(x, z, I, N, d), {==}, ej, ef)}

def JST.j(+z: List<&2, U32>, +x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +e0: Nat, +lim: U32, +Q: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32}, +rs0: List<&2, Ljr.Rg>,
    +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +os: List<&2, U32>,
    +hT: {Tb.TW(T, W) == True{} : Bool}, +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat},
    r: Lj.JCX<z, Ljr.acc(rs0), [], e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, ks, T, W, G, done1, D1>)
    -> JS<z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, rs0, e0, lim, Q, T0, W0, G0, done0, D0, T, W, G, done1, D1, os>:
  match r:
    case Lj.JCX{+jl, +key, +ej, +jr}:
      JST.f(z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, hk, rs0, e0, lim, Q, T0, W0, G0, done0, D0, T, W, G, done1, D1, os, jl, key, ej, jr,
        Lfin.LAST(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev, x, ms, Lj.lap(jl, Ljr.acc(rs0)), T, W, os, key, True{}, [], inb, eof, vs, hT, hr, hO, hB, hat))

# Exported: the step of a region taken at the chain's key (kk == kc)
def JST(+z: List<&2, U32>, +x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +e0: Nat, +lim: U32, +Q: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32}, +rs0: List<&2, Ljr.Rg>,
    +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +os: List<&2, U32>,
    +cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>,
    +hT: {Tb.TW(T, W) == True{} : Bool}, +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat})
    -> JS<z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, rs0, e0, lim, Q, T0, W0, G0, done0, D0, T, W, G, done1, D1, os>:
  JST.j(z, x, I, N, n, d, e0, lim, Q, m, P, Q6, ev, ks, ms, vn, inb, eof, vs, kk, kc, hk, rs0, T0, W0, G0, done0, D0, T, W, G, done1, D1, os, hT, hr, hO, hB, hat,
    Lj.JCK(z, Ljr.acc(rs0), [], e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, ks, T, W, G, done1, D1, cs))
