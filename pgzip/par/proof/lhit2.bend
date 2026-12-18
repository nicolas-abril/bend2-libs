# A region's jobs taken over (PAR-PLAN.md 8): from the chain at the region's
# key (lac's Sm), ac_list over the region's jobs in order (its chunks before
# the last, lhit1's RCJ, then its last, lfin's JX) ends with the chain at the
# region's end: the reader crd(nx(x), ..) over the resolved array y (lacc's
# ACC), the last chunk's window put out.
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lpk.bend as Lpk
import ./lpc.bend as Pc
import ./lres1.bend as Lr1
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lput0.bend as Lp0

# the chain's total so far
def stot(s: La.Sm) -> U32:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      tot

# the chain with the reader R, in the view at inb, the window of s put out
def fin(+s: La.Sm, out: List<&1, C.Oc>, R: Rr.Rd, +inb: U32) -> C.Cb:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      C.Cb{C.Ch{R, C.hist(), Con{C.Oc{Arr.AR.toArr(to), em, (pos - em : U32)}, La.ocs(outs, out)}}, inb}

# the last job taken over from s
def ACT(+s: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, -yW: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +e: Nat, +fs: Bool, +fuel: Nat, +lim: U32, +en: U32, +hk: {key == La.sq(s) : U32})
    -> {C.ac_list(Con{C.Jr{yW, ps, c2, k, inb, eof, vs, key}, rest}, La.sta(s, out), e, fs, fuel, lim, en) == C.ac_list(rest, fin(s, out, C.acc_pk(C.pk_loop(ps, C.POk{Crc32.list(0, La.sD(s)), U32.from_nat(List.length(&2, U32, La.sD(s)))}), yW, c2, k, stot(s), eof), inb), e, False{}, fuel, lim, vs) : C.Ce}:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof0, +em, +outs, +base}:
      La.ACS(Arr.AR.toArr(ta), bp, n, buf, cnt, Arr.AR.toArr(to), pos, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), tot, from, eof0, em, La.ocs(outs, out), base, yW, ps, c2, k, inb, eof, vs, key, rest, e, fs, fuel, lim, en, hk)

# the last job resolved
def RXT(+z: List<&2, U32>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +qs: List<&2, C.Pc>, +tp: List<&2, U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool}, _ =>
    {C.res1(Lj.jb(z, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs})) == C.Jr{Lacc.xo(x, Arr.AR.toArr(y), z, I, N, n, d), List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key} : C.Jr}>>

def RXR(+z: List<&2, U32>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e0: Nat, +lr: U32, +W: List<&2, U32>, +os: List<&2, U32>, +qs: List<&2, C.Pc>, +tp: List<&2, U32>,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lr), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hT: {Tb.TW(T, W) == True{} : Bool}, +hW: {U32.to_nat(C.hist()) == Pk.lenn(W) : Nat}, +pc: Pc.PCR<W, ms, qs, os, tp>,
    +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lr)) == True{} : Bool})
    -> RXT(z, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, qs, tp):
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Lr1.RES1(T, Tb.gt.p(T, 256n, W, Pk.lenn(W), hT), Tb.gt.b(T, 256n, W, Pk.lenn(W), hT), W, ms, qs, os, tp, hW, pc, 1n+e0, h3, t, hr, Lh1.HL(e0, lr, os, hO, hlim), pos, hat, Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Ws.wrap(k, Ws.sph(s)), Ws.slast(s), inb, eof, vs, key)
    case Lg1.XE{+t, +pos, +p}:
      Lr1.RES1(T, Tb.gt.p(T, 256n, W, Pk.lenn(W), hT), Tb.gt.b(T, 256n, W, Pk.lenn(W), hT), W, ms, qs, os, tp, hW, pc, 1n+e0, h3, t, hr, Lh1.HL(e0, lr, os, hO, hlim), pos, hat, D.Br{H2.AZ(d, Gj.ZW(z, I, N)), p, n, 0, 0}, W.PEnd{}, True{}, inb, eof, vs, key)

# the chain at the region's end, over the resolved array y
def crx(+x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat) -> Rr.Rd:
  Lacc.crd(Lacc.nx(x), Arr.AR.toArr(y), Crc32.list(0, Dz), U32.from_nat(List.length(&2, U32, Dz)), (stot(s) + (Lacc.xpos(x) - C.hist()) : U32), eof, z, I, N, n, d)

# the jobs of the region, from s0 to the region's end; the bytes of its
# chunks before the last (lput0's BYL, from X0 to W ++ G, |W| = Q)
def AR(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>, +Q: Nat, +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, La.Rm>, rs => Sigma<&2, &2, La.Sm, s => Sigma<&2, &2, La.RC<s0, rs, s>, _ => Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool}, _ =>
    Sigma<&2, &2, {C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, fin(s, out, crx(x, y, Dz, s, eof, z, I, N, n, d), inb), e, False{}, fuel, lim, vs) : C.Ce}, _ =>
    Sigma<&2, &2, {Pk.lenn(W) == Q : Nat}, _ => Lp0.BYL(e1, Q, X0, rs, Lk.lapp(W, G))>>>>>>>

# the equation, from the parts
def ARE(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +D1: List<&2, U32>, +Dz: List<&2, U32>,
    +rs: List<&2, La.Rm>, +s: La.Sm, +rc: La.RC<s0, rs, s>, +al: Lh1.aln(z, rs, jl), +hq: {La.sq(s) == key : U32}, +hd: {La.sD(s) == D1 : List<&2, U32>}, +y: Arr.D.BT, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>,
    +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +eD: {Dz == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk},
    -jx: C.Jr, +ex: {jx == C.Jr{Lacc.xo(x, Arr.AR.toArr(y), z, I, N, n, d), List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key} : C.Jr})
    -> {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, fin(s, out, crx(x, y, Dz, s, eof, z, I, N, n, d), inb), e, False{}, fuel, lim, vs) : C.Ce}:
  %Lacc.ACC(x, Arr.AR.toArr(y), z, I, N, n, d, stot(s), eof, D1, qs, D2, tp, Dz, hU, eD, epk) : {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, fin(s, out, _, inb), e, False{}, fuel, lim, vs) : C.Ce}
  %hd : {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(rest, fin(s, out, C.acc_pk(C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, _), U32.from_nat(List.length(&2, U32, _))}), Lacc.xo(x, Arr.AR.toArr(y), z, I, N, n, d), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), stot(s), eof), inb), e, False{}, fuel, lim, vs) : C.Ce}
  %ACT(s, out, rest, Lacc.xo(x, Arr.AR.toArr(y), z, I, N, n, d), List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), inb, eof, vs, key, e, La.fs1(rs, fst), fuel, lim, La.en1(rs, end), Equal.sym(U32, La.sq(s), key, hq)) : {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == _ : C.Ce}
  %ex : {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(Con{_, rest}, La.sta(s, out), e, La.fs1(rs, fst), fuel, lim, La.en1(rs, end)) : C.Ce}
  %La.ACL(s0, rs, s, out, Con{jx, rest}, e, fst, fuel, lim, end, rc) : {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == _ : C.Ce}
  %Equal.sym(List<&1, C.Jr>, La.jrg(rs, Con{jx, rest}), Lh1.jrv(z, jl, Con{jx, rest}), Lh1.ALG(z, rs, jl, Con{jx, rest}, al)) : {C.ac_list(Lh1.jrv(z, jl, Con{jx, rest}), La.sta(s0, out), e, fst, fuel, lim, end) == C.ac_list(_, La.sta(s0, out), e, fst, fuel, lim, end) : C.Ce}
  {==}

def ARX(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +D1: List<&2, U32>, +Dz: List<&2, U32>,
    +rs: List<&2, La.Rm>, +s: La.Sm, +rc: La.RC<s0, rs, s>, +al: Lh1.aln(z, rs, jl), +hq: {La.sq(s) == key : U32}, +hd: {La.sD(s) == D1 : List<&2, U32>}, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>,
    +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +eD: {Dz == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk},
    +Q: Nat, +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>, +hw: {Pk.lenn(W) == Q : Nat}, +by: Lp0.BYL(e1, Q, X0, rs, Lk.lapp(W, G)),
    rx: RXT(z, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, qs, tp)) -> AR(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz, Q, X0, W, G):
  match rx:
    case (+y, +r1):
      match r1:
        case (+hy, +ex):
          (rs, (s, (rc, (y, (hy, (ARE(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, D1, Dz, rs, s, rc, al, hq, hd, y, qs, tp, D2, hU, eD, epk, C.res1(Lj.jb(z, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs})), ex), (hw, by)))))))

def ARP(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e0: Nat, +lr: U32, +W: List<&2, U32>, +os: List<&2, U32>, +D1: List<&2, U32>, +Dz: List<&2, U32>,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lr), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hT: {Tb.TW(T, W) == True{} : Bool}, +hW: {U32.to_nat(C.hist()) == Pk.lenn(W) : Nat},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lr)) == True{} : Bool},
    +rs: List<&2, La.Rm>, +s: La.Sm, +rc: La.RC<s0, rs, s>, +al: Lh1.aln(z, rs, jl), +hq: {La.sq(s) == key : U32}, +hd: {La.sD(s) == D1 : List<&2, U32>},
    +Q: Nat, +X0: List<&2, U32>, +G: List<&2, U32>, +hw: {Pk.lenn(W) == Q : Nat}, +by: Lp0.BYL(1n+e0, Q, X0, rs, Lk.lapp(W, G)),
    +pk: Lpk.PKR<W, D1, ms, os, Dz>) -> AR(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Q, X0, W, G):
  match pk:
    case Lpk.PKR{+qs, +tp, +D2, +pc, +eD, +epk}:
      ARX(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, D1, Dz, rs, s, rc, al, hq, hd, qs, tp, D2, Lh1.HU(lr, os, tp, Lpk.PLE(W, ms, qs, os, tp, pc), hO), eD, epk, Q, X0, W, G, hw, by,
        RXR(z, x, T, ms, key, I, N, n, d, inb, eof, vs, e0, lr, W, os, qs, tp, h3, hlim, hT, hW, pc, hr, hat, hO))

def ARJ(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e0: Nat, +lr: U32, +Q: Nat, +W: List<&2, U32>, +os: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +done: List<&2, U32>, +Dz: List<&2, U32>,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lr), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +hT: {Tb.TW(T, W) == True{} : Bool},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lr)) == True{} : Bool}, +ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>,
    +G: List<&2, U32>, +X0: List<&2, U32>, rj: Lh1.RJ<z, s0, 1n+e0, X0, jl, Q, W, G, D1, key>) -> AR(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Q, X0, W, G):
  match rj:
    case Lh1.RJ{+rs, +s, +rc, +al, +hq, +hd, +hw, +by}:
      ARP(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e0, lr, W, os, D1, Dz, h3, hlim, hT, Equal.trans(Nat, U32.to_nat(C.hist()), Q, Pk.lenn(W), hQ, Equal.sym(Nat, Pk.lenn(W), Q, hw)), hr, hat, hO, rs, s, rc, al, hq, hd, Q, X0, G, hw, by,
        Lpk.PK(W, done1, D1, ms, os, done, Dz, ps))

# Exported: a region's jobs in order (lja's JL of its chunks before the
# last, then the last, JX) taken over from the chain s0 at its key: the
# chain stands at the region's end, the reader over the resolved array y,
# whose bytes are the region's os; the chunks' windows put out (lac's RC),
# their bytes from W0 ++ G0 to W ++ G (BYL)
def ACR(+z: List<&2, U32>, +s0: La.Sm, -out: List<&1, C.Oc>, -rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32,
    +e0: Nat, +lr: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +key: U32,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lr), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +hW0: {Pk.lenn(W0) == Q : Nat}, +hk0: {key0 == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>},
    +j: Lj.JL<e0, lr, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done1, D1, key>,
    +x: Lg1.Xd, +ms: List<&2, C.Mk>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +os: List<&2, U32>, +done: List<&2, U32>, +Dz: List<&2, U32>, +hT: {Tb.TW(T, W) == True{} : Bool},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lr)) == True{} : Bool}, +ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>)
    -> AR(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Q, Lk.lapp(W0, G0), W, G):
  ARJ(z, s0, out, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e0, lr, Q, W, os, done1, D1, done, Dz, h3, hlim, hQ, hT, hr, hat, hO, ps, G, Lk.lapp(W0, G0),
    Lh1.RCJ(z, s0, e0, lr, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done1, D1, key, h3, hlim, hQ, hW0, hk0, hD0, j))
