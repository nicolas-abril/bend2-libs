# lmt2's KH for ACH's list (PAR-PLAN.md 10): res1 keeps a job's key
# (po_loop's result is a Po, Crc32.fast's a pair), and the first of a
# region's jobs jrv(z, Con{JX, jl}, rest) is lja's JL's first key key0.
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ../resw.bend as Rw
import ../../../proof-kit/packed.bend as Pk
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit2.bend as Lh2
import ./lja.bend as Lj
import ./lhit1.bend as Lh1
import ./lmt2.bend as Lm2
import ./lput0.bend as Lp0
import ../../../proof-kit/lists.bend as Lk

# a region's key
def jbk(j: C.Jb) -> U32:
  match j:
    case C.Jb{x, ms, w, +inb, eof, +vs, +key}:
      key

# res_got, for any pair
def KG(r: Array<U32> & U32, -ps: List<&2, C.Pc>, +k: U32, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, -rest: List<&1, C.Jr>, +q: U32, +h: {key == q : U32})
    -> Lm2.KH(Con{C.res_got(r, ps, k, br, pos, ph, last, inb, eof, vs, key), rest}, q):
  match r:
    case (o, c):
      h

# res_po, for any Po
def KP(st: C.Po, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, -rest: List<&1, C.Jr>, +q: U32, +h: {key == q : U32})
    -> Lm2.KH(Con{C.res_po(st, br, pos, ph, last, inb, eof, vs, key), rest}, q):
  match st:
    case C.Po{o, ps, +from}:
      KG(Crc32.fast(o, from, (pos - from : U32), 0), ps, (pos - from : U32), br, pos, ph, last, inb, eof, vs, key, rest, q, h)

# Exported: a job done keeps its key
def KB(j: C.Jb, -rest: List<&1, C.Jr>, +q: U32, +h: {jbk(j) == q : U32}) -> Lm2.KH(Con{C.res1(j), rest}, q):
  match j:
    case C.Jb{x, ms, w, +inb, eof, +vs, +key}:
      match x:
        case W.Wz{br, o, +pos, ph, last}:
          KP(C.po_loop(List.reverse(&2, C.Mk, ms), C.Po{Rw.res_w(o, pos, w), [], C.hist()}), br, pos, ph, last, inb, eof, vs, key, rest, q, h)

def KJ.f(fu: Nat, +z: List<&2, U32>, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +key: U32,
    +j: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key>, +jj: Lj.Jm, -rest: List<&1, C.Jr>, +h: {jbk(Lj.jb(z, jj)) == key : U32},
    +hf: {Nat.is_lt(Lh1.JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j), fu) == True{} : Bool})
    -> Lm2.KH(Lh1.jrv(z, jl, Con{C.res1(Lj.jb(z, jj)), rest}), key0):
  match fu j:
    case 0n j:
      Nt.lt0.no(Lm2.KH(Lh1.jrv(z, jl, Con{C.res1(Lj.jb(z, jj)), rest}), key0), Lh1.JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j), hf)
    case 1n+(+u) Lj.L0{+e1, +e2, +e3, +e4, +e5, +e6, +e7}:
      %Equal.sym(List<&2, Lj.Jm>, jl, [], e1) : Lm2.KH(Lh1.jrv(z, _, Con{C.res1(Lj.jb(z, jj)), rest}), key0)
      KB(Lj.jb(z, jj), rest, key0, Equal.trans(U32, jbk(Lj.jb(z, jj)), key, key0, h, e7))
    case 1n+(+u) Lj.L1{+j1, +T1, +W1, +G1, +done1, +D1, +key1, +pv, +t, +pos, +bp, +ms, +os, +e1, +hr, +hat, +hO, +hB, +hT1, +ps, +e3, +e4, +e7}:
      %Equal.sym(List<&2, Lj.Jm>, jl, Con{Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, j1}, e1) : Lm2.KH(Lh1.jrv(z, _, Con{C.res1(Lj.jb(z, jj)), rest}), key0)
      KJ.f(u, z, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, j1, T1, W1, G1, done1, D1, key1, pv, Lj.JC{t, T1, pos, bp, ms, key1, inb, eof, vs}, Con{C.res1(Lj.jb(z, jj)), rest}, {==}, hf)

# Exported: the first of a region's jobs (its chunks jl as lja's JL from
# key0, then its last JX) stands at q = key0
def KHX(+z: List<&2, U32>, +e0: Nat, +lim: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +key: U32,
    +j: Lj.JL<e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key>, +x: Lg1.Xd, +ms: List<&2, C.Mk>, +I: Nat, +N: Nat, +n: U32, +d: Nat, -rest: List<&1, C.Jr>, +q: U32, +hq: {key0 == q : U32})
    -> Lm2.KH(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest), q):
  +m = Lh1.JLZ(e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j)
  %hq : Lm2.KH(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, jl}, rest), _)
  KJ.f(1n+m, z, e0, lim, Q, T0, W0, G0, done0, D0, key0, inb, eof, vs, jl, T, W, G, done, D, key, j, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, rest, {==}, Nt.lt.self(m))

# Exported: lhit2's ACR for the first region, from FULT's chain (lmt2's
# ACH), its KH from the region's own JL (KHX); the history's size as a
# word hw (no U32.to_nat(C.hist()) in the context: see PAR-PLAN.md 10's
# checker note)
def ACF(+seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +D: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32,
    +z: List<&2, U32>, rest: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32,
    +e0: Nat, +lr: U32, +Q: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +key0: U32, +inb2: U32, +eof: Bool, +vs: U32, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +key: U32,
    +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lr), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQ: {U32.to_nat(hw) == Q : Nat}, +hW0: {Pk.lenn(W0) == Q : Nat}, +hk0: {key0 == La.sq(Lm2.sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb)) : U32}, +hD0: {D0 == La.sD(Lm2.sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb)) : List<&2, U32>},
    +j: Lj.JL<e0, lr, Q, T0, W0, G0, done0, D0, key0, inb2, eof, vs, jl, T, W, G, done1, D1, key>,
    +x: Lg1.Xd, +ms: List<&2, C.Mk>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +os: List<&2, U32>, +done: List<&2, U32>, +Dz: List<&2, U32>, +hT: {Tb.TW(T, W) == True{} : Bool},
    +hr: {Bool.and(Arr.AR.perf(1n+e0, Lfin.xt(x)), Rep.rep(T, 1n+e0, Lfin.xt(x), os)) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lr)) == True{} : Bool}, +ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>,
    +hc: {crc == Crc32.list(0, D) : U32}, +hn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32})
    -> Sigma<&2, &2, List<&2, La.Rm>, rs => Sigma<&2, &2, La.Sm, s => Sigma<&2, &2, La.RC<Lm2.sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), rs, s>, _ => Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {Bool.and(Arr.AR.perf(1n+e0, y), Rs.BA(1n+e0, y, os)) == True{} : Bool}, _ =>
      Sigma<&2, &2, {C.ac_list(Lh1.jrv(z, Con{Lj.JX{x, T, ms, key, I, N, n, d, inb2, eof, vs}, jl}, rest), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, e, fst, fuel, lim, end) == C.ac_list(rest, Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), e, False{}, fuel, lim, vs) : C.Ce}, _ =>
      Sigma<&2, &2, {Pk.lenn(W) == Q : Nat}, _ => Lp0.BYL(1n+e0, Q, Lk.lapp(W0, G0), rs, Lk.lapp(W, G))>>>>>>>:
  Lm2.ACH(seen, bp, nn, buf, bc, w, pos, crc, cnt, D, total, from, eofr, em, oc, inb, z, rest, e, fst, fuel, lim, end, jl, x, T, ms, key, I, N, n, d, inb2, eof, vs, 1n+e0, os, Dz, hc, hn,
    KHX(z, e0, lr, Q, T0, W0, G0, done0, D0, key0, inb2, eof, vs, jl, T, W, G, done1, D1, key, j, x, ms, I, N, n, d, rest, La.sq(Lm2.sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb)), hk0), Q, Lk.lapp(W0, G0), W, G,
    Lh2.ACR(z, Lm2.sm0(bp, nn, buf, bc, w, pos, D, total, from, eofr, em, inb), oc, rest, e, fst, fuel, lim, end, e0, lr, Q, T0, W0, G0, done0, D0, key0, inb2, eof, vs, jl, T, W, G, done1, D1, key, h3, hlim, (%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQ), hW0, hk0, hD0, j, x, ms, I, N, n, d, os, done, Dz, hT, hr, hat, hO, ps))
