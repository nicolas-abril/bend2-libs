# A region's jobs made (PAR-PLAN.md 8): ja_loop's step at a good region
# (lft's gsx: GS of SPGK) whose key is the one the jobs before it end at
# puts its chunks' jobs (lja's JCK) and its last (lfin's LAST) after them,
# with the next region's key and table.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ../resw.bend as Rw
import ./lgr.bend as Lg1
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lft.bend as Lft

# the step, for a region's reader written out
def JR1.g(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32},
    -js: List<&1, C.Jt>, -w: Array<U32>, -rest: List<&1, C.Sx>, -J1: C.Ja, -R: C.Ja,
    +ej: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{js, w, kk, True{}, rest}, inb, eof, vs) == J1 : C.Ja},
    +ef: {C.ja_fin(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), ms, J1, inb, eof, vs) == R : C.Ja})
    -> {C.ja_step(Lft.gsx(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, ks, ms, vn, inb, eof, vs, kk), C.Ja{js, w, kc, True{}, rest}) == R : C.Ja}:
  %hk : {C.ja_step(Lft.gsx(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, ks, ms, vn, inb, eof, vs, kk), C.Ja{js, w, _, True{}, rest}) == R : C.Ja}
  %Equal.sym(Bool, U32.is_eq(kk, kk), True{}, Nt.ueqr(kk)) : {C.ja_got(_, C.Vw{a, vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), Lg1.arrs(ks), ms}, kk, js, w, kk, rest) == R : C.Ja}
  Equal.trans(C.Ja, C.ja_fin(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), ms, C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{js, w, kk, True{}, rest}, inb, eof, vs), inb, eof, vs), C.ja_fin(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), ms, J1, inb, eof, vs), R,
    Equal.cong(C.Ja, C.Ja, j => C.ja_fin(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), ms, j, inb, eof, vs), C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{js, w, kk, True{}, rest}, inb, eof, vs), J1, ej), ef)

# Exported: ja_loop's step at a good region x (its chunks ks, its members'
# ends ms) at the key the jobs js before it end at: its jobs after them,
# and the next key and table (those of lfin's FX)
def JR1(+z: List<&2, U32>, +x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32},
    +js: List<&2, Lj.Jm>, -rest: List<&1, C.Sx>, +T0: Arr.D.BT, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +key: U32, +T2: Arr.D.BT,
    +ej: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T0), kk, True{}, rest}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, js))), Arr.AR.toArr(T), key, True{}, rest} : C.Ja},
    +ef: {C.ja_fin(Lg1.xw(x, z, I, N, n, d), Rw.blank(), ms, C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, js))), Arr.AR.toArr(T), key, True{}, rest}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, Lj.lap(jl, js)})), Arr.AR.toArr(T2), Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), rest} : C.Ja})
    -> {C.ja_step(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, kk), C.Ja{Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T0), kc, True{}, rest}) == C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, Lj.lap(jl, js)})), Arr.AR.toArr(T2), Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), rest} : C.Ja}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      JR1.g(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(Ws.srd(s)), n, Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.wrap(k, Ws.sph(s)), Ws.slast(s), ks, ms, vn, inb, eof, vs, kk, kc, hk, Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T0), rest, C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, js))), Arr.AR.toArr(T), key, True{}, rest}, C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{Lg1.XL{t, pos, s, k}, T, ms, key, I, N, n, d, inb, eof, vs}, Lj.lap(jl, js)})), Arr.AR.toArr(T2), Lfin.xq(Lg1.XL{t, pos, s, k}, inb), Lfin.xk(Lg1.XL{t, pos, s, k}, z, I, N, d), rest}, ej, ef)
    case Lg1.XE{+t, +pos, +p}:
      JR1.g(H2.AZ(d, Gj.ZW(z, I, N)), p, n, 0, 0, Arr.AR.toArr(t), pos, W.PEnd{}, True{}, ks, ms, vn, inb, eof, vs, kk, kc, hk, Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T0), rest, C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, js))), Arr.AR.toArr(T), key, True{}, rest}, C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{Lg1.XE{t, pos, p}, T, ms, key, I, N, n, d, inb, eof, vs}, Lj.lap(jl, js)})), Arr.AR.toArr(T2), Lfin.xq(Lg1.XE{t, pos, p}, inb), Lfin.xk(Lg1.XE{t, pos, p}, z, I, N, d), rest}, ej, ef)
