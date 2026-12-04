# gzip decode at tar's extract depth, part 4: gzl.bend's chain (GZK, GZ2,
# GZU, GZCC, GZIP, GZIP.t, GZIP.c, PROOF.bend's LG) for Gz.decode of the
# gzip stream packed as Tar.run_extract packs it, concluding the output
# array (gzd3's GZC8 at the bottom). GZD is the exported law.
import Base
import ../../deflate/proof/spec.bend as Sp
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/bytes.bend as By
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/concat.bend as Cn
import ../../deflate/proof/enloop.bend as El
import ../../deflate/proof/top0.bend as T0
import ../../deflate/proof/entile4.bend as E4
import ../../deflate/proof/dsi.bend as Dsi
import ../../deflate/proof/gzc.bend as Gc
import ../../deflate/proof/bhist.bend as Bh
import ../../deflate/proof/stl1.bend as F
import ../../deflate/proof/stl2.bend as B2
import ../../deflate/proof/stl3.bend as B3
import ../../deflate/proof/stl4.bend as B4
import ../../deflate/proof/stl6.bend as B6
import ../../deflate/proof/gzh.bend as Gh
import ../../deflate/proof/gzl.bend as Gl
import ../../deflate/proof/bln3.bend as Bl3
import ./gzd3.bend as G3
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../gzip-frame/gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../core.bend as Tar

# GZK with Gz.decode at tar's depth and the output array: the header Sink HD, the batches' Sinks and the
# trailer Sink TR, for a Data copy of the batches, given STR3's facts and
# the header's and trailer's bytes
def GZK.a(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, HD: Words.Sink, TR: Words.Sink, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == R.len(R.all_bytes(B4.up(Con{b, t}))) : U32},
    +eH: {R.sink_onto(HD, []) == [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] : List<&2, U32>}, +eTR: {R.sink_onto(TR, []) == [t0, t1, t2, t3, s0, s1, s2, s3] : List<&2, U32>},
    +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {R.large(R.all_bytes(B4.up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +Z: List<&2, U32>, +T: List<&2, U32>, +M: Nat,
    +eZ: {Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], []), []) == Z : List<&2, U32>}, +eT: {R.all_bytes(B4.up(Con{b, t})) == T : List<&2, U32>}, +eM: {F.MB(B4.up(Con{b, t}), Cb) == M : Nat},
    +eb: {Sp.bbits(Z) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hs: {St.sem(fs, []) == St.onto(R.bytes(T), []) : List<&2, U32>}, +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M) == True{} : Bool},
    +N: Nat, +J: Nat, +eN: {Pk.lenn(R.all_bytes(B4.up(Con{b, t}))) == N : Nat}, +eM2: {F.MB(B4.up(Con{b, t}), Cb) == Nat.add(B2.tri(N), B2.CB(J, Cb)) : Nat}, +hJ: {Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)) == True{} : Bool})
    -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), []))), Tar.llen(R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), []))), R.len(R.all_bytes(B4.up(Con{b, t})))) : Array<U32> & U32}:
  +hT0 = B2.large.bd(d, hd1, hq, hd2, R.all_bytes(B4.up(Con{b, t})), big)
  +hN = Equal.trans(Bool, Nat.is_lt(N, 1n+Arr.AR.P2(1n+d)), Nat.is_lt(Pk.lenn(R.all_bytes(B4.up(Con{b, t}))), 1n+Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Arr.AR.P2(1n+d)), N, Pk.lenn(R.all_bytes(B4.up(Con{b, t}))), Equal.sym(Nat, Pk.lenn(R.all_bytes(B4.up(Con{b, t}))), N, eN)), hT0)
  +eNT = Equal.trans(Nat, Pk.lenn(T), Pk.lenn(R.all_bytes(B4.up(Con{b, t}))), N, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T, R.all_bytes(B4.up(Con{b, t})), Equal.sym(List<&2, U32>, R.all_bytes(B4.up(Con{b, t})), T, eT)), eN)
  +eMM = Equal.trans(Nat, M, F.MB(B4.up(Con{b, t}), Cb), Nat.add(B2.tri(N), B2.CB(J, Cb)), Equal.sym(Nat, F.MB(B4.up(Con{b, t}), Cb), M, eM), eM2)
  +hS = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+Nat.add(B2.tri(N), B2.CB(J, Cb))), Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+k), Nat.add(B2.tri(N), B2.CB(J, Cb)), M, Equal.sym(Nat, M, Nat.add(B2.tri(N), B2.CB(J, Cb)), eMM)), hl)
  +hJ0 = Equal.trans(Bool, Nat.is_lt(J, 1n+1n+Arr.AR.P2(e)), Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+1n+Arr.AR.P2(e)), J, Nat.add(J, 0n), Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J))), hJ)
  +f = B3.FIN(Pk.lenn(Z), N, J, Cb, Arr.AR.P2(e), Arr.AR.P2(d), hS, hN, hJ0, hC)
  +hw2 = E4.Z1(fs, Q, eQ, hw)
  +eS = Equal.trans(Nat, Pk.lenn(St.sem(fs, [])), Pk.lenn(St.onto(R.bytes(T), [])), N, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(fs, []), St.onto(R.bytes(T), []), hs),
    Equal.trans(Nat, Pk.lenn(St.onto(R.bytes(T), [])), Nat.add(St.lenb(R.bytes(T)), 0n), N, Ta.onto.len(R.bytes(T), []),
      Equal.trans(Nat, Nat.add(St.lenb(R.bytes(T)), 0n), St.lenb(R.bytes(T)), N, Arr.C4.Nat.add_zero(St.lenb(R.bytes(T))),
        Equal.trans(Nat, St.lenb(R.bytes(T)), Pk.lenn(R.bytes(T)), N, Ta.lenb.lenn(R.bytes(T)),
          Equal.trans(Nat, Pk.lenn(R.bytes(T)), Pk.lenn(T), N, T0.bytes.len(T), eNT)))))
  +hM = Ta.M1024(d, N, hN, h1023)
  +hNN = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 1024n), 1n+Lk.Bd(d)), Pk.lenn(St.sem(fs, [])), N, eS), hM)
  +hBT = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(T), 20n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 20n), 1n+Lk.Bd(d)), Pk.lenn(T), N, eNT), B3.WKN(N, 20n, 1024n, Lk.Bd(d), {==}, hM))
  +hn = Equal.trans(Nat, U32.to_nat(R.len(T)), Pk.lenn(Lk.rev_onto(T, [])), Pk.lenn(St.sem(fs, [])), Dsi.len.v(T, d, hd2, hBT),
    Equal.trans(Nat, Pk.lenn(Lk.rev_onto(T, [])), Pk.lenn(T), Pk.lenn(St.sem(fs, [])), Ta.ro.len0(T), Equal.trans(Nat, Pk.lenn(T), N, Pk.lenn(St.sem(fs, [])), eNT, Equal.sym(Nat, Pk.lenn(St.sem(fs, [])), N, eS))))
  +hnU = Equal.trans(Nat, U32.to_nat(R.len(R.all_bytes(B4.up(Con{b, t})))), U32.to_nat(R.len(T)), Pk.lenn(St.sem(fs, [])), Equal.cong(List<&2, U32>, Nat, l => U32.to_nat(R.len(l)), R.all_bytes(B4.up(Con{b, t})), T, eT), hn)
  +g = G3.GZC8(Z, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hF, t0, t1, t2, t3, s0, s1, s2, s3, R.len(R.all_bytes(B4.up(Con{b, t}))), hI, fs, Pd, eb, hne, hw2, d, hd2, f, hnU, d, hd2, hNN)
  +ePK = Equal.trans(Arr.D.BT, Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), St.sem(fs, [])), Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(T, [])), Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), [])), G3.PS(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), fs, T, hs), Equal.cong(List<&2, U32>, Arr.D.BT, l => Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(l, [])), T, R.all_bytes(B4.up(Con{b, t})), Equal.sym(List<&2, U32>, R.all_bytes(B4.up(Con{b, t})), T, eT)))
  +eC = Equal.trans(List<&2, U32>, Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], [TR]), []), Cn.lapp(Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], []), []), Cn.catb([TR], [])), Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]),
    Gl.SPR(B4.up(t), b, level, [], [TR], []),
    Equal.trans(List<&2, U32>, Cn.lapp(Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], []), []), Cn.catb([TR], [])), Cn.lapp(Z, Cn.catb([TR], [])), Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Cn.lapp(l, Cn.catb([TR], [])), Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], []), []), Z, eZ),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Cn.lapp(Z, l), Cn.catb([TR], []), [t0, t1, t2, t3, s0, s1, s2, s3], eTR)))
  +eCB = Equal.trans(List<&2, U32>, R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Cn.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Cn.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
    Bh.cat.app([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Equal.cong(List<&2, U32>, List<&2, U32>, l => Cn.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], l), R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3]), Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]), Bh.cat.app(Z, [t0, t1, t2, t3, s0, s1, s2, s3])))
  +eG = Equal.trans(List<&2, U32>, R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), R.sinks_onto(Con{HD, []}, Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], [TR]), [])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
    Cn.SO(R.stream_parts(level, B4.up(Con{b, t}), [], [TR]), Con{HD, []}, []),
    Equal.trans(List<&2, U32>, R.sink_onto(HD, Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], [TR]), [])), R.sink_onto(HD, Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => R.sink_onto(HD, l), Cn.catb(R.stream_parts(level, B4.up(Con{b, t}), [], [TR]), []), Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]), eC),
      Equal.trans(List<&2, U32>, R.sink_onto(HD, Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Cn.lapp(R.sink_onto(HD, []), Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
        F.so.split3(HD, [], Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
        Equal.trans(List<&2, U32>, Cn.lapp(R.sink_onto(HD, []), Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Cn.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Cn.lapp(l, Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.sink_onto(HD, []), [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], eH),
          Equal.sym(List<&2, U32>, R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Cn.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], Cn.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), eCB)))))
  Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), []))), Tar.llen(R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), 0)), Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), []))), Tar.llen(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), []))), R.len(R.all_bytes(B4.up(Con{b, t})))),
    Equal.cong(List<&2, U32>, Array<U32> & U32, l => Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(l, 0) >> 2n) + 4 : U32)), Lk.rev_onto(l, []))), Tar.llen(l, 0)), R.sinks_bytes(Con{HD, R.stream_parts(level, B4.up(Con{b, t}), [], [TR])}), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), eG),
    Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), []))), Tar.llen(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), St.sem(fs, []))), R.len(R.all_bytes(B4.up(Con{b, t})))), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), []))), R.len(R.all_bytes(B4.up(Con{b, t})))), g,
      Equal.cong(Arr.D.BT, Array<U32> & U32, u => (Arr.AR.toArr(u), R.len(R.all_bytes(B4.up(Con{b, t})))), Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), St.sem(fs, [])), Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), [])), ePK)))

def GZ2.a(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, +crc: U32, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {R.large(R.all_bytes(B4.up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    sf: F.SF(level, B4.up(Con{b, t}), [], Q, Cb), cn: B2.CNO(B4.up(Con{b, t}), 0n, e, Cb)) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), []))), R.len(R.all_bytes(B4.up(Con{b, t})))) : Array<U32> & U32}:
  match sf:
    case (+fs, sf0):
      match sf0:
        case (+Pd, sf1):
          match sf1:
            case (+Z, sf2):
              match sf2:
                case (+T, sf3):
                  match sf3:
                    case (+M, sf4):
                      match sf4:
                        case (+eZ, sf5):
                          match sf5:
                            case (+eT, sf6):
                              match sf6:
                                case (+eM, sf7):
                                  match sf7:
                                    case (+eb, sf8):
                                      match sf8:
                                        case (+hs, sf9):
                                          match sf9:
                                            case (+hw, sf10):
                                              match sf10:
                                                case (+hne, +hl):
                                                    match cn:
                                                      case (+N, cn0):
                                                        match cn0:
                                                          case (+J, cn1):
                                                            match cn1:
                                                              case (+eN, cn2):
                                                                match cn2:
                                                                  case (+eM2, +hJ):
                                                                      Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), 0)), Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, B4.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, R.len(R.all_bytes(B4.up(Con{b, t}))))])}), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, B4.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, R.len(R.all_bytes(B4.up(Con{b, t}))))])}), []))), Tar.llen(R.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, B4.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, R.len(R.all_bytes(B4.up(Con{b, t}))))])}), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(Con{b, t}))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(Con{b, t})), []))), R.len(R.all_bytes(B4.up(Con{b, t})))),
                                                                        Equal.cong(List<&2, U32>, Array<U32> & U32, l => Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(l, 0) >> 2n) + 4 : U32)), Lk.rev_onto(l, []))), Tar.llen(l, 0)), R.gz_stream(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t})))), R.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, B4.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, R.len(R.all_bytes(B4.up(Con{b, t}))))])}), Gl.GZE(level, crc, B4.up(Con{b, t}), R.len(R.all_bytes(B4.up(Con{b, t}))))),
                                                                        GZK.a(level, b, t, Gz.header(Words.sink_new(), level), Gz.trailer(Words.sink_new(), crc, R.len(R.all_bytes(B4.up(Con{b, t})))), U32.and(31, 255), U32.and(139, 255), U32.and(8, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 255), U32.and(3, 255), {==}, U32.and(U32.and(crc, 255), 255), U32.and(U32.and(U32.shrn(crc, 8n), 255), 255), U32.and(U32.and(U32.shrn(crc, 16n), 255), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(U32.and(R.len(R.all_bytes(B4.up(Con{b, t}))), 255), 255), U32.and(U32.and(U32.shrn(R.len(R.all_bytes(B4.up(Con{b, t}))), 8n), 255), 255), U32.and(U32.and(U32.shrn(R.len(R.all_bytes(B4.up(Con{b, t}))), 16n), 255), 255), U32.and(U32.shrn(R.len(R.all_bytes(B4.up(Con{b, t}))), 24n), 255), Gh.HI(R.len(R.all_bytes(B4.up(Con{b, t})))), Gh.HDRB(level), Gh.TRLB(crc, R.len(R.all_bytes(B4.up(Con{b, t})))), Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, fs, Pd, Z, T, M, eZ, eT, eM, eb, hs, hw, hne, hl, N, J, eN, eM2, hJ))

def GZU.a(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(B4.up(c)) == True{} : Bool}, +big: {R.large(R.all_bytes(B4.up(c))) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {R.pow2(13n) == R.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, B4.up(c), [], Q, Cb)) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(c))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(c)), []))), R.len(R.all_bytes(B4.up(c)))) : Array<U32> & U32}:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft({Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up([]), R.len(R.all_bytes(B4.up([])))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up([]), R.len(R.all_bytes(B4.up([])))), []))), Tar.llen(R.gz_stream(level, crc, B4.up([]), R.len(R.all_bytes(B4.up([])))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up([]))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up([])), []))), R.len(R.all_bytes(B4.up([])))) : Array<U32> & U32}, ok)
    case Con{+b, +t}:
      GZ2.a(level, b, t, crc, Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, F.SFOLD(B4.up(t), b, level, [], Q, Cb, bl), B2.CNT(B4.up(Con{b, t}), 0, 0n, e, he, he2, hqe, Cb, {==}, {==}, ok))

def GZCC.a(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {B4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {R.pow2(13n) == R.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, bs, [], Q, Cb)) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))) : Array<U32> & U32}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, R.batches_ok(B4.up(c)), R.batches_ok(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.batches_ok(l), B4.up(c), bs, ec), ok)
      +big2 = Equal.trans(Bool, R.large(R.all_bytes(B4.up(c))), R.large(R.all_bytes(bs)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.large(R.all_bytes(l)), B4.up(c), bs, ec), big)
      +res = GZU.a(level, crc, c, ok2, big2, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, B4.CAST(level, bs, c, Q, Cb, ec, bl))
      Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)), Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))),
        Equal.cong(List<&1, List<&2, U32>>, Array<U32> & U32, l => Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, l, R.len(R.all_bytes(l))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, l, R.len(R.all_bytes(l))), []))), Tar.llen(R.gz_stream(level, crc, l, R.len(R.all_bytes(l))), 0)), bs, B4.up(c), Equal.sym(List<&1, List<&2, U32>>, B4.up(c), bs, ec)),
        Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(c))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(c)), []))), R.len(R.all_bytes(B4.up(c)))), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))), res, Equal.cong(List<&1, List<&2, U32>>, Array<U32> & U32, l => (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(l)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(l), []))), R.len(R.all_bytes(l))), B4.up(c), bs, ec)))


# the gzip decode given the per-batch list and the exponents' closed facts
def GZIP.a(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {R.pow2(13n) == R.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, bs, [], Q, Cb)) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))) : Array<U32> & U32}:
  GZCC.a(level, crc, bs, B4.DUP(bs), ok, big, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, bl)

# the gzip decode given the per-batch list (stl1's BL at Q = 2^15,
# Cb = Bd(13)), as gzl's GZIP.t
def GZIP.a.t(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}, bl: F.BL(level, bs, [], Sp.p2(15n), Lk.Bd(13n))) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))) : Array<U32> & U32}:
  GZIP.a(level, crc, bs, ok, big, Sp.p2(15n), {==}, Lk.Bd(13n), 29n, {==}, {==}, {==}, 13n, {==}, {==}, {==}, B6.HC(13n, 29n, 10n, {==}, {==}), B6.H1023(13n, 29n, 10n, {==}, {==}), bl)

# as gzl's GZIP.c: the decode for bs from the per-batch list of a Data copy c
def GZIP.a.c(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {B4.up(c) == bs : List<&1, List<&2, U32>>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}, bl: F.BL(level, B4.up(c), [], Sp.p2(15n), Lk.Bd(13n))) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))) : Array<U32> & U32}:
  +res = GZIP.a.t(level, crc, B4.up(c), B6.OKc(bs, c, ec, ok), B6.BIGc(bs, c, ec, big), bl)
  Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)), Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))),
    Equal.cong(List<&1, List<&2, U32>>, Array<U32> & U32, l => Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, l, R.len(R.all_bytes(l))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, l, R.len(R.all_bytes(l))), []))), Tar.llen(R.gz_stream(level, crc, l, R.len(R.all_bytes(l))), 0)), bs, B4.up(c), Equal.sym(List<&1, List<&2, U32>>, B4.up(c), bs, ec)),
    Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), []))), Tar.llen(R.gz_stream(level, crc, B4.up(c), R.len(R.all_bytes(B4.up(c)))), 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(B4.up(c))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(B4.up(c)), []))), R.len(R.all_bytes(B4.up(c)))), (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))), res, Equal.cong(List<&1, List<&2, U32>>, Array<U32> & U32, l => (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(l)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(l), []))), R.len(R.all_bytes(l))), B4.up(c), bs, ec)))

# PROOF.bend's LG for the decode: the per-batch list from bln3's BLc
def TGZ.D(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {B4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))) : Array<U32> & U32}:
  match r:
    case (+c, +ec):
      GZIP.a.c(level, crc, bs, c, ec, ok, big, Bl3.BLc(level, c, B6.OKc(bs, c, ec, ok), B6.BIGc(bs, c, ec, big)))

# Exported: tar's -z stream decoded as run_extract decodes it. For any
# level, crc and batches bs (batches_ok, at most 2^30 bytes in all), the
# gzip stream z = gz_stream(level, crc, bs, len(all_bytes(bs))) packed at
# depth_for(n / 4 + 4) (n = Tar.llen(z, 0)) decodes to all_bytes(bs) packed
# at the decoder's depth depth_for(len / 4 + 3), and its length
def GZD(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0) >> 2n) + 4 : U32)), Lk.rev_onto(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), []))), Tar.llen(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs))), 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((R.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), R.len(R.all_bytes(bs))) : Array<U32> & U32}:
  TGZ.D(level, crc, bs, B4.DUP(bs), ok, big)
