# The gzip law, part 3 (PROOF-PLAN.md, "Gzip law"): gunzip of tar's -z
# stream (gz_stream: the header Sink, the batches' Sinks, the trailer
# Sink) gives the batches' bytes. The batches' bytes split off the
# header's and trailer's (SPR, stl1's PA/PCS), these read back as their
# bytes (gzh), and gzc's GZC finishes at Ki = Ko = 29 with stl3's FIN for
# the +38. The rest follows stl4's STREAM: GZK (STR3), GZ2 (STR2), GZU
# (STRU), GZCC (STRC), GZIP (STREAM), and GZIP.t (stl6's STREAM.t).
import Base
import ../../deflate/proof/spec.bend as Sp
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/enloop.bend as El
import ../../deflate/proof/top0.bend as T0
import ../../deflate/proof/entile4.bend as E4
import ./gzf.bend as Gc
import ../../deflate/proof/bhist.bend as Bh
import ../../deflate/proof/stl1.bend as F
import ../../deflate/proof/stl2.bend as B2
import ../../deflate/proof/stl3.bend as B3
import ../../deflate/proof/stl4.bend as B4
import ../../deflate/proof/stl6.bend as B6
import ./gzh.bend as Gh
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR
import ../../deflate/deflate.bend as D
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# The batches' Sinks before rest
# ------------------------------

def SP1r(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, -rest: List<&1, Words.Sink>) -> {R.stream_parts(level, Con{b, []}, H, rest) == D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), rest) : List<&1, Words.Sink>}:
  {==}

def SP2r(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>, -rest: List<&1, Words.Sink>) -> {R.stream_parts(level, Con{b, Con{c, u}}, H, rest) == D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest)) : List<&1, Words.Sink>}:
  {==}

def SPR1(+level: U32, +b: List<&2, U32>, +H: List<&2, U32>, -rest: List<&1, Words.Sink>, -acc: List<&2, U32>) -> {Lk.catb(R.stream_parts(level, Con{b, []}, H, rest), acc) == Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, []}, H, []), []), Lk.catb(rest, acc)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Con{b, []}, H, rest), acc), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), rest), acc), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, []}, H, []), []), Lk.catb(rest, acc)),
    Equal.cong(List<&1, Words.Sink>, List<&2, U32>, l => Lk.catb(l, acc), R.stream_parts(level, Con{b, []}, H, rest), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), rest), SP1r(level, b, H, rest)),
    Equal.trans(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), rest), acc), F.PC(R.batch_parts(level, R.carry(H), b, True{}), Lk.catb(rest, acc)), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, []}, H, []), []), Lk.catb(rest, acc)),
      F.PA(R.batch_parts(level, R.carry(H), b, True{}), rest, acc),
      Equal.trans(List<&2, U32>, F.PC(R.batch_parts(level, R.carry(H), b, True{}), Lk.catb(rest, acc)), Lk.lapp(F.PC(R.batch_parts(level, R.carry(H), b, True{}), []), Lk.catb(rest, acc)), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, []}, H, []), []), Lk.catb(rest, acc)),
        F.PCS(R.batch_parts(level, R.carry(H), b, True{}), [], Lk.catb(rest, acc)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, Lk.catb(rest, acc)), F.PC(R.batch_parts(level, R.carry(H), b, True{}), []), Lk.catb(R.stream_parts(level, Con{b, []}, H, []), []),
          Equal.trans(List<&2, U32>, F.PC(R.batch_parts(level, R.carry(H), b, True{}), []), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), []), Lk.catb(R.stream_parts(level, Con{b, []}, H, []), []),
            Equal.sym(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), []), F.PC(R.batch_parts(level, R.carry(H), b, True{}), []), F.PA(R.batch_parts(level, R.carry(H), b, True{}), [], [])),
            Equal.cong(List<&1, Words.Sink>, List<&2, U32>, l => Lk.catb(l, []), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), R.stream_parts(level, Con{b, []}, H, []), Equal.sym(List<&1, Words.Sink>, R.stream_parts(level, Con{b, []}, H, []), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), SP1r(level, b, H, []))))))))

def SPR2(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +H: List<&2, U32>, -rest: List<&1, Words.Sink>, -acc: List<&2, U32>,
    ih: {Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest), acc) == Lk.lapp(Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), Lk.catb(rest, acc)) : List<&2, U32>}) -> {Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, rest), acc) == Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.catb(rest, acc)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, rest), acc), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest)), acc), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.catb(rest, acc)),
    Equal.cong(List<&1, Words.Sink>, List<&2, U32>, l => Lk.catb(l, acc), R.stream_parts(level, Con{b, Con{c, u}}, H, rest), D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest)), SP2r(level, b, c, u, H, rest)),
    Equal.trans(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest)), acc), F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest), acc)), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.catb(rest, acc)),
      F.PA(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest), acc),
      Equal.trans(List<&2, U32>, F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest), acc)), F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.lapp(Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), Lk.catb(rest, acc))), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.catb(rest, acc)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => F.PC(R.batch_parts(level, R.carry(H), b, False{}), l), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), rest), acc), Lk.lapp(Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), Lk.catb(rest, acc)), ih),
        Equal.trans(List<&2, U32>, F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.lapp(Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), Lk.catb(rest, acc))), Lk.lapp(F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])), Lk.catb(rest, acc)), Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []), Lk.catb(rest, acc)),
          F.PCS(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), []), Lk.catb(rest, acc)),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, Lk.catb(rest, acc)), F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])), Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []),
            Equal.trans(List<&2, U32>, F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), []), Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, H, []), []),
              Equal.sym(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), []), F.PC(R.batch_parts(level, R.carry(H), b, False{}), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])), F.PA(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), []), [])),
              Equal.cong(List<&1, Words.Sink>, List<&2, U32>, l => Lk.catb(l, []), D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), R.stream_parts(level, Con{b, Con{c, u}}, H, []), Equal.sym(List<&1, Words.Sink>, R.stream_parts(level, Con{b, Con{c, u}}, H, []), D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), R.stream_parts(level, Con{c, u}, R.push_bytes(b, H), [])), SP2r(level, b, c, u, H, [])))))))))

# Exported: the batches' Sinks in front of rest: their bytes, then rest's
def SPR(t: List<&1, List<&2, U32>>, +b: List<&2, U32>, +level: U32, +H: List<&2, U32>, -rest: List<&1, Words.Sink>, -acc: List<&2, U32>) -> {Lk.catb(R.stream_parts(level, Con{b, t}, H, rest), acc) == Lk.lapp(Lk.catb(R.stream_parts(level, Con{b, t}, H, []), []), Lk.catb(rest, acc)) : List<&2, U32>}:
  match t:
    case Nil{}:
      SPR1(level, b, H, rest, acc)
    case Con{+c, u}:
      SPR2(level, b, c, u, H, rest, acc, SPR(u, c, level, R.push_bytes(b, H), rest, acc))

# gz_stream as its Sinks
def GZE(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32) -> {GR.gz_stream(level, crc, bs, n) == BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, bs, [], [Gz.trailer(Words.sink_new(), crc, n)])}) : List<&2, U32>}:
  {==}

# Exported (core): gunzip of the header Sink HD, the batches' Sinks and the
# trailer Sink TR, for a Data copy of the batches, given STR3's facts and
# the header's and trailer's bytes
def GZK(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, HD: Words.Sink, TR: Words.Sink, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == BL.len(R.all_bytes(Lk.up(Con{b, t}))) : U32},
    +eH: {BL.sink_onto(HD, []) == [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] : List<&2, U32>}, +eTR: {BL.sink_onto(TR, []) == [t0, t1, t2, t3, s0, s1, s2, s3] : List<&2, U32>},
    +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {BL.large(R.all_bytes(Lk.up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +Z: List<&2, U32>, +T: List<&2, U32>, +M: Nat,
    +eZ: {Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], []), []) == Z : List<&2, U32>}, +eT: {R.all_bytes(Lk.up(Con{b, t})) == T : List<&2, U32>}, +eM: {F.MB(Lk.up(Con{b, t}), Cb) == M : Nat},
    +eb: {Sp.bbits(Z) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hs: {St.sem(fs, []) == St.onto(BL.bytes(T), []) : List<&2, U32>}, +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M) == True{} : Bool},
    +N: Nat, +J: Nat, +eN: {Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))) == N : Nat}, +eM2: {F.MB(Lk.up(Con{b, t}), Cb) == Nat.add(B2.tri(N), B2.CB(J, Cb)) : Nat}, +hJ: {Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)) == True{} : Bool})
    -> {GR.gunzip(BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])})) == BL.bytes(R.all_bytes(Lk.up(Con{b, t}))) : List<&2, U32>}:
  +hT0 = Lk.large.bd(d, hd1, hq, hd2, R.all_bytes(Lk.up(Con{b, t})), big)
  +hN = Equal.trans(Bool, Nat.is_lt(N, 1n+Arr.AR.P2(1n+d)), Nat.is_lt(Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), 1n+Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Arr.AR.P2(1n+d)), N, Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), Equal.sym(Nat, Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), N, eN)), hT0)
  +eNT = Equal.trans(Nat, Pk.lenn(T), Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), N, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T, R.all_bytes(Lk.up(Con{b, t})), Equal.sym(List<&2, U32>, R.all_bytes(Lk.up(Con{b, t})), T, eT)), eN)
  +eMM = Equal.trans(Nat, M, F.MB(Lk.up(Con{b, t}), Cb), Nat.add(B2.tri(N), B2.CB(J, Cb)), Equal.sym(Nat, F.MB(Lk.up(Con{b, t}), Cb), M, eM), eM2)
  +hS = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+Nat.add(B2.tri(N), B2.CB(J, Cb))), Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+k), Nat.add(B2.tri(N), B2.CB(J, Cb)), M, Equal.sym(Nat, M, Nat.add(B2.tri(N), B2.CB(J, Cb)), eMM)), hl)
  +hJ0 = Equal.trans(Bool, Nat.is_lt(J, 1n+1n+Arr.AR.P2(e)), Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+1n+Arr.AR.P2(e)), J, Nat.add(J, 0n), Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J))), hJ)
  +f = B3.FIN(Pk.lenn(Z), N, J, Cb, Arr.AR.P2(e), Arr.AR.P2(d), hS, hN, hJ0, hC)
  +hw2 = E4.Z1(fs, Q, eQ, hw)
  +eS = Equal.trans(Nat, Pk.lenn(St.sem(fs, [])), Pk.lenn(St.onto(BL.bytes(T), [])), N, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(fs, []), St.onto(BL.bytes(T), []), hs),
    Equal.trans(Nat, Pk.lenn(St.onto(BL.bytes(T), [])), Nat.add(St.lenb(BL.bytes(T)), 0n), N, Ta.onto.len(BL.bytes(T), []),
      Equal.trans(Nat, Nat.add(St.lenb(BL.bytes(T)), 0n), St.lenb(BL.bytes(T)), N, Arr.C4.Nat.add_zero(St.lenb(BL.bytes(T))),
        Equal.trans(Nat, St.lenb(BL.bytes(T)), Pk.lenn(BL.bytes(T)), N, Ta.lenb.lenn(BL.bytes(T)),
          Equal.trans(Nat, Pk.lenn(BL.bytes(T)), Pk.lenn(T), N, T0.bytes.len(T), eNT)))))
  +hM = Lk.M1024(d, N, hN, h1023)
  +hNN = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 1024n), 1n+Lk.Bd(d)), Pk.lenn(St.sem(fs, [])), N, eS), hM)
  +hBT = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(T), 20n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 20n), 1n+Lk.Bd(d)), Pk.lenn(T), N, eNT), Nt.WKN(N, 20n, 1024n, Lk.Bd(d), {==}, hM))
  +hn = Equal.trans(Nat, U32.to_nat(BL.len(T)), Pk.lenn(Lk.rev_onto(T, [])), Pk.lenn(St.sem(fs, [])), Lk.len.v(T, d, hd2, hBT),
    Equal.trans(Nat, Pk.lenn(Lk.rev_onto(T, [])), Pk.lenn(T), Pk.lenn(St.sem(fs, [])), Lk.ro.len0(T), Equal.trans(Nat, Pk.lenn(T), N, Pk.lenn(St.sem(fs, [])), eNT, Equal.sym(Nat, Pk.lenn(St.sem(fs, [])), N, eS))))
  +hnU = Equal.trans(Nat, U32.to_nat(BL.len(R.all_bytes(Lk.up(Con{b, t})))), U32.to_nat(BL.len(T)), Pk.lenn(St.sem(fs, [])), Equal.cong(List<&2, U32>, Nat, l => U32.to_nat(BL.len(l)), R.all_bytes(Lk.up(Con{b, t})), T, eT), hn)
  +g = Gc.GZC(Z, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hF, t0, t1, t2, t3, s0, s1, s2, s3, BL.len(R.all_bytes(Lk.up(Con{b, t}))), hI, fs, Pd, eb, hne, hw2, d, hd2, f, hnU, d, hd2, hNN)
  +r1 = Equal.trans(List<&2, U32>, Lk.RM(St.sem(fs, []), []), Lk.RM(St.onto(BL.bytes(T), []), []), BL.bytes(T), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), St.sem(fs, []), St.onto(BL.bytes(T), []), hs), T0.rm.bytes(T))
  +eC = Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], [TR]), []), Lk.lapp(Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], []), []), Lk.catb([TR], [])), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]),
    SPR(Lk.up(t), b, level, [], [TR], []),
    Equal.trans(List<&2, U32>, Lk.lapp(Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], []), []), Lk.catb([TR], [])), Lk.lapp(Z, Lk.catb([TR], [])), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, Lk.catb([TR], [])), Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], []), []), Z, eZ),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(Z, l), Lk.catb([TR], []), [t0, t1, t2, t3, s0, s1, s2, s3], eTR)))
  +eCB = Equal.trans(List<&2, U32>, R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Lk.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Lk.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
    Bh.cat.app([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], l), R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3]), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]), Bh.cat.app(Z, [t0, t1, t2, t3, s0, s1, s2, s3])))
  +eG = Equal.trans(List<&2, U32>, BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])}), BL.sinks_onto(Con{HD, []}, Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], [TR]), [])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
    Lk.SO(R.stream_parts(level, Lk.up(Con{b, t}), [], [TR]), Con{HD, []}, []),
    Equal.trans(List<&2, U32>, BL.sink_onto(HD, Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], [TR]), [])), BL.sink_onto(HD, Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.sink_onto(HD, l), Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], [TR]), []), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]), eC),
      Equal.trans(List<&2, U32>, BL.sink_onto(HD, Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Lk.lapp(BL.sink_onto(HD, []), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
        F.so.split3(HD, [], Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
        Equal.trans(List<&2, U32>, Lk.lapp(BL.sink_onto(HD, []), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Lk.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), BL.sink_onto(HD, []), [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], eH),
          Equal.sym(List<&2, U32>, R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), Lk.lapp([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), eCB)))))
  Equal.trans(List<&2, U32>, GR.gunzip(BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])})), GR.gunzip(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3]))), BL.bytes(R.all_bytes(Lk.up(Con{b, t}))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => GR.gunzip(l), BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])}), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), eG),
    Equal.trans(List<&2, U32>, GR.gunzip(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3]))), Lk.RM(St.sem(fs, []), []), BL.bytes(R.all_bytes(Lk.up(Con{b, t}))), g,
      Equal.trans(List<&2, U32>, Lk.RM(St.sem(fs, []), []), BL.bytes(T), BL.bytes(R.all_bytes(Lk.up(Con{b, t}))), r1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.bytes(l), T, R.all_bytes(Lk.up(Con{b, t})), Equal.sym(List<&2, U32>, R.all_bytes(Lk.up(Con{b, t})), T, eT)))))

def GZ2(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, +crc: U32, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {BL.large(R.all_bytes(Lk.up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    sf: F.SF(level, Lk.up(Con{b, t}), [], Q, Cb), cn: B2.CNO(Lk.up(Con{b, t}), 0n, e, Cb)) -> {GR.gunzip(GR.gz_stream(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t}))))) == BL.bytes(R.all_bytes(Lk.up(Con{b, t}))) : List<&2, U32>}:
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
                                                case (+hne, sfp):
                                                  match sfp:
                                                    case (+hl, +hpl):
                                                        match cn:
                                                          case (+N, cn0):
                                                            match cn0:
                                                              case (+J, cn1):
                                                                match cn1:
                                                                  case (+eN, cn2):
                                                                    match cn2:
                                                                      case (+eM2, +hJ):
                                                                          Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t}))))), GR.gunzip(BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, Lk.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, BL.len(R.all_bytes(Lk.up(Con{b, t}))))])})), BL.bytes(R.all_bytes(Lk.up(Con{b, t}))),
                                                                            Equal.cong(List<&2, U32>, List<&2, U32>, l => GR.gunzip(l), GR.gz_stream(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t})))), BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, Lk.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, BL.len(R.all_bytes(Lk.up(Con{b, t}))))])}), GZE(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t}))))),
                                                                            GZK(level, b, t, Gz.header(Words.sink_new(), level), Gz.trailer(Words.sink_new(), crc, BL.len(R.all_bytes(Lk.up(Con{b, t})))), U32.and(31, 255), U32.and(139, 255), U32.and(8, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 255), U32.and(3, 255), {==}, U32.and(U32.and(crc, 255), 255), U32.and(U32.and(U32.shrn(crc, 8n), 255), 255), U32.and(U32.and(U32.shrn(crc, 16n), 255), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(U32.and(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 255), 255), U32.and(U32.and(U32.shrn(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 8n), 255), 255), U32.and(U32.and(U32.shrn(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 16n), 255), 255), U32.and(U32.shrn(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 24n), 255), Gh.HI(BL.len(R.all_bytes(Lk.up(Con{b, t})))), Gh.HDRB(level), Gh.TRLB(crc, BL.len(R.all_bytes(Lk.up(Con{b, t})))), Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, fs, Pd, Z, T, M, eZ, eT, eM, eb, hs, hw, hne, hl, N, J, eN, eM2, hJ))

def GZU(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(Lk.up(c)) == True{} : Bool}, +big: {BL.large(R.all_bytes(Lk.up(c))) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, Lk.up(c), [], Q, Cb)) -> {GR.gunzip(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))) == BL.bytes(R.all_bytes(Lk.up(c))) : List<&2, U32>}:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft({GR.gunzip(GR.gz_stream(level, crc, Lk.up([]), BL.len(R.all_bytes(Lk.up([]))))) == BL.bytes(R.all_bytes(Lk.up([]))) : List<&2, U32>}, ok)
    case Con{+b, +t}:
      GZ2(level, b, t, crc, Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, F.SFOLD(Lk.up(t), b, level, [], Q, Cb, bl), B2.CNT(Lk.up(Con{b, t}), 0, 0n, e, he, he2, hqe, Cb, {==}, {==}, ok))

def GZCC(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, bs, [], Q, Cb)) -> {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, R.batches_ok(Lk.up(c)), R.batches_ok(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.batches_ok(l), Lk.up(c), bs, ec), ok)
      +big2 = Equal.trans(Bool, BL.large(R.all_bytes(Lk.up(c))), BL.large(R.all_bytes(bs)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => BL.large(R.all_bytes(l)), Lk.up(c), bs, ec), big)
      +res = GZU(level, crc, c, ok2, big2, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, B4.CAST(level, bs, c, Q, Cb, ec, bl))
      Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), GR.gunzip(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), BL.bytes(R.all_bytes(bs)),
        Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => GR.gunzip(GR.gz_stream(level, crc, l, BL.len(R.all_bytes(l)))), bs, Lk.up(c), Equal.sym(List<&1, List<&2, U32>>, Lk.up(c), bs, ec)),
        Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), BL.bytes(R.all_bytes(Lk.up(c))), BL.bytes(R.all_bytes(bs)), res, Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => BL.bytes(R.all_bytes(l)), Lk.up(c), bs, ec)))


# Exported: the gzip law given the per-batch list and the exponents' closed facts
def GZIP(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, bs, [], Q, Cb)) -> {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  GZCC(level, crc, bs, Lk.DUP(bs), ok, big, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, bl)

# Exported: LAWS.bend's gzip law given the per-batch list (stl1's BL at
# Q = 2^15, Cb = Bd(13)), as stl6's STREAM.t
def GZIP.t(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, bl: F.BL(level, bs, [], Sp.p2(15n), Lk.Bd(13n))) -> {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  GZIP(level, crc, bs, ok, big, Sp.p2(15n), {==}, Lk.Bd(13n), 29n, {==}, {==}, {==}, 13n, {==}, {==}, {==}, B6.HC(13n, 29n, 10n, {==}, {==}), Nt.H1023(13n, 29n, 10n, {==}, {==}), bl)

# For the final assembly (PROOF.bend's Laws.gzip), as stl6's STREAM.c: the
# law for bs from the per-batch list of a Data copy c
def GZIP.c(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {Lk.up(c) == bs : List<&1, List<&2, U32>>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, bl: F.BL(level, Lk.up(c), [], Sp.p2(15n), Lk.Bd(13n))) -> {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  +res = GZIP.t(level, crc, Lk.up(c), B6.OKc(bs, c, ec, ok), B6.BIGc(bs, c, ec, big), bl)
  Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), GR.gunzip(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), BL.bytes(R.all_bytes(bs)),
    Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => GR.gunzip(GR.gz_stream(level, crc, l, BL.len(R.all_bytes(l)))), bs, Lk.up(c), Equal.sym(List<&1, List<&2, U32>>, Lk.up(c), bs, ec)),
    Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), BL.bytes(R.all_bytes(Lk.up(c))), BL.bytes(R.all_bytes(bs)), res, Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => BL.bytes(R.all_bytes(l)), Lk.up(c), bs, ec)))
