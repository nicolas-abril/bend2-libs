# The gzip stream's length: gzd4's chain (GZK.a, GZ2.a, GZU.a) carried
# over to the input's size: gz_stream and 20 bytes fit in Bd(29) (so
# pack_sized, and any depth with room for it, can pack it). GZL is the
# exported law.
import Base
import ../../deflate/proof/spec.bend as Sp
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/enloop.bend as El
import ../../deflate/proof/gzc.bend as Gc
import ../../deflate/proof/bhist.bend as Bh
import ../../deflate/proof/stl1.bend as F
import ../../deflate/proof/stl2.bend as B2
import ../../deflate/proof/stl3.bend as B3
import ../../deflate/proof/stl6.bend as B6
import ./gzh.bend as Gh
import ./gzl.bend as Gl
import ../../deflate/proof/bln3.bend as Bl3
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def GZK.b(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, HD: Words.Sink, TR: Words.Sink, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +h5: U32, +h6: U32, +h7: U32, +h8: U32, +h9: U32, +hF: {U32.and(h3, 255) == 0 : U32}, +t0: U32, +t1: U32, +t2: U32, +t3: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == BL.len(R.all_bytes(Lk.up(Con{b, t}))) : U32},
    +eH: {BL.sink_onto(HD, []) == [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] : List<&2, U32>}, +eTR: {BL.sink_onto(TR, []) == [t0, t1, t2, t3, s0, s1, s2, s3] : List<&2, U32>},
    +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {BL.large(R.all_bytes(Lk.up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +Z: List<&2, U32>, +T: List<&2, U32>, +M: Nat,
    +eZ: {Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], []), []) == Z : List<&2, U32>}, +eT: {R.all_bytes(Lk.up(Con{b, t})) == T : List<&2, U32>}, +eM: {F.MB(Lk.up(Con{b, t}), Cb) == M : Nat},
    +eb: {Sp.bbits(Z) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hs: {St.sem(fs, []) == St.onto(BL.bytes(T), []) : List<&2, U32>}, +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M) == True{} : Bool},
    +N: Nat, +J: Nat, +eN: {Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))) == N : Nat}, +eM2: {F.MB(Lk.up(Con{b, t}), Cb) == Nat.add(B2.tri(N), B2.CB(J, Cb)) : Nat}, +hJ: {Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Pk.lenn(BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])})), 20n), 1n+Lk.Bd(d)) == True{} : Bool}:
  +hT0 = Lk.large.bd(d, hd1, hq, hd2, R.all_bytes(Lk.up(Con{b, t})), big)
  +hN = Equal.trans(Bool, Nat.is_lt(N, 1n+Arr.AR.P2(1n+d)), Nat.is_lt(Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), 1n+Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Arr.AR.P2(1n+d)), N, Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), Equal.sym(Nat, Pk.lenn(R.all_bytes(Lk.up(Con{b, t}))), N, eN)), hT0)
  +eMM = Equal.trans(Nat, M, F.MB(Lk.up(Con{b, t}), Cb), Nat.add(B2.tri(N), B2.CB(J, Cb)), Equal.sym(Nat, F.MB(Lk.up(Con{b, t}), Cb), M, eM), eM2)
  +hS = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+Nat.add(B2.tri(N), B2.CB(J, Cb))), Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+k), Nat.add(B2.tri(N), B2.CB(J, Cb)), M, Equal.sym(Nat, M, Nat.add(B2.tri(N), B2.CB(J, Cb)), eMM)), hl)
  +hJ0 = Equal.trans(Bool, Nat.is_lt(J, 1n+1n+Arr.AR.P2(e)), Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+1n+Arr.AR.P2(e)), J, Nat.add(J, 0n), Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J))), hJ)
  +f = B3.FIN(Pk.lenn(Z), N, J, Cb, Arr.AR.P2(e), Arr.AR.P2(d), hS, hN, hJ0, hC)
  +eC = Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], [TR]), []), Lk.lapp(Lk.catb(R.stream_parts(level, Lk.up(Con{b, t}), [], []), []), Lk.catb([TR], [])), Lk.lapp(Z, [t0, t1, t2, t3, s0, s1, s2, s3]),
    Gl.SPR(Lk.up(t), b, level, [], [TR], []),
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
  +eL = Equal.trans(Nat, Pk.lenn(BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])})), Pk.lenn(R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3]))), Nat.add(Pk.lenn(Z), 18n), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])}), R.cat_bytes([h0, h1, h2, h3, h4, h5, h6, h7, h8, h9], R.cat_bytes(Z, [t0, t1, t2, t3, s0, s1, s2, s3])), eG), Gc.gz.len(Z, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, t0, t1, t2, t3, s0, s1, s2, s3))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])})), 20n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(Z), 18n), 20n), 1n+Lk.Bd(d)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 20n), 1n+Lk.Bd(d)), Pk.lenn(BL.sinks_bytes(Con{HD, R.stream_parts(level, Lk.up(Con{b, t}), [], [TR])})), Nat.add(Pk.lenn(Z), 18n), eL),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Pk.lenn(Z), 18n), 20n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(Pk.lenn(Z), 38n), 1n+Lk.Bd(d)), True{},
      Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Lk.Bd(d)), Nat.add(Nat.add(Pk.lenn(Z), 18n), 20n), Nat.add(Pk.lenn(Z), 38n), Gc.a20(Pk.lenn(Z))), f))

def GZ2.b(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, +crc: U32, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {BL.large(R.all_bytes(Lk.up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    sf: F.SF(level, Lk.up(Con{b, t}), [], Q, Cb), cn: B2.CNO(Lk.up(Con{b, t}), 0n, e, Cb)) -> {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t}))))), 20n), 1n+Lk.Bd(d)) == True{} : Bool}:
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
                                                                          Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t}))))), 20n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(Pk.lenn(BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, Lk.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, BL.len(R.all_bytes(Lk.up(Con{b, t}))))])})), 20n), 1n+Lk.Bd(d)), True{},
                                                                            Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Nat.add(Pk.lenn(l), 20n), 1n+Lk.Bd(d)), GR.gz_stream(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t})))), BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, Lk.up(Con{b, t}), [], [Gz.trailer(Words.sink_new(), crc, BL.len(R.all_bytes(Lk.up(Con{b, t}))))])}), Gl.GZE(level, crc, Lk.up(Con{b, t}), BL.len(R.all_bytes(Lk.up(Con{b, t}))))),
                                                                            GZK.b(level, b, t, Gz.header(Words.sink_new(), level), Gz.trailer(Words.sink_new(), crc, BL.len(R.all_bytes(Lk.up(Con{b, t})))), U32.and(31, 255), U32.and(139, 255), U32.and(8, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(0, 255), U32.and(Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 255), U32.and(3, 255), {==}, U32.and(U32.and(crc, 255), 255), U32.and(U32.and(U32.shrn(crc, 8n), 255), 255), U32.and(U32.and(U32.shrn(crc, 16n), 255), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(U32.and(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 255), 255), U32.and(U32.and(U32.shrn(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 8n), 255), 255), U32.and(U32.and(U32.shrn(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 16n), 255), 255), U32.and(U32.shrn(BL.len(R.all_bytes(Lk.up(Con{b, t}))), 24n), 255), Gh.HI(BL.len(R.all_bytes(Lk.up(Con{b, t})))), Gh.HDRB(level), Gh.TRLB(crc, BL.len(R.all_bytes(Lk.up(Con{b, t})))), Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, fs, Pd, Z, T, M, eZ, eT, eM, eb, hs, hw, hne, hl, N, J, eN, eM2, hJ))

def GZU.b(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(Lk.up(c)) == True{} : Bool}, +big: {BL.large(R.all_bytes(Lk.up(c))) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, Lk.up(c), [], Q, Cb)) -> {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), 20n), 1n+Lk.Bd(d)) == True{} : Bool}:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, Lk.up([]), BL.len(R.all_bytes(Lk.up([]))))), 20n), 1n+Lk.Bd(d)) == True{} : Bool}, ok)
    case Con{+b, +t}:
      GZ2.b(level, b, t, crc, Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, F.SFOLD(Lk.up(t), b, level, [], Q, Cb, bl), B2.CNT(Lk.up(Con{b, t}), 0, 0n, e, he, he2, hqe, Cb, {==}, {==}, ok))

# Exported: for batches c (batches_ok, at most 2^30 bytes in all), the
# gzip stream gz_stream(level, crc, c, len(all_bytes c)) and 20 bytes fit
# in Bd(29)
def GZL(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(Lk.up(c)) == True{} : Bool}, +big: {BL.large(R.all_bytes(Lk.up(c))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), 20n), 1n+Lk.Bd(29n)) == True{} : Bool}:
  GZU.b(level, crc, c, ok, big, Sp.p2(15n), {==}, Lk.Bd(13n), 29n, {==}, {==}, {==}, 13n, {==}, {==}, {==}, B6.HC(13n, 29n, 10n, {==}, {==}), Nt.H1023(13n, 29n, 10n, {==}, {==}), Bl3.BLc(level, c, ok, big))


# Exported: LAWS.bend's size, for the batches bs through a Data copy
# (stl4's DUP)
def SZ(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), 20n), 1n+Lk.Bd(29n)) == True{} : Bool}:
  match r:
    case (+c, +ec):
      Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), 20n), 1n+Lk.Bd(29n)), Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), 20n), 1n+Lk.Bd(29n)), True{},
        Equal.cong(List<&1, List<&2, U32>>, Bool, l => Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, l, BL.len(R.all_bytes(l)))), 20n), 1n+Lk.Bd(29n)), bs, Lk.up(c), Equal.sym(List<&1, List<&2, U32>>, Lk.up(c), bs, ec)),
        GZL(level, crc, c, B6.OKc(bs, c, ec, ok), B6.BIGc(bs, c, ec, big)))
