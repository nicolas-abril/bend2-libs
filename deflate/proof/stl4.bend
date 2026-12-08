# The stream law, part 4 (PROOF-PLAN.md, "Top laws 2"): the law for a Data
# copy c of the batch list (STRU: stl1's SFOLD, stl2's CNT and large.bd,
# stl3's FIN, then dsi's IST), and moved to the batch list itself (STREAM;
# a List<&1, ..> is not Data, so it is copied once, by DUP).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./topa.bend as Ta
import ./decoder.bend as Dc
import ./concat.bend as Cn
import ./enloop.bend as El
import ./top0.bend as T0
import ./entile4.bend as E4
import ./dsi.bend as Dsi
import ./stl1.bend as F
import ./stl2.bend as B2
import ./stl3.bend as B3
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def up(c: List<&2, List<&2, U32>>) -> List<&1, List<&2, U32>>:
  match c:
    case Nil{}:
      []
    case Con{x, r}:
      Con{x, up(r)}

def DC(+b: List<&2, U32>, -t: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == t : List<&1, List<&2, U32>>}>) -> Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == Con{b, t} : List<&1, List<&2, U32>>}>:
  match r:
    case (+c, +e):
      (Con{b, c}, Equal.cong(List<&1, List<&2, U32>>, List<&1, List<&2, U32>>, l => Con{b, l}, up(c), t, e))

# a Data copy of the batch list
def DUP(bs: List<&1, List<&2, U32>>) -> Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == bs : List<&1, List<&2, U32>>}>:
  match bs:
    case Nil{}:
      ([], {==})
    case Con{+b, t}:
      DC(b, t, DUP(t))

def STR3(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {BL.large(R.all_bytes(up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +Z: List<&2, U32>, +T: List<&2, U32>, +M: Nat,
    +eZ: {Cn.catb(R.stream_parts(level, up(Con{b, t}), [], []), []) == Z : List<&2, U32>}, +eT: {R.all_bytes(up(Con{b, t})) == T : List<&2, U32>}, +eM: {F.MB(up(Con{b, t}), Cb) == M : Nat},
    +eb: {Sp.bbits(Z) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hs: {St.sem(fs, []) == St.onto(BL.bytes(T), []) : List<&2, U32>}, +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M) == True{} : Bool},
    +N: Nat, +J: Nat, +eN: {Pk.lenn(R.all_bytes(up(Con{b, t}))) == N : Nat}, +eM2: {F.MB(up(Con{b, t}), Cb) == Nat.add(B2.tri(N), B2.CB(J, Cb)) : Nat}, +hJ: {Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)) == True{} : Bool})
    -> {R.inflate_stream(R.stream_bytes(level, up(Con{b, t})), BL.len(R.all_bytes(up(Con{b, t})))) == BL.bytes(R.all_bytes(up(Con{b, t}))) : List<&2, U32>}:
  +hT0 = Lk.large.bd(d, hd1, hq, hd2, R.all_bytes(up(Con{b, t})), big)
  +hN = Equal.trans(Bool, Nat.is_lt(N, 1n+Arr.AR.P2(1n+d)), Nat.is_lt(Pk.lenn(R.all_bytes(up(Con{b, t}))), 1n+Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Arr.AR.P2(1n+d)), N, Pk.lenn(R.all_bytes(up(Con{b, t}))), Equal.sym(Nat, Pk.lenn(R.all_bytes(up(Con{b, t}))), N, eN)), hT0)
  +eNT = Equal.trans(Nat, Pk.lenn(T), Pk.lenn(R.all_bytes(up(Con{b, t}))), N, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T, R.all_bytes(up(Con{b, t})), Equal.sym(List<&2, U32>, R.all_bytes(up(Con{b, t})), T, eT)), eN)
  +eMM = Equal.trans(Nat, M, F.MB(up(Con{b, t}), Cb), Nat.add(B2.tri(N), B2.CB(J, Cb)), Equal.sym(Nat, F.MB(up(Con{b, t}), Cb), M, eM), eM2)
  +hS = Equal.trans(Bool, Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+Nat.add(B2.tri(N), B2.CB(J, Cb))), Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+M), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.double(Pk.lenn(Z)), 1n+k), Nat.add(B2.tri(N), B2.CB(J, Cb)), M, Equal.sym(Nat, M, Nat.add(B2.tri(N), B2.CB(J, Cb)), eMM)), hl)
  +hJ0 = Equal.trans(Bool, Nat.is_lt(J, 1n+1n+Arr.AR.P2(e)), Nat.is_lt(Nat.add(J, 0n), 1n+1n+Arr.AR.P2(e)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+1n+Arr.AR.P2(e)), J, Nat.add(J, 0n), Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J))), hJ)
  +f = B3.FIN(Pk.lenn(Z), N, J, Cb, Arr.AR.P2(e), Arr.AR.P2(d), hS, hN, hJ0, hC)
  +hB = Nt.WKN(Pk.lenn(Z), 20n, 38n, Lk.Bd(d), {==}, f)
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
  +ist = Dsi.IST(Z, fs, Pd, eb, hne, hw2, d, hd2, hB, BL.len(T), hn, d, hd2, hNN)
  +r1 = Equal.trans(List<&2, U32>, R.inflate_stream(Z, BL.len(T)), Lk.RM(St.sem(fs, []), []), BL.bytes(T), ist,
    Equal.trans(List<&2, U32>, Lk.RM(St.sem(fs, []), []), Lk.RM(St.onto(BL.bytes(T), []), []), BL.bytes(T), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), St.sem(fs, []), St.onto(BL.bytes(T), []), hs), T0.rm.bytes(T)))
  +ez = Equal.trans(List<&2, U32>, R.stream_bytes(level, up(Con{b, t})), Cn.catb(R.stream_parts(level, up(Con{b, t}), [], []), []), Z, Cn.sb.cat(R.stream_parts(level, up(Con{b, t}), [], [])), eZ)
  Equal.trans(List<&2, U32>, R.inflate_stream(R.stream_bytes(level, up(Con{b, t})), BL.len(R.all_bytes(up(Con{b, t})))), R.inflate_stream(Z, BL.len(T)), BL.bytes(R.all_bytes(up(Con{b, t}))),
    Equal.trans(List<&2, U32>, R.inflate_stream(R.stream_bytes(level, up(Con{b, t})), BL.len(R.all_bytes(up(Con{b, t})))), R.inflate_stream(Z, BL.len(R.all_bytes(up(Con{b, t})))), R.inflate_stream(Z, BL.len(T)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => R.inflate_stream(l, BL.len(R.all_bytes(up(Con{b, t})))), R.stream_bytes(level, up(Con{b, t})), Z, ez),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => R.inflate_stream(Z, BL.len(l)), R.all_bytes(up(Con{b, t})), T, eT)),
    Equal.trans(List<&2, U32>, R.inflate_stream(Z, BL.len(T)), BL.bytes(T), BL.bytes(R.all_bytes(up(Con{b, t}))), r1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.bytes(l), T, R.all_bytes(up(Con{b, t})), Equal.sym(List<&2, U32>, R.all_bytes(up(Con{b, t})), T, eT))))

def STR2(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat,
    +big: {BL.large(R.all_bytes(up(Con{b, t}))) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    sf: F.SF(level, up(Con{b, t}), [], Q, Cb), cn: B2.CNO(up(Con{b, t}), 0n, e, Cb)) -> {R.inflate_stream(R.stream_bytes(level, up(Con{b, t})), BL.len(R.all_bytes(up(Con{b, t})))) == BL.bytes(R.all_bytes(up(Con{b, t}))) : List<&2, U32>}:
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
                                                                      STR3(level, b, t, Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, fs, Pd, Z, T, M, eZ, eT, eM, eb, hs, hw, hne, hl, N, J, eN, eM2, hJ)

# the law on a Data copy c
def STRU(+level: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(up(c)) == True{} : Bool}, +big: {BL.large(R.all_bytes(up(c))) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, up(c), [], Q, Cb)) -> {R.inflate_stream(R.stream_bytes(level, up(c)), BL.len(R.all_bytes(up(c)))) == BL.bytes(R.all_bytes(up(c))) : List<&2, U32>}:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft({R.inflate_stream(R.stream_bytes(level, up([])), BL.len(R.all_bytes(up([])))) == BL.bytes(R.all_bytes(up([]))) : List<&2, U32>}, ok)
    case Con{+b, +t}:
      STR2(level, b, t, Q, eQ, Cb, d, hd1, hq, hd2, e, big, hC, h1023, F.SFOLD(up(t), b, level, [], Q, Cb, bl), B2.CNT(up(Con{b, t}), 0, 0n, e, he, he2, hqe, Cb, {==}, {==}, ok))

# the per-batch list over bs as one over up(c)
def CAST(+level: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +Q: Nat, +Cb: Nat, +e: {up(c) == bs : List<&1, List<&2, U32>>}, bl: F.BL(level, bs, [], Q, Cb)) -> F.BL(level, up(c), [], Q, Cb):
  %Equal.sym(List<&1, List<&2, U32>>, up(c), bs, e) : F.BL(level, _, [], Q, Cb)
  bl

def STRC(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, bs, [], Q, Cb)) -> {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, R.batches_ok(up(c)), R.batches_ok(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.batches_ok(l), up(c), bs, ec), ok)
      +big2 = Equal.trans(Bool, BL.large(R.all_bytes(up(c))), BL.large(R.all_bytes(bs)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => BL.large(R.all_bytes(l)), up(c), bs, ec), big)
      +res = STRU(level, c, ok2, big2, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, CAST(level, bs, c, Q, Cb, ec, bl))
      Equal.trans(List<&2, U32>, R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))), R.inflate_stream(R.stream_bytes(level, up(c)), BL.len(R.all_bytes(up(c)))), BL.bytes(R.all_bytes(bs)),
        Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => R.inflate_stream(R.stream_bytes(level, l), BL.len(R.all_bytes(l))), bs, up(c), Equal.sym(List<&1, List<&2, U32>>, up(c), bs, ec)),
        Equal.trans(List<&2, U32>, R.inflate_stream(R.stream_bytes(level, up(c)), BL.len(R.all_bytes(up(c)))), BL.bytes(R.all_bytes(up(c))), BL.bytes(R.all_bytes(bs)), res, Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => BL.bytes(R.all_bytes(l)), up(c), bs, ec)))

# Exported: LAWS.bend's stream, given the per-batch list (stl1's BL) and
# the exponents (d = 29: 2^30 bytes; e = 13: 2^13 + 1 batches) with their
# two closed facts hC and h1023
def STREAM(+level: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat,
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +he2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hqe: {BL.pow2(13n) == BL.pow2(e) : U32},
    +hC: {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Cb), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool},
    bl: F.BL(level, bs, [], Q, Cb)) -> {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  STRC(level, bs, DUP(bs), ok, big, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, bl)
