# The model against SPEC.bend, law conforms_stream (PROOF-PLAN.md, "SPEC.bend
# and the model"): tar -z's batched stream is a stream SPEC.bend accepts.
# stl1's SFOLD joins the batches' streams (each over the bytes before it,
# its dictionary) into one model stream fs over the empty history, then a
# pad Pd under a byte (the last batch's); cr7's infl reads it as an
# Inflate. The bytes are bytes: every one is read back from a Sink.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./decoder.bend as Dc
import ./entile.bend as Et
import ./entile4.bend as E4
import ./enloop.bend as El
import ./stl1.bend as F
import ./cr7.bend as R7
import ./cr8.bend as R8
import ../roundtrip.bend as R
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# the stream's bytes are bytes
def isb.st(+level: U32, +c: List<&2, List<&2, U32>>) -> {Sp.is_bytes(R.stream_bytes(level, Lk.up(c))) == True{} : Bool}:
  R8.isb.sos(List.reverse(&1, Words.Sink, R.stream_parts(level, Lk.up(c), [], [])), [], {==})

# the stream's bytes are the folded Z
def CS.ez(+level: U32, +c: List<&2, List<&2, U32>>, +Z: List<&2, U32>, +eZ: {Lk.catb(R.stream_parts(level, Lk.up(c), [], []), []) == Z : List<&2, U32>}) -> {R.stream_bytes(level, Lk.up(c)) == Z : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.stream_bytes(level, Lk.up(c)), Lk.catb(R.stream_parts(level, Lk.up(c), [], []), []), Z, Lk.sb.cat(R.stream_parts(level, Lk.up(c), [], [])), eZ)

def CS.hz(+level: U32, +c: List<&2, List<&2, U32>>, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +Z: List<&2, U32>, +eZ: {Lk.catb(R.stream_parts(level, Lk.up(c), [], []), []) == Z : List<&2, U32>}, +eb: {S.bbits(Z) == S.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}) -> {S.bbits(R.stream_bytes(level, Lk.up(c))) == S.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bbits(R.stream_bytes(level, Lk.up(c))), S.bbits(Z), S.app(St.enc(fs, 0n), Pd), Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), R.stream_bytes(level, Lk.up(c)), Z, CS.ez(level, c, Z, eZ)), eb)

def CS.hs(+c: List<&2, List<&2, U32>>, +fs: List<&2, St.Fb>, +T: List<&2, U32>, +eT: {R.all_bytes(Lk.up(c)) == T : List<&2, U32>}, +hs: {St.sem(fs, []) == St.onto(BL.bytes(T), []) : List<&2, U32>}) -> {St.sem(fs, []) == St.onto(BL.bytes(R.all_bytes(Lk.up(c))), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.sem(fs, []), St.onto(BL.bytes(T), []), St.onto(BL.bytes(R.all_bytes(Lk.up(c))), []), hs,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(BL.bytes(l), []), T, R.all_bytes(Lk.up(c)), Equal.sym(List<&2, U32>, R.all_bytes(Lk.up(c)), T, eT)))

def CS.pl(+Pd: List<&2, Bool>, +hp: {Et.pl(True{}, Pd) == True{} : Bool}) -> {Nat.is_lt(S.blen(Pd), 8n) == True{} : Bool}:
  hp

# the folded stream's facts as an Inflate (cr7's infl)
def CS.sf(+level: U32, +c: List<&2, List<&2, U32>>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat},
    +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +Z: List<&2, U32>, +T: List<&2, U32>,
    +eZ: {Lk.catb(R.stream_parts(level, Lk.up(c), [], []), []) == Z : List<&2, U32>}, +eT: {R.all_bytes(Lk.up(c)) == T : List<&2, U32>},
    +eb: {S.bbits(Z) == S.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hs: {St.sem(fs, []) == St.onto(BL.bytes(T), []) : List<&2, U32>},
    +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hp: {Et.pl(True{}, Pd) == True{} : Bool})
    -> Sp.Inflate<R.stream_bytes(level, Lk.up(c)), BL.bytes(R.all_bytes(Lk.up(c))), []>:
  R7.infl(R.stream_bytes(level, Lk.up(c)), fs, Pd, BL.bytes(R.all_bytes(Lk.up(c))), S.p2(15n), {==}, CS.hz(level, c, fs, Pd, Z, eZ, eb), E4.Z1(fs, Q, eQ, hw), hne, CS.hs(c, fs, T, eT, hs), isb.st(level, c), CS.pl(Pd, hp))

def CS.go(+level: U32, +b: List<&2, U32>, +t: List<&2, List<&2, U32>>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +Cb: Nat, sf: F.SF(level, Lk.up(Con{b, t}), [], Q, Cb)) -> Sp.Inflate<R.stream_bytes(level, Lk.up(Con{b, t})), BL.bytes(R.all_bytes(Lk.up(Con{b, t}))), []>:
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
                                                case (+hne, sf11):
                                                  match sf11:
                                                    case (+hl, +hp):
                                                      CS.sf(level, Con{b, t}, Q, eQ, fs, Pd, Z, T, eZ, eT, eb, hs, hw, hne, hp)

# the law on a Data copy c of the batches (Q = 2^15 as a variable: BL's
# type is compared with p2(15) unexpanded)
def CS.u(+level: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(Lk.up(c)) == True{} : Bool}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +Cb: Nat, bl: F.BL(level, Lk.up(c), [], Q, Cb)) -> Sp.Inflate<R.stream_bytes(level, Lk.up(c)), BL.bytes(R.all_bytes(Lk.up(c))), []>:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft(Sp.Inflate<R.stream_bytes(level, Lk.up([])), BL.bytes(R.all_bytes(Lk.up([]))), []>, ok)
    case Con{+b, +t}:
      CS.go(level, b, t, Q, eQ, Cb, F.SFOLD(Lk.up(t), b, level, [], Q, Cb, bl))

# moved along an equation of batch lists (over variables: a rewrite of the
# goal with up(c) in it would unfold the codec)
def CS.tr(+level: U32, -x: List<&1, List<&2, U32>>, -y: List<&1, List<&2, U32>>, +e: {x == y : List<&1, List<&2, U32>>}, v: Sp.Inflate<R.stream_bytes(level, x), BL.bytes(R.all_bytes(x)), []>) -> Sp.Inflate<R.stream_bytes(level, y), BL.bytes(R.all_bytes(y)), []>:
  %e : Sp.Inflate<R.stream_bytes(level, _), BL.bytes(R.all_bytes(_)), []>
  v

# Exported: the law for bs, given a Data copy c (up(c) == bs) and the
# per-batch list for c (bln3's BLc)
def CS.c(+level: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {Lk.up(c) == bs : List<&1, List<&2, U32>>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +Cb: Nat, bl: F.BL(level, Lk.up(c), [], Q, Cb)) -> Sp.Inflate<R.stream_bytes(level, bs), BL.bytes(R.all_bytes(bs)), []>:
  +ok2 = Equal.trans(Bool, R.batches_ok(Lk.up(c)), R.batches_ok(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.batches_ok(l), Lk.up(c), bs, ec), ok)
  CS.tr(level, Lk.up(c), bs, ec, CS.u(level, c, ok2, Q, eQ, Cb, bl))
