# The chain's member step (PAR-PLAN.md 3, C): what reader.bend's mem_new
# makes of a state the decoder stopped in, whatever took it there. Its two
# users are the chain's own segments (chain.bend's seg_mem) and the
# accepted regions (acc_rd). From gsa's AM and gs7's STM, for any left side
# L == mem_new(stopped state), and for stops that are not a full window:
# SMN: the reader's invariant holds again (the trailer next, or the
# member's data with the reader made live by alive), and how it went on:
# the measure fell, the window is full, or the reader is at a boundary at
# or past the stop.
import Base
import ../../gzip-frame/reader.bend as Rr
import ../../gzip-frame/proof/gsm.bend as Gm
import ../../gzip-frame/proof/gsa.bend as Ga
import ../../gzip-frame/proof/gsb.bend as Gb
import ../../gzip-frame/proof/gsd.bend as Gd
import ../../gzip-frame/proof/gsj.bend as Gj
import ../../gzip-frame/proof/gsr.bend as Gr
import ../../gzip-frame/proof/gsx.bend as Gx
import ../../gzip-frame/proof/gsz.bend as Gz
import ../../gzip-frame/proof/gch2.bend as H2
import ../../gzip-frame/proof/gs4.bend as R4
import ../../gzip-frame/proof/gs7.bend as R7
import ../../gzip-frame/proof/gmf.bend as Mf
import ../../crc32/crc32.bend as Crc32
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wdi.bend as Wi
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/lzr.bend as Lz
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./seg.bend as Sg

# mem_new on a stopped state
# --------------------------

# the end or a full window (no short input)
def kok(+k: Ws.Sk, +s: Ws.Sp) -> Bool:
  match k:
    case Ws.KL{}:
      Ws.sdone(s)
    case Ws.KF{}:
      True{}
    case Ws.KI{}:
      False{}

# mem_ph on a stopped state is mres (gsa's PH, without its facts)
def PH(k: Ws.Sk, s2: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os2: List<&2, U32>, +pos2: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32, +h: {kok(k, s2) == True{} : Bool}) -> {Rr.mem_ph(Ws.wrap(k, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, k, crc, cnt, total, eof, seen) : Rr.Rd}:
  match k:
    case Ws.KL{}:
      match s2:
        case Ws.SH{+r, +o, +fs, +ps, +last}:
          Nt.clash.ft({Rr.mem_ph(Ws.wrap(Ws.KL{}, Ws.sph(Ws.SH{r, o, fs, ps, last})), Hb.BR(d, rs, n, Ws.srd(Ws.SH{r, o, fs, ps, last})), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(Ws.SH{r, o, fs, ps, last}), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, Ws.SH{r, o, fs, ps, last}, Ws.KL{}, crc, cnt, total, eof, seen) : Rr.Rd}, h)
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          Nt.clash.ft({Rr.mem_ph(Ws.wrap(Ws.KL{}, Ws.sph(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), Hb.BR(d, rs, n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}, crc, cnt, total, eof, seen) : Rr.Rd}, h)
        case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
          Nt.clash.ft({Rr.mem_ph(Ws.wrap(Ws.KL{}, Ws.sph(Ws.SS{p, P, bs, fin, o, fs, ps, left})), Hb.BR(d, rs, n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left})), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(Ws.SS{p, P, bs, fin, o, fs, ps, left}), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}, crc, cnt, total, eof, seen) : Rr.Rd}, h)
        case Ws.SE{+r, +o, +ps}:
          {==}
    case Ws.KF{}:
      {==}
    case Ws.KI{}:
      Nt.clash.ft({Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, crc, cnt, total, eof, seen) : Rr.Rd}, h)

def MNKF(+seen: U32, +d: Nat, +rs: List<&2, U32>, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +os: List<&2, U32>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k: Ws.Sk, +Y: List<&2, U32>, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +h: {kok(k, s2) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +eL: {os2 == Lk.rev_onto(Lk.rev_onto(Y, []), os) : List<&2, U32>}, ft: Ga.FITT([], [], os, Y, os2, pos2, total, from)) -> Sigma<&2, &2, {Rr.mem_new(Ws.wz(d, rs, n, e, os2, pos2, s2, k), crc, cnt, total, from, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, k, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd}, _ => {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}>:
  match ft:
    case (+hp, +kn):
      +l2 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Lk.rev_onto(Y, []), os)), Nat.add(Pk.lenn(Lk.rev_onto(Y, [])), Pk.lenn(os)), Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), Lk.ro.len(Lk.rev_onto(Y, []), os), Arr.C4.Nat.add_comm(Pk.lenn(Lk.rev_onto(Y, [])), Pk.lenn(os)))
      +hb2 = Wf.RWL(Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), Pk.lenn(os2), Lk.Bd(e), True{}, Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), Pk.lenn(Lk.rev_onto(Lk.rev_onto(Y, []), os)), Pk.lenn(os2), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(Lk.rev_onto(Y, []), os)), Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), l2), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.rev_onto(Lk.rev_onto(Y, []), os), os2, Equal.sym(List<&2, U32>, os2, Lk.rev_onto(Lk.rev_onto(Y, []), os), eL))), Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), Lk.Bd(e), hO2, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim)))
      +e2 = Equal.cong(List<&2, U32>, Rr.Rd, l => Rr.mem_new(W.Wz{Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, l)), pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2)}, crc, cnt, total, from, eof, seen), os2, Lk.rev_onto(Lk.rev_onto(Y, []), os), eL)
      +e3 = Gm.MN(e, he, h2e, os, Lk.rev_onto(Y, []), hb2, Hb.BR(d, rs, n, Ws.srd(s2)), pos2, from, hfr, hp, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2), crc, cnt, total, eof, seen)
      +e4 = Equal.cong(List<&2, U32>, Rr.Rd, l => Rr.mem_ph(Ws.wrap(k, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, l)), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Lk.rev_onto(Lk.rev_onto(Y, []), os), os2, Equal.sym(List<&2, U32>, os2, Lk.rev_onto(Lk.rev_onto(Y, []), os), eL))
      +e5 = PH(k, s2, d, rs, n, e, os2, pos2, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)), h)
      (Equal.trans(Rr.Rd, Rr.mem_new(Ws.wz(d, rs, n, e, os2, pos2, s2, k), crc, cnt, total, from, eof, seen), Rr.mem_new(W.Wz{Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2)}, crc, cnt, total, from, eof, seen), Ga.mres(d, rs, n, e, os2, pos2, s2, k, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e2, Equal.trans(Rr.Rd, Rr.mem_new(W.Wz{Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2)}, crc, cnt, total, from, eof, seen), Rr.mem_ph(Ws.wrap(k, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Ga.mres(d, rs, n, e, os2, pos2, s2, k, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e3, Equal.trans(Rr.Rd, Rr.mem_ph(Ws.wrap(k, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Rr.mem_ph(Ws.wrap(k, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Ga.mres(d, rs, n, e, os2, pos2, s2, k, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e4, e5))), Equal.trans(Nat, U32.to_nat((pos2 - from : U32)), Pk.lenn(Lk.rev_onto(Y, [])), Pk.lenn(Y), kn, Lk.ro.len0(Y)))

# Exported: mem_new on it, the CRC and the counts on over the new bytes Y
def MNK(+seen: U32, +d: Nat, +rs: List<&2, U32>, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +os: List<&2, U32>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k: Ws.Sk, +Y: List<&2, U32>, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +h: {kok(k, s2) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> Sigma<&2, &2, {Rr.mem_new(Ws.wz(d, rs, n, e, os2, pos2, s2, k), crc, cnt, total, from, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, k, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd}, _ => {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}>:
  +eL = Equal.trans(List<&2, U32>, os2, Lk.lapp(Y, os), Lk.rev_onto(Lk.rev_onto(Y, []), os), eY, Equal.sym(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(Y, []), os), Lk.lapp(Y, os), Wi.RR(Y, [], os)))
  MNKF(seen, d, rs, n, eof, e, lim, he, h2e, hlim, os, crc, cnt, total, from, hfr, os2, pos2, s2, k, Y, hat2, h, hO2, eY, eL, Ga.FIT([], [], os, Y, os2, pos2, total, from, hfr, eL, hat2))

# the run went forward: pos2 = |Y ++ os| is at least from = |os|
def HPP.go(+os: List<&2, U32>, +Y: List<&2, U32>, +pos2: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +hp: {U32.to_nat(pos2) == Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))) : Nat}) -> {Nat.is_lt(U32.to_nat(pos2), U32.to_nat(from)) == False{} : Bool}:
  Nt.le.nlt(U32.to_nat(from), U32.to_nat(pos2), Nt.le.rw(U32.to_nat(from), Pk.lenn(os), U32.to_nat(pos2), hfr, Nt.le.rwb(Pk.lenn(os), Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), U32.to_nat(pos2), Equal.sym(Nat, U32.to_nat(pos2), Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), hp), Nt.le.addr(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))))))

def HPP.ft(+os: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +pos2: U32, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, ft: Ga.FITT([], [], os, Y, os2, pos2, total, from)) -> {Nat.is_lt(U32.to_nat(pos2), U32.to_nat(from)) == False{} : Bool}:
  match ft:
    case (+hp, +kn):
      HPP.go(os, Y, pos2, from, hfr, hp)

def HPP(+os: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +pos2: U32, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> {Nat.is_lt(U32.to_nat(pos2), U32.to_nat(from)) == False{} : Bool}:
  +eL = Equal.trans(List<&2, U32>, os2, Lk.lapp(Y, os), Lk.rev_onto(Lk.rev_onto(Y, []), os), eY, Equal.sym(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(Y, []), os), Lk.lapp(Y, os), Wi.RR(Y, [], os)))
  HPP.ft(os, Y, os2, pos2, total, from, hfr, Ga.FIT([], [], os, Y, os2, pos2, total, from, hfr, eL, hat2))

# How the reader went on
# ----------------------

# at a block boundary at or past the stop bit, with a block to come
def atb(zz: W.Wz, +stop: U32) -> Bool:
  match zz:
    case W.Wz{br, out, pos, ph, +last}:
      match br:
        case D.Br{a, +bp, n, buf, +bc}:
          match ph:
            case W.PHead{}:
              Bool.and(Bool.not(last), U32.is_le(stop, ((bp << 3n) - bc : U32)))
            case _:
              False{}

# the measure fell, or it stands and the window is full or the reader is at
# a boundary at or past the stop
def PG(r: Rr.Rd, +lim: U32, +stop: U32, +m2: Nat, +m: Nat) -> Bool:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      Bool.or(Nat.is_lt(m2, m), Bool.and(Nat.is_eq(m2, m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(from), 258n)), atb(zz, stop))))

def stof(r: Rr.Rd) -> Rr.Rs:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      st

# Exported: the invariant again, live, and how it went on
def SMR(+KM: R4.Km, r: Rr.Rd, r2: Rr.Rd, r3: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +w: Bool, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, R4.RI(KM, r, d, z, I, N, n, eof, e, lim, Q, G, out, m2), _ => Sigma<&2, &2, {stof(r2) == Rr.RGo{} : Rr.Rs}, _ => {Bool.or(w, PG(r3, lim, stop, m2, m)) == True{} : Bool}>>>

def SMRT(+KM: R4.Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +w: Bool, +m: Nat, h: SMR(KM, a, a, a, d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m)) -> SMR(KM, b, b, b, d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m):
  %eab : SMR(KM, _, _, _, d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m)
  h

# the stream ended: the trailer next (gsz's MEND and gs7's MK)
def SKL(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +stop: U32, +w: Bool, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +Y: List<&2, U32>, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +r: Hb.RS, +oN: Nat, +ps: List<&2, List<&2, Bool>>, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SE{r, oN, ps}), +hk: {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}) -> SMR(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m):
  +H0 = St.onto(done, [])
  +hD2 = Gx.MD(os, G, D, H0, hD, Y, os2, eY)
  +eD = Gr.MO(Rr.mem_floor(from, seen), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, r, oN, ps, inv2, List.append(&2, U32, D, Lk.rev_onto(Y, [])), H0, o, {==}, hD2)
  +ec = Equal.trans(U32, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), Crc32.list(0, List.append(&2, U32, D, Lk.rev_onto(Y, []))), Crc32.list(0, o), Gd.MC.crc(D, Y), Equal.cong(List<&2, U32>, U32, l => Crc32.list(0, l), List.append(&2, U32, D, Lk.rev_onto(Y, [])), o, eD))
  +ek = Equal.trans(U32, (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), U32.from_nat(List.length(&2, U32, List.append(&2, U32, D, Lk.rev_onto(Y, [])))), U32.from_nat(List.length(&2, U32, o)), Gd.MC.cnt(D, Y, (pos2 - from : U32), hk), Equal.cong(List<&2, U32>, U32, l => U32.from_nat(List.length(&2, U32, l)), List.append(&2, U32, D, Lk.rev_onto(Y, [])), o, eD))
  +eL = Equal.trans(List<&2, U32>, Lk.lapp(os2, G), St.onto(List.append(&2, U32, D, Lk.rev_onto(Y, [])), H0), St.onto(o, H0), hD2, Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, H0), List.append(&2, U32, D, Lk.rev_onto(Y, [])), o, eD))
  +e1 = Equal.cong(Rr.Rd, Rr.Rd, x => C.alive(x), Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Gz.TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), (total + (pos2 - from : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}}, Gz.MR(d, z, I, N, n, eof, e, os2, pos2, r, oN, ps, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), Crc32.list(0, o), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), U32.from_nat(List.length(&2, U32, o)), ec, ek, (total + (pos2 - from : U32) : U32), Rr.mem_seen(seen, (pos2 - from : U32))))
  +hTB = Gr.MTL(Rr.mem_floor(from, seen), z, I, N, eof, pad, List.drop(&2, U32, z, B), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, r, oN, ps, inv2, B, {==}, hBz, hpd, hT, hIB)
  +hBP = R7.ENDP(Rr.mem_floor(from, seen), z, I, N, eof, pad, List.drop(&2, U32, z, B), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, r, oN, ps, inv2, B, {==}, hBz, hpd, hT, hIB)
  +hPN = R7.TBN(z, I, N, eof, hE, B, hBz, Hb.rP(r), hBP, Ws.INV.P(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os2, G, pos2, Ws.SE{r, oN, ps}, inv2))
  +hY2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.sub(B, I))), List.drop(&2, U32, z, B), BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl), Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, z, k), Nat.add(I, Nat.sub(B, I)), B, Arr.V.Sub.back(B, I, hIB)), htl)
  +mk = Nt.lt.sub2(Nat.sub(N, Nat.sub(B, I)), m, Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), hm, Nt.lt.self(Nat.sub(N, Nat.sub(B, I))))
  +hat2 = Ga.IAT(Rr.mem_floor(from, seen), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SE{r, oN, ps}, inv2)
  +hgk2 = R7.INV.K(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SE{r, oN, ps}, inv2)
  SMRT(KM, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Gz.TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), (total + (pos2 - from : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}}, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), Equal.sym(Rr.Rd, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Gz.TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), (total + (pos2 - from : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}}, e1), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m,
    (Nat.sub(N, Nat.sub(B, I)), (({==}, ({==}, (Nat.sub(B, I), (Gz.TB(r), (os2, (pos2, (done, (o, (tl, (o2, ({==}, ({==}, (hTB, (hPN, ((hat2, (hO2, hgk2)), (eL, ({==}, ({==}, (hY2, (hob, (hout, (gz, {==})))))))))))))))))))))), ({==}, Sg.OR2(w, Bool.or(Nat.is_lt(Nat.sub(N, Nat.sub(B, I)), m), Bool.and(Nat.is_eq(Nat.sub(N, Nat.sub(B, I)), m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), False{}))), Sg.OR1(Nat.is_lt(Nat.sub(N, Nat.sub(B, I)), m), Bool.and(Nat.is_eq(Nat.sub(N, Nat.sub(B, I)), m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), False{})), mk))))))

def isl(+k: Ws.Sk) -> Bool:
  match k:
    case Ws.KL{}:
      True{}
    case _:
      False{}

def EQR(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      EQR(p)

# the measure stands
def PGE(w: Bool, +m: Nat, +b: Bool, +h: {Bool.or(w, b) == True{} : Bool}) -> {Bool.or(w, Bool.or(Nat.is_lt(m, m), Bool.and(Nat.is_eq(m, m), b))) == True{} : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      Sg.OR2(Nat.is_lt(m, m), Bool.and(Nat.is_eq(m, m), b), Equal.trans(Bool, Bool.and(Nat.is_eq(m, m), b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, v => Bool.and(v, b), Nat.is_eq(m, m), True{}, EQR(m)), h))

# seg's stop test is atb
def ATS(+s: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +stop: U32) -> {Sg.stp(d, rs, n, stop, s) == atb(Ws.wz(d, rs, n, e, os, pos, s, Ws.KL{}), stop) : Bool}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

# stopped with the stream going on: live again
def SKF(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +stop: U32, +w: Bool, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +Y: List<&2, U32>, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hk: {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}, +hf: {Bool.or(w, Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2))) == True{} : Bool}) -> SMR(KM, Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RGo{}}, Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RGo{}}, Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m):
  +hat2 = Ga.IAT(Rr.mem_floor(from, seen), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2)
  +hgk2 = R7.INV.K(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2)
  +b1 = Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n))
  +h1 = Equal.trans(Bool, Bool.or(w, Bool.or(b1, atb(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), stop))), Bool.or(w, Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2))), True{}, Equal.cong(Bool, Bool, v => Bool.or(w, Bool.or(b1, v)), atb(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), stop), Sg.stp(d, Wp.win(z, I, N), n, stop, s2), Equal.sym(Bool, Sg.stp(d, Wp.win(z, I, N), n, stop, s2), atb(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), stop), ATS(s2, d, Wp.win(z, I, N), n, e, os2, pos2, stop))), hf)
  +hp = PGE(w, m, Bool.or(b1, atb(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), stop)), h1)
  (m, (({==}, ({==}, (os2, (pos2, (s2, (done, (List.append(&2, U32, D, Lk.rev_onto(Y, [])), (o, (tl, (o2, (pad, (B, (Ws.KL{}, ({==}, ({==}, ({==}, ((hat2, (hO2, hgk2)), (Mf.INV.re(Rr.mem_floor(from, seen), Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - from : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2, Mf.RUNM(Ws.smod(s2), os2, from, pos2, seen, Q, hQ, hat2, HPP(os, Y, os2, pos2, total, from, hfr, hat2, eY), Mf.INV.m(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2))), (hpd, (hT, (hBz, (hIB, (htl, (hob, (Gx.MD(os, G, D, St.onto(done, []), hD, Y, os2, eY), (Gd.MC.crc(D, Y), (Gd.MC.cnt(D, Y, (pos2 - from : U32), hk), (hout, (gz, hm))))))))))))))))))))))))))))), ({==}, hp)))

# Exported: SMN: L, mem_new of a state stopped at the stream's end, or with
# it going on (the window full or at a boundary at or past the stop, or
# anyhow with w)
def SMNK(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +stop: U32, +w: Bool, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +Y: List<&2, U32>, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, k: Ws.Sk, s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hk: {kok(k, s2) == True{} : Bool}, +hf: {Bool.or(w, Bool.or(isl(k), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2)))) == True{} : Bool}, +hc: {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}) -> SMR(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m):
  match k:
    case Ws.KL{}:
      match s2:
        case Ws.SH{+r, +o_, +fs, +ps, +last}:
          Nt.clash.ft(SMR(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, o_, fs, ps, last}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, o_, fs, ps, last}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, o_, fs, ps, last}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m), hk)
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +o_, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          Nt.clash.ft(SMR(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SU{r, l1, l2, ts, fin, o_, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SU{r, l1, l2, ts, fin, o_, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SU{r, l1, l2, ts, fin, o_, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m), hk)
        case Ws.SS{+p, +P, +bs, +fin, +o_, +fs, +ps, +left}:
          Nt.clash.ft(SMR(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SS{p, P, bs, fin, o_, fs, ps, left}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SS{p, P, bs, fin, o_, fs, ps, left}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SS{p, P, bs, fin, o_, fs, ps, left}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m), hk)
        case Ws.SE{+r, +o_, +ps}:
          SKL(seen, KM, d, hd, z, I, N, n, hn, hzI, eof, hE, e, he, h2e, lim, hlim, Q, hQ, G, out, os, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, stop, w, total, from, hfr, os2, pos2, Y, hO2, eY, r, o_, ps, inv2, hc)
    case Ws.KF{}:
      SKF(seen, KM, d, hd, z, I, N, n, hn, hzI, eof, hE, e, he, h2e, lim, hlim, Q, hQ, G, out, os, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, stop, w, total, from, hfr, os2, pos2, Y, hO2, eY, s2, inv2, hc, hf)
    case Ws.KI{}:
      Nt.clash.ft(SMR(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m), hk)

def SMNJ(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +stop: U32, +w: Bool, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +Y: List<&2, U32>, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +k: Ws.Sk, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hk: {kok(k, s2) == True{} : Bool}, +hf: {Bool.or(w, Bool.or(isl(k), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2)))) == True{} : Bool}, j: Sigma<&2, &2, {Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen) == Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd}, _ => {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}>) -> SMR(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m):
  match j:
    case (+e1, +hc):
      SMRT(KM, C.alive(Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)))), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Equal.cong(Rr.Rd, Rr.Rd, x => C.alive(x), Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen), Equal.sym(Rr.Rd, Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen), Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e1)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m,
        SMNK(seen, KM, d, hd, z, I, N, n, hn, hzI, eof, hE, e, he, h2e, lim, hlim, Q, hQ, G, out, os, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, stop, w, total, from, hfr, os2, pos2, Y, hO2, eY, k, s2, inv2, hk, hf, hc))

# Exported: SMN: mem_new of a state stopped at the stream's end, or with it
# going on (the window full or at a boundary at or past the stop; anyhow
# with w), made live
def SMN(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +stop: U32, +w: Bool, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +Y: List<&2, U32>, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +k: Ws.Sk, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hk: {kok(k, s2) == True{} : Bool}, +hf: {Bool.or(w, Bool.or(isl(k), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2)))) == True{} : Bool}) -> SMR(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, w, m):
  SMNJ(seen, KM, d, hd, z, I, N, n, hn, hzI, eof, hE, e, he, h2e, lim, hlim, Q, hQ, G, out, os, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, stop, w, total, from, hfr, os2, pos2, Y, hO2, eY, k, s2, inv2, hk, hf, MNK(seen, d, Wp.win(z, I, N), n, eof, e, lim, he, h2e, hlim, os, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, hfr, os2, pos2, s2, k, Y, Ga.IAT(Rr.mem_floor(from, seen), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2), hk, hO2, eY))

