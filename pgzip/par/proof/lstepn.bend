# The chain's step (chain.bend's stepj) at any view, the input's end or
# not: proof/chstep2's CST without its end, for par/chain.bend's copies. A
# member's data that runs short of input leaves the reader short (RIn), its
# invariant kept (the next view makes it go on: lview). And the output
# window never shrinks in a step (rpos). Written by gen_lstepn.py from
# proof/'s segm, chstep and chstep2.
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsm.bend as Gm
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsd.bend as Gd
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gsx.bend as Gx
import ../../../gzip-frame/proof/gsz.bend as Gz
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wdi.bend as Wi
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/lzr.bend as Lz
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../chain.bend as C
import ../../proof/seg.bend as Sg
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/proof/gs0.bend as R0
import ../../../deflate/wdrive.bend as Wd
import ../../../deflate/proof/weof.bend as We
import ../../seg.bend as SG
import ../../proof/accs.bend as As2
import ../../proof/rest.bend as Rs
import ../../proof/segm.bend as Sm
import ../../../deflate/proof/wvb.bend as Wv
import ../../../gzip-frame/head.bend as Gzh
import ../../../byte-words/words.bend as Words
import ../../proof/chstep.bend as Cs
import ../../proof/chstep2.bend as Cs2
import ../chain.bend as Cn

# the run short of input: mem_ph leaves the reader short
def PHI(+s2: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os2: List<&2, U32>, +pos2: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32, +h: {eof == False{} : Bool}) -> {Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), crc, cnt, total, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, crc, cnt, total, eof, seen) : Rr.Rd}:
  %Equal.sym(Bool, eof, False{}, h) : {Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), crc, cnt, total, _, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, crc, cnt, total, _, seen) : Rr.Rd}
  {==}

def MNKI(+seen: U32, +d: Nat, +rs: List<&2, U32>, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +os: List<&2, U32>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +Y: List<&2, U32>, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +h: {eof == False{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +eL: {os2 == Lk.rev_onto(Lk.rev_onto(Y, []), os) : List<&2, U32>}, ft: Ga.FITT([], [], os, Y, os2, pos2, total, from)) -> Sigma<&2, &2, {Rr.mem_new(Ws.wz(d, rs, n, e, os2, pos2, s2, Ws.KI{}), crc, cnt, total, from, eof, seen) == Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd}, _ => {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}>:
  match ft:
    case (+hp, +kn):
      +l2 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Lk.rev_onto(Y, []), os)), Nat.add(Pk.lenn(Lk.rev_onto(Y, [])), Pk.lenn(os)), Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), Lk.ro.len(Lk.rev_onto(Y, []), os), Arr.C4.Nat.add_comm(Pk.lenn(Lk.rev_onto(Y, [])), Pk.lenn(os)))
      +hb2 = Wf.RWL(Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), Pk.lenn(os2), Lk.Bd(e), True{}, Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), Pk.lenn(Lk.rev_onto(Lk.rev_onto(Y, []), os)), Pk.lenn(os2), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(Lk.rev_onto(Y, []), os)), Nat.add(Pk.lenn(os), Pk.lenn(Lk.rev_onto(Y, []))), l2), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.rev_onto(Lk.rev_onto(Y, []), os), os2, Equal.sym(List<&2, U32>, os2, Lk.rev_onto(Lk.rev_onto(Y, []), os), eL))), Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), Lk.Bd(e), hO2, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim)))
      +e2 = Equal.cong(List<&2, U32>, Rr.Rd, l => Rr.mem_new(W.Wz{Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, l)), pos2, Ws.wrap(Ws.KI{}, Ws.sph(s2)), Ws.slast(s2)}, crc, cnt, total, from, eof, seen), os2, Lk.rev_onto(Lk.rev_onto(Y, []), os), eL)
      +e3 = Gm.MN(e, he, h2e, os, Lk.rev_onto(Y, []), hb2, Hb.BR(d, rs, n, Ws.srd(s2)), pos2, from, hfr, hp, Ws.wrap(Ws.KI{}, Ws.sph(s2)), Ws.slast(s2), crc, cnt, total, eof, seen)
      +e4 = Equal.cong(List<&2, U32>, Rr.Rd, l => Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, l)), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Lk.rev_onto(Lk.rev_onto(Y, []), os), os2, Equal.sym(List<&2, U32>, os2, Lk.rev_onto(Lk.rev_onto(Y, []), os), eL))
      +e5 = PHI(s2, d, rs, n, e, os2, pos2, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32)), h)
      (Equal.trans(Rr.Rd, Rr.mem_new(Ws.wz(d, rs, n, e, os2, pos2, s2, Ws.KI{}), crc, cnt, total, from, eof, seen), Rr.mem_new(W.Wz{Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.wrap(Ws.KI{}, Ws.sph(s2)), Ws.slast(s2)}, crc, cnt, total, from, eof, seen), Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e2, Equal.trans(Rr.Rd, Rr.mem_new(W.Wz{Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.wrap(Ws.KI{}, Ws.sph(s2)), Ws.slast(s2)}, crc, cnt, total, from, eof, seen), Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e3, Equal.trans(Rr.Rd, Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(Lk.rev_onto(Y, []), os))), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Rr.mem_ph(Ws.wrap(Ws.KI{}, Ws.sph(s2)), Hb.BR(d, rs, n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.slast(s2), Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Ga.mres(d, rs, n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(crc, Lk.rev_onto(Y, [])), (cnt + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), e4, e5))), Equal.trans(Nat, U32.to_nat((pos2 - from : U32)), Pk.lenn(Lk.rev_onto(Y, [])), Pk.lenn(Y), kn, Lk.ro.len0(Y)))

# Exported: the bytes in a reader's output window
def rpos(r: Rr.Rd) -> U32:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match zz:
        case W.Wz{br, o, +pos, ph, last}:
          pos

def ME.P(br: D.Br, -o: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> {rpos(Cn.alive(Rr.mem_end(br, o, pos, crc, cnt, total, eof))) == pos : U32}:
  match br:
    case D.Br{a, +bp, +n, +buf, +bc}:
      {==}

# the stream's end, or W.bad's stop (not last: bad data)
def MF.P(+last: Bool, br: D.Br, -o: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> {rpos(Cn.alive(Rr.mem_fin(last, br, o, pos, crc, cnt, total, eof, seen))) == pos : U32}:
  match last:
    case True{}:
      ME.P(br, o, pos, crc, cnt, total, eof)
    case False{}:
      {==}

def PIE(eof: Bool, -q: W.Ph, -br: D.Br, -o: Array<U32>, +pos: U32, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +seen: U32) -> {rpos(Cn.alive(Rr.mem_ph(W.PIn{q}, br, o, pos, last, crc, cnt, total, eof, seen))) == pos : U32}:
  match eof:
    case True{}:
      {==}
    case False{}:
      {==}

def MP.P(+eof: Bool, ph: W.Ph, br: D.Br, -o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +seen: U32) -> {rpos(Cn.alive(Rr.mem_ph(ph, br, o, pos, last, crc, cnt, total, eof, seen))) == pos : U32}:
  match ph:
    case W.PFull{q}:
      {==}
    case W.PIn{q}:
      PIE(eof, q, br, o, pos, last, crc, cnt, total, seen)
    case W.PEnd{}:
      MF.P(last, br, o, pos, crc, cnt, total, eof, seen)
    case W.PHead{}:
      {==}
    case W.PHuf{hs}:
      {==}
    case W.PSto{left}:
      {==}

def MC.P(r: Array<U32> & U32, br: D.Br, ph: W.Ph, +pos: U32, +last: Bool, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> {rpos(Cn.alive(Rr.mem_crc(r, br, ph, pos, last, cnt, total, eof, seen))) == pos : U32}:
  match r:
    case (o, +crc):
      MP.P(eof, ph, br, o, pos, last, crc, cnt, total, seen)

# a member's data: the window's new end
def AN.P(br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +seen: U32) -> {rpos(Cn.alive(Rr.mem_new(W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, eof, seen))) == pos : U32}:
  MC.P(Crc32.fast(o, from, (pos - from : U32), crc), br, ph, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), eof, Rr.mem_seen(seen, (pos - from : U32)))

def TC.P(ok: Bool, a: Array<U32>, o: Array<U32>, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.tr_crc_ok(ok, a, o, b, pos, nn, total, ef)) == pos : U32}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def TR.P(r: Array<U32> & U32, o: Array<U32>, +crc: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.tr_crc(r, o, crc, b, pos, nn, total, ef)) == pos : U32}:
  match r:
    case (a, +c):
      TC.P(U32.is_eq(c, crc), a, o, b, pos, nn, total, ef)

def TS.P(ok: Bool, a: Array<U32>, o: Array<U32>, +crc: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.tr_size_ok(ok, a, o, crc, b, pos, nn, total, ef)) == pos : U32}:
  match ok:
    case True{}:
      TR.P(Words.le32_at(a, b), o, crc, b, pos, nn, total, ef)
    case False{}:
      {==}

def TZ.P(r: Array<U32> & U32, o: Array<U32>, +crc: U32, +cnt: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.tr_size(r, o, crc, cnt, b, pos, nn, total, ef)) == pos : U32}:
  match r:
    case (a, +c):
      TS.P(U32.is_eq(c, cnt), a, o, crc, b, pos, nn, total, ef)

def TA.P(ok: Bool, a: Array<U32>, o: Array<U32>, +crc: U32, +cnt: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.tr_at(ok, a, o, crc, cnt, b, pos, nn, total, ef)) == pos : U32}:
  match ok:
    case True{}:
      TZ.P(Words.le32_at(a, (b + 4 : U32)), o, crc, cnt, b, pos, nn, total, ef)
    case False{}:
      {==}

def HC.P(r: Array<U32> & Bool, o: Array<U32>, +p: U32, +q: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At) -> {rpos(Rr.hd_hc(r, o, p, q, pos, nn, total, ef, at)) == pos : U32}:
  match r:
    case (a, ok):
      match ok:
        case True{}:
          {==}
        case False{}:
          {==}

def HS.P(r: Array<U32> & U32, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.hd_scan(r, o, p, pos, nn, total, ef)) == pos : U32}:
  match r:
    case (a, +flg):
      {==}

def HO.P(ok: Bool, a: Array<U32>, o: Array<U32>, +p: U32, +q: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At) -> {rpos(Rr.hd_ok(ok, a, o, p, q, pos, nn, total, ef, at)) == pos : U32}:
  match ok:
    case True{}:
      HC.P(Gzh.hcrc_at(a, p, q), o, p, q, pos, nn, total, ef, at)
    case False{}:
      HS.P(Words.byte_at(a, (p + 3 : U32)), o, p, pos, nn, total, ef)

def HF.P(r: Array<U32> & U32, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At) -> {rpos(Rr.hd_fits(r, o, p, pos, nn, total, ef, at)) == pos : U32}:
  match r:
    case (a, +q):
      HO.P((ef || U32.is_le((q + 1024 : U32), nn) && U32.is_le(p, q)), a, o, p, q, pos, nn, total, ef, at)

def HM.P(r: Array<U32> & Bool, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At) -> {rpos(Rr.hd_magic(r, o, p, pos, nn, total, ef, at)) == pos : U32}:
  match r:
    case (a, ok):
      match ok:
        case True{}:
          HF.P(Gzh.gz_body_at(a, p, nn), o, p, pos, nn, total, ef, at)
        case False{}:
          {==}

def HA.P(end: Bool, room: Bool, a: Array<U32>, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At, ok: Rr.Rs, +hs: {Cs2.isg(ok) == False{} : Bool}) -> {rpos(Rr.hd_at(end, room, a, o, p, pos, nn, total, ef, at, ok)) == pos : U32}:
  match end:
    case True{}:
      {==}
    case False{}:
      match room:
        case True{}:
          HM.P(Gzh.magic_at(a, p), o, p, pos, nn, total, ef, at)
        case False{}:
          {==}

def SO.P(ok: Bool, a: Array<U32>, o: Array<U32>, +q: U32, +flg: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.sc_ok(ok, a, o, q, pos, nn, flg, total, ef)) == pos : U32}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def SA.P(open: Bool, good: Bool, a: Array<U32>, o: Array<U32>, +q: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +bad: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.sc_at(open, good, a, o, q, pos, nn, flg, hp, crc, bad, total, ef)) == pos : U32}:
  match open:
    case False{}:
      match good:
        case True{}:
          SO.P((ef || U32.is_le((q + 1024 : U32), nn) && U32.is_le(q, (q + 1024 : U32))), a, o, q, flg, pos, nn, total, ef)
        case False{}:
          {==}
    case True{}:
      {==}

def SC.P(c: Gzh.Hc, o: Array<U32>, +q: U32, +flg: U32, +hp: Rr.Hp, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.sc_hc(c, o, q, hp, pos, nn, flg, total, ef)) == pos : U32}:
  match c:
    case Gzh.Hc{a, +crc, +bad}:
      SA.P(Rr.hs_open(hp), U32.is_eq(bad, 0), a, o, q, flg, hp, crc, bad, pos, nn, total, ef)

def SE.P(hz: Rr.Hz, o: Array<U32>, +p0: U32, +h0: Rr.Hp, +crc: U32, +bad: U32, +flg: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool) -> {rpos(Rr.sc_end(hz, o, p0, h0, crc, bad, pos, nn, flg, total, ef)) == pos : U32}:
  match hz:
    case Rr.Hz{a, +q, +h1, go}:
      +g0 = Rr.hc_got(flg, h0)
      +g1 = Rr.hc_got(flg, h1)
      SC.P(Gzh.hc_run(a, p0, ((q - p0 : U32) - (g1 - g0 : U32) : U32), g0, g1, crc, bad), o, q, flg, h1, pos, nn, total, ef)

# the window's end is the bytes CRC'd (the invariant's from)
def wp(zz: W.Wz) -> U32:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      pos

def ST.P(zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +ef: Bool) -> {rpos(Rr.st_trl(zz, crc, cnt, total, ef)) == wp(zz) : U32}:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          TA.P((ef || U32.is_le((p + 8 : U32), nn) && U32.is_le(p, (p + 8 : U32))), a, o, crc, cnt, p, pos, nn, total, ef)

def SH.P(zz: W.Wz, +total: U32, +ef: Bool, at: Rr.At, ok: Rr.Rs, +hs: {Cs2.isg(ok) == False{} : Bool}) -> {rpos(Rr.st_hdr(zz, total, ef, at, ok)) == wp(zz) : U32}:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          HA.P((ef && U32.is_eq(p, nn)), (ef || U32.is_le((p + 4 : U32), nn) && U32.is_le(p, (p + 4 : U32))), a, o, p, pos, nn, total, ef, at, ok, hs)

def SN.P(zz: W.Wz, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +ef: Bool) -> {rpos(Rr.st_scan(zz, flg, hp, crc, cnt, total, ef)) == wp(zz) : U32}:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          SE.P(Rr.hs_loop(U32.to_nat((nn - p : U32)), Rr.Hz{a, p, hp, (U32.is_lt(p, nn) && Rr.hs_open(hp))}, nn, flg), o, p, hp, crc, cnt, flg, pos, nn, total, ef)

# Exported: what a step gives: CSR, and the window no shorter than before
def CSX(+KM: R4.Km, r: Rr.Rd, r2: Rr.Rd, r3: Rr.Rd, r4: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, +from: U32) -> Data:
  Sigma<&2, &2, Cs2.CSR(KM, r, r2, r3, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), _ => {Nat.is_lt(U32.to_nat(rpos(r4)), U32.to_nat(from)) == False{} : Bool}>

def CSXT(+KM: R4.Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, +from: U32, h: CSX(KM, a, a, a, a, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from)) -> CSX(KM, b, b, b, b, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from):
  %eab : CSX(KM, _, _, _, _, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from)
  h

def EOF0(+eof: Bool, +N: Nat, +P: Nat, +h: {We.kin(eof, N, P) == True{} : Bool}) -> {eof == False{} : Bool}:
  match eof:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the new window's end is past the old one's
def YGE(Y: List<&2, U32>, +os: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(os), 1n+Pk.lenn(Lk.lapp(Y, os))) == True{} : Bool}:
  match Y:
    case Nil{}:
      Nt.le.refl(Pk.lenn(os))
    case Con{+y, +Yt}:
      Nt.lt.succ(Pk.lenn(os), 1n+Pk.lenn(Lk.lapp(Yt, os)), YGE(Yt, os))

# chstep's SMNE with no end
def SMNX(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k2: Ws.Sk, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hk2: {Sm.kok(k2, s2) == True{} : Bool}, +hg: {Bool.or(False{}, Bool.or(Sm.isl(k2), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2)))) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> Sm.SMR(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m):
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          match q9:
                                            case (+dF1, +q10):
                                              match q10:
                                                case (+FL, +q11):
                                                  match q11:
                                                    case (+lf, +q12):
                                                      match q12:
                                                        case (+ef, +q13):
                                                          match q13:
                                                            case (+dF2, +q14):
                                                              match q14:
                                                                case (+FD, +q15):
                                                                  match q15:
                                                                    case (+ld, +q16):
                                                                      match q16:
                                                                        case (+ed, +q17):
                                                                          match q17:
                                                                            case (+hh, +q18):
                                                                              match q18:
                                                                                case (+hF1, +q19):
                                                                                  match q19:
                                                                                    case (+hF2, +hN64):
                                                                                      Sm.SMN(seen,KM, d, hd, z, I, N, n, hn, hzI, eof, hE, e, he, h2e, lim, hlim, Q, hQ, G, out, os, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, stop, False{}, total, from, hfr, os2, pos2, Y, hO2, eY, k2, s2, inv2, hk2, hg)

def CSRT(+KM: R4.Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, h: Cs2.CSR(KM, a, a, a, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m)) -> Cs2.CSR(KM, b, b, b, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  %eab : Cs2.CSR(KM, _, _, _, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m)
  h

def NKI3(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hfn: {Sg.fin(Ws.KI{}, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hef: {eof == False{} : Bool}, mn: Sigma<&2, &2, {Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen) == Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd}, _ => {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat}>) -> Cs2.CSR(KM, Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match mn:
    case (+e1, +hk):
      CSRT(KM, Cn.alive(Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RIn{}}), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Equal.cong(Rr.Rd, Rr.Rd, x => Cn.alive(x), Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RIn{}}, Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen), Equal.sym(Rr.Rd, Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen), Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - from : U32))}, eof, Rr.RIn{}}, e1)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m,
        (m, (({==}, (R4.SKI(eof, N, Ws.srd(s2), R4.IRI(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2), hfn), (os2, (pos2, (s2, (done, (List.append(&2, U32, D, Lk.rev_onto(Y, [])), (o, (tl, (o2, (pad, (B, (Ws.KI{}, ({==}, ({==}, ({==}, ((hat2, (hO2, R7.INV.K(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2))), (Mf.INV.re(Rr.mem_floor(from, seen), Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - from : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2, Mf.RUNM(Ws.smod(s2), os2, from, pos2, seen, Q, hQ, hat2, Sm.HPP(os, Y, os2, pos2, total, from, hfr, hat2, eY), Mf.INV.m(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2))), (hpd, (hT, (hBz, (hIB, (htl, (hob, (Gx.MD(os, G, D, St.onto(done, []), hD, Y, os2, eY), (Gd.MC.crc(D, Y), (Gd.MC.cnt(D, Y, (pos2 - from : U32), hk), (hout, (gz, hm))))))))))))))))))))))))))))), ({==}, {==}))))

def NKI2(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hfn: {Sg.fin(Ws.KI{}, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hef: {eof == False{} : Bool}) -> Cs2.CSR(KM, Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  +eL = Equal.trans(List<&2, U32>, os2, Lk.lapp(Y, os), Lk.rev_onto(Lk.rev_onto(Y, []), os), eY, Equal.sym(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(Y, []), os), Lk.lapp(Y, os), Wi.RR(Y, [], os)))
  NKI3(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, he, h2e, hlim, hQ, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY, hat2, hef, MNKI(seen, d, Wp.win(z, I, N), n, eof, e, lim, he, h2e, hlim, os, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, hfr, os2, pos2, s2, Y, hat2, hef, hO2, eY, eL, Ga.FIT([], [], os, Y, os2, pos2, total, from, hfr, eL, hat2)))

# the input short: the reader short, its invariant kept
def NKI(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hfn: {Sg.fin(Ws.KI{}, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> Cs2.CSR(KM, Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KI{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          NKI2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, he, h2e, hlim, hQ, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY, Ga.IAT(Rr.mem_floor(from, seen), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2), EOF0(eof, N, Hb.rP(Ws.srd(s2)), hfn))

# the old chain's alive is the new one's
def ALQ(r: Rr.Rd) -> {C.alive(r) == Cn.alive(r) : Rr.Rd}:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match st:
        case Rr.RGo{}:
          {==}
        case Rr.RFull{}:
          {==}
        case Rr.RIn{}:
          {==}
        case Rr.RDone{}:
          {==}
        case Rr.RBadCrc{}:
          {==}
        case Rr.RBadSize{}:
          {==}
        case Rr.RBadData{}:
          {==}

# by the run's stop
def NK(k2: Ws.Sk, +seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hfn: {Sg.fin(k2, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> Cs2.CSR(KM, Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match k2:
    case Ws.KL{}:
      CSRT(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), ALQ(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Cs2.MG(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), SMNX(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, Ws.KL{}, inv2, hfn, {==}, hO2, Y, eY)))
    case Ws.KF{}:
      CSRT(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KF{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KF{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), ALQ(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KF{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Cs2.MG(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, Ws.KF{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), SMNX(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, Ws.KF{}, inv2, {==}, hfn, hO2, Y, eY)))
    case Ws.KI{}:
      NKI(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY)

def WGE(+r: U32, +pos2: U32, +from: U32, +os: List<&2, U32>, +Y: List<&2, U32>, +os2: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +ep: {r == pos2 : U32}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}) -> {Nat.is_lt(U32.to_nat(r), U32.to_nat(from)) == False{} : Bool}:
  %Equal.sym(U32, r, pos2, ep) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(from)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(pos2), Pk.lenn(os2), hat2) : {Nat.is_lt(_, U32.to_nat(from)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(from), Pk.lenn(os), hfr) : {Nat.is_lt(Pk.lenn(os2), _) == False{} : Bool}
  %Equal.sym(List<&2, U32>, os2, Lk.lapp(Y, os), eY) : {Nat.is_lt(Pk.lenn(_), Pk.lenn(os)) == False{} : Bool}
  Nt.le.nlt(Pk.lenn(os), Pk.lenn(Lk.lapp(Y, os)), YGE(Y, os))

# the run's outcome taken apart
def STN2(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k2: Ws.Sk, +e2: {SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)) == Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2) : W.Wz}, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hfn: {Sg.fin(k2, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> CSX(KM, Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from):
  +hat2 = Ga.IAT(Rr.mem_floor(from, seen), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2)
  +ep = AN.P(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.wrap(k2, Ws.sph(s2)), Ws.slast(s2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)
  CSXT(KM, Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Equal.cong(W.Wz, Rr.Rd, w => Cn.alive(Rr.mem_new(w, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), Equal.sym(W.Wz, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), e2)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from,
    (NK(k2, seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, inv2, hfn, hO2, Y, eY), WGE(rpos(Cn.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen))), pos2, from, os, Y, os2, eY, ep, hat2, hfr)))

def STN1(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, ry: Sigma<&2, &2, Ws.Rr, y => Sg.RQS(Rr.mem_floor(from, seen), 8n, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), z, I, N, n, d, eof, e, Q, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, lim, stop, os, y)>) -> CSX(KM, Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from):
  match ry:
    case (+y, +r0):
      match y:
        case Ws.Rr{+os2, +pos2, +s2, +k2}:
          match r0:
            case (+e2, +t0):
              match t0:
                case (+inv2, +t1):
                  match t1:
                    case (+hfn, +t2):
                      match t2:
                        case (+hO2, +ex):
                          match ex:
                            case (+Y, +eY):
                              STN2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, k2, e2, inv2, hfn, hO2, Y, eY)

def STN(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m))
    -> CSX(KM, Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from):
  match h:
    case (+os, +q0):
      match q0:
        case (+pos, +q1):
          match q1:
            case (+s, +q2):
              match q2:
                case (+done, +q3):
                  match q3:
                    case (+D, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+pad, +q8):
                                      match q8:
                                        case (+B, +q9):
                                          match q9:
                                            case (+k, +g0):
                                              match k:
                                                case Ws.KF{}:
                                                  match g0:
                                                    case (+ez, g1):
                                                      match g1:
                                                        case (+hks, g2):
                                                          Nt.clash.ft(CSX(KM, Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), R4.ks(Ws.KF{}), Rr.RGo{}, hks))
                                                case Ws.KI{}:
                                                  match g0:
                                                    case (+ez, g1):
                                                      match g1:
                                                        case (+hks, g2):
                                                          Nt.clash.ft(CSX(KM, Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), R4.ks(Ws.KI{}), Rr.RGo{}, hks))
                                                case Ws.KL{}:
                                                  match g0:
                                                    case (+ez, +p0):
                                                      match p0:
                                                        case (+hks, +p1):
                                                          match p1:
                                                            case (+efr, +p2):
                                                              match p2:
                                                                case (+ow, +p3):
                                                                  match ow:
                                                                    case (+hat, +ow1):
                                                                      match ow1:
                                                                        case (+hO, +hgk):
                                                                          match p3:
                                                                            case (+inv, +p4):
                                                                              match p4:
                                                                                case (+hpd, +p5):
                                                                                  match p5:
                                                                                    case (+hT, +p6):
                                                                                      match p6:
                                                                                        case (+hBz, +p7):
                                                                                          match p7:
                                                                                            case (+hIB, +p8):
                                                                                              match p8:
                                                                                                case (+htl, +p9):
                                                                                                  match p9:
                                                                                                    case (+hob, +p10):
                                                                                                      match p10:
                                                                                                        case (+hD, +p11):
                                                                                                          match p11:
                                                                                                            case (+hc, +p12):
                                                                                                              match p12:
                                                                                                                case (+hcn, +p13):
                                                                                                                  match p13:
                                                                                                                    case (+hout, +p14):
                                                                                                                      match p14:
                                                                                                                        case (+gz, +hm):
                                                                                                                          +E = Equal.trans(Rr.Rd, Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Equal.cong(W.Wz, Rr.Rd, x => Cn.seg_mem(x, crc, cnt, total, from, lim, eof, stop, seen), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), ez), Equal.trans(Rr.Rd, Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Equal.cong(U32, Rr.Rd, x => Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), x, cnt, total, from, lim, eof, stop, seen), crc, Crc32.list(0, D), hc), Equal.trans(Rr.Rd, Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Equal.cong(U32, Rr.Rd, x => Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), x, total, from, lim, eof, stop, seen), cnt, U32.from_nat(List.length(&2, U32, D)), hcn), Equal.cong(U32, Rr.Rd, x => Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, x, lim, eof, stop, seen), from, pos, efr))))
                                                                                                                          %Equal.sym(U32, from, pos, efr) : CSX(KM, Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, _)
                                                                                                                          CSXT(KM, Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Equal.sym(Rr.Rd, Cn.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cn.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), E), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, pos, STN1(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, total, pos, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hat, Cs.SEGA(Rr.mem_floor(pos, seen), z, I, N, n, d, eof, e, lim, Q, stop, env, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, os, pos, s, hT, hO, inv)))

# the reader between members, from its invariant
def ABD(-zz: W.Wz, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> Data:
  Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : W.Wz}, _ => {from == pos : U32}>>>>

def FP.RT(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> ABD(zz, from, d, z, I, N, n, e):
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      match q8:
                                        case (+h9, +q9):
                                          (p, (os, (pos, (h8, h9))))

def FP.RH(+K: R4.Km, -zz: W.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> ABD(zz, from, d, z, I, N, n, e):
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+Y, +q5):
                          match q5:
                            case (+orest, +q6):
                              match q6:
                                case (+h7, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      (p, (os, (pos, (h7, h8))))

def FP.RS(+K: R4.Km, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> ABD(zz, from, d, z, I, N, n, e):
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+X, +q5):
                          match q5:
                            case (+R, +q6):
                              match q6:
                                case (+o, +q7):
                                  match q7:
                                    case (+tl, +q8):
                                      match q8:
                                        case (+o2, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  (p, (os, (pos, (h10, h11))))

def NSH(+r: U32, +p: U32, +from: U32, +e1: {r == p : U32}, +e2: {from == p : U32}) -> {Nat.is_lt(U32.to_nat(r), U32.to_nat(from)) == False{} : Bool}:
  %Equal.sym(U32, r, from, Equal.trans(U32, r, p, from, e1, Equal.sym(U32, from, p, e2))) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(from)) == False{} : Bool}
  Nt.le.nlt(U32.to_nat(from), U32.to_nat(from), Nt.le.refl(U32.to_nat(from)))

def ST.L(-zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, h: ABD(zz, from, d, z, I, N, n, e)) -> {Nat.is_lt(U32.to_nat(rpos(Rr.st_trl(zz, crc, cnt, total, eof))), U32.to_nat(from)) == False{} : Bool}:
  match h:
    case (+p, +q0):
      match q0:
        case (+os, +q1):
          match q1:
            case (+pos, +q2):
              match q2:
                case (+ez, +ef):
                  %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {Nat.is_lt(U32.to_nat(rpos(Rr.st_trl(_, crc, cnt, total, eof))), U32.to_nat(from)) == False{} : Bool}
                  NSH(rpos(Rr.st_trl(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, eof)), pos, from, ST.P(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, eof), ef)

def SH0.L(-zz: W.Wz, +from: U32, +total: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, h: ABD(zz, from, d, z, I, N, n, e)) -> {Nat.is_lt(U32.to_nat(rpos(Rr.st_hdr(zz, total, eof, Rr.AHdr{}, Rr.RDone{}))), U32.to_nat(from)) == False{} : Bool}:
  match h:
    case (+p, +q0):
      match q0:
        case (+os, +q1):
          match q1:
            case (+pos, +q2):
              match q2:
                case (+ez, +ef):
                  %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {Nat.is_lt(U32.to_nat(rpos(Rr.st_hdr(_, total, eof, Rr.AHdr{}, Rr.RDone{}))), U32.to_nat(from)) == False{} : Bool}
                  NSH(rpos(Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, Rr.AHdr{}, Rr.RDone{})), pos, from, SH.P(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, Rr.AHdr{}, Rr.RDone{}, {==}), ef)

def SH1.L(-zz: W.Wz, +from: U32, +total: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, h: ABD(zz, from, d, z, I, N, n, e)) -> {Nat.is_lt(U32.to_nat(rpos(Rr.st_hdr(zz, total, eof, Rr.AFirst{}, Rr.RBadData{}))), U32.to_nat(from)) == False{} : Bool}:
  match h:
    case (+p, +q0):
      match q0:
        case (+os, +q1):
          match q1:
            case (+pos, +q2):
              match q2:
                case (+ez, +ef):
                  %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {Nat.is_lt(U32.to_nat(rpos(Rr.st_hdr(_, total, eof, Rr.AFirst{}, Rr.RBadData{}))), U32.to_nat(from)) == False{} : Bool}
                  NSH(rpos(Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, Rr.AFirst{}, Rr.RBadData{})), pos, from, SH.P(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, Rr.AFirst{}, Rr.RBadData{}, {==}), ef)

def SN.L(-zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, h: ABD(zz, from, d, z, I, N, n, e)) -> {Nat.is_lt(U32.to_nat(rpos(Rr.st_scan(zz, flg, hp, crc, cnt, total, eof))), U32.to_nat(from)) == False{} : Bool}:
  match h:
    case (+p, +q0):
      match q0:
        case (+os, +q1):
          match q1:
            case (+pos, +q2):
              match q2:
                case (+ez, +ef):
                  %Equal.sym(W.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez) : {Nat.is_lt(U32.to_nat(rpos(Rr.st_scan(_, flg, hp, crc, cnt, total, eof))), U32.to_nat(from)) == False{} : Bool}
                  NSH(rpos(Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), flg, hp, crc, cnt, total, eof)), pos, from, SN.P(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), flg, hp, crc, cnt, total, eof), ef)

def STEN(+KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, at: Rr.At, h: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(KM, Rr.step(at, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          match q9:
                                            case (+dF1, +q10):
                                              match q10:
                                                case (+FL, +q11):
                                                  match q11:
                                                    case (+lf, +q12):
                                                      match q12:
                                                        case (+ef, +q13):
                                                          match q13:
                                                            case (+dF2, +q14):
                                                              match q14:
                                                                case (+FD, +q15):
                                                                  match q15:
                                                                    case (+ld, +q16):
                                                                      match q16:
                                                                        case (+ed, +q17):
                                                                          match q17:
                                                                            case (+hh, +q18):
                                                                              match q18:
                                                                                case (+hF1, +q19):
                                                                                  match q19:
                                                                                    case (+hF2, +hN64):
                                                                                      R0.STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, at, h)

# Exported: a live step at any view
def CSN(+KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, at: Rr.At, +h: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> CSX(KM, Cn.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), Cn.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), Cn.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), Cn.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, from):
  match at:
    case Rr.AMem{+seen}:
      STN(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, h)
    case Rr.ATrl{}:
      (Cs2.ST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, crc, cnt, total, eof, STEN(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.ATrl{}, h)), ST.L(zz, from, crc, cnt, total, eof, d, z, I, N, n, e, FP.RT(KM, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)))
    case Rr.AHdr{}:
      (Cs2.SH(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, total, eof, Rr.AHdr{}, Rr.RDone{}, {==}, STEN(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.AHdr{}, h)), SH0.L(zz, from, total, eof, d, z, I, N, n, e, FP.RH(KM, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, h)))
    case Rr.AFirst{}:
      (Cs2.SH(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, total, eof, Rr.AFirst{}, Rr.RBadData{}, {==}, STEN(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.AFirst{}, h)), SH1.L(zz, from, total, eof, d, z, I, N, n, e, FP.RH(KM, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, h)))
    case Rr.AScan{+flg, +hp}:
      (Cs2.SN(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, flg, hp, crc, cnt, total, eof, STEN(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.AScan{flg, hp}, h)), SN.L(zz, from, flg, hp, crc, cnt, total, eof, d, z, I, N, n, e, FP.RS(KM, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)))
