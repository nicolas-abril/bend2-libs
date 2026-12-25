# The frame through a region's other steps (chain.bend's gr_of): a member's
# end, its trailer and the next header, or a chunk put aside, whatever the
# bytes are: no lane written and none of the region's lists changed but at
# their head. Written by gen_lreg.py from lfm.in.
# - MB: after a member's end: the region ends there (M2), or goes on with
#   the trailer noted (M1).
# - GRO: gr_of from any state: GO's cases.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../byte-words/words.bend as Words
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/head.bend as Gzh
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gzwg.bend as Wg
import ../find.bend as F
import ../mark.bend as Ml
import ../resw.bend as Rw
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltb.bend as Tb
import ./lfg.bend as Fg


# The next header
# ---------------

type RA<-ta: Arr.D.BT, -to: Arr.D.BT, -pos: U32, -n: U32, -a: Array<U32>, -o: Array<U32>, -p: U32, -n2: U32> is Data:
  RA{qa: {Arr.AR.toArr(ta) == a : Array<U32>}, qo: {Arr.AR.toArr(to) == o : Array<U32>}, qp: {p == pos : U32}, qn: {n2 == n : U32}}

# a reader over the same arrays at the same place
def RK(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +n: U32, r: Rr.Rd) -> Data:
  match r:
    case Rr.Rd{W.Wz{D.Br{a, q, n2, buf, cnt}, o, p, ph, last}, crc, cnt2, total, from, at, eof, st}:
      RA<ta, to, pos, n, a, o, p, n2>


def hdhc(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, r: Array<U32> & Bool, +e: {Wg.mA(r) == Arr.AR.toArr(ta) : Array<U32>}, +p: U32, +n: U32, +total: U32, +eof: Bool, +q: U32, at: Rr.At) -> RK(ta, to, pos, n, Rr.hd_hc(r, Arr.AR.toArr(to), p, q, pos, n, total, eof, at)):
  match r:
    case (a, True{}):
      RA{Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e), {==}, {==}, {==}}
    case (a, False{}):
      RA{Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e), {==}, {==}, {==}}

def hdscan(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, r: Array<U32> & U32, +e: {Wg.rA(r) == Arr.AR.toArr(ta) : Array<U32>}, +p: U32, +n: U32, +total: U32, +eof: Bool) -> RK(ta, to, pos, n, Rr.hd_scan(r, Arr.AR.toArr(to), p, pos, n, total, eof)):
  match r:
    case (a, +flg):
      RA{Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e), {==}, {==}, {==}}

def hdok(ok: Bool, +ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +total: U32, +eof: Bool, +q: U32, at: Rr.At) -> RK(ta, to, pos, n, Rr.hd_ok(ok, Arr.AR.toArr(ta), Arr.AR.toArr(to), p, q, pos, n, total, eof, at)):
  match ok:
    case True{}:
      hdhc(ta, to, pos, Gzh.hcrc_at(Arr.AR.toArr(ta), p, q), Wg.QX(Array<U32> & Bool, Wg.mA, Gzh.hcrc_at(Arr.AR.toArr(ta), p, q), Arr.AR.toArr(ta), Wg.Q.hcrc_at(Arr.AR.toArr(ta), p, q)), p, n, total, eof, q, at)
    case False{}:
      hdscan(ta, to, pos, Words.byte_at(Arr.AR.toArr(ta), U32.add(p, 3)), Wg.QX(Array<U32> & U32, Wg.rA, Words.byte_at(Arr.AR.toArr(ta), U32.add(p, 3)), Arr.AR.toArr(ta), Wg.Q.byte(Arr.AR.toArr(ta), U32.add(p, 3))), p, n, total, eof)

def hdfits(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, r: Array<U32> & U32, +e: {Wg.rA(r) == Arr.AR.toArr(ta) : Array<U32>}, +p: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At) -> RK(ta, to, pos, n, Rr.hd_fits(r, Arr.AR.toArr(to), p, pos, n, total, eof, at)):
  match r:
    case (a, +q):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e) : RK(ta, to, pos, n, Rr.hd_ok(Bool.or(eof, Bool.and(U32.is_le(U32.add(q, 1024), n), U32.is_le(p, q))), _, Arr.AR.toArr(to), p, q, pos, n, total, eof, at))
      hdok(Bool.or(eof, Bool.and(U32.is_le(U32.add(q, 1024), n), U32.is_le(p, q))), ta, to, pos, p, n, total, eof, q, at)

def hdmagic(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, r: Array<U32> & Bool, +e: {Wg.mA(r) == Arr.AR.toArr(ta) : Array<U32>}, +p: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At) -> RK(ta, to, pos, n, Rr.hd_magic(r, Arr.AR.toArr(to), p, pos, n, total, eof, at)):
  match r:
    case (a, True{}):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e) : RK(ta, to, pos, n, Rr.hd_fits(Gzh.gz_body_at(_, p, n), Arr.AR.toArr(to), p, pos, n, total, eof, at))
      hdfits(ta, to, pos, Gzh.gz_body_at(Arr.AR.toArr(ta), p, n), Wg.QX(Array<U32> & U32, Wg.rA, Gzh.gz_body_at(Arr.AR.toArr(ta), p, n), Arr.AR.toArr(ta), Wg.Q.gz_body_at(Arr.AR.toArr(ta), p, n)), p, n, total, eof, at)
    case (a, False{}):
      RA{Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e), {==}, {==}, {==}}

def HDAT(end: Bool, room: Bool, +ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs) -> RK(ta, to, pos, n, Rr.hd_at(end, room, Arr.AR.toArr(ta), Arr.AR.toArr(to), p, pos, n, total, eof, at, ok)):
  match end, room:
    case True{}, k:
      RA{{==}, {==}, {==}, {==}}
    case False{}, True{}:
      hdmagic(ta, to, pos, Gzh.magic_at(Arr.AR.toArr(ta), p), Wg.QX(Array<U32> & Bool, Wg.mA, Gzh.magic_at(Arr.AR.toArr(ta), p), Arr.AR.toArr(ta), Wg.Q.magic_at(Arr.AR.toArr(ta), p)), p, n, total, eof, at)
    case False{}, False{}:
      RA{{==}, {==}, {==}, {==}}

# A member's end
# --------------

type MO<-ta: Arr.D.BT, -to: Arr.D.BT, -pos: U32, -p: U32, -n: U32, -crc: U32, -size: U32, -ks: List<&2, Lg1.Cr>, -ms: List<&2, C.Mk>, -g: C.Gw> is Data:
  M1{q: U32, e: Bool, hg: {g == C.Gw{W.Wz{D.Br{Arr.AR.toArr(ta), q, n, 0, 0}, Arr.AR.toArr(to), pos, C.mb_ph(e), False{}}, 3, U32.shln(q, 3n), e, Lg1.arrs(ks), Con{C.Mk{pos, crc, size}, ms}} : C.Gw}}
  M2{hg: {g == C.mb_no(Arr.AR.toArr(ta), p, n, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms) : C.Gw}}

def mbok(ok: Bool, +ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +crc: U32, +size: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +q: U32, +e: Bool) -> MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_ok(ok, Arr.AR.toArr(ta), p, q, n, e, crc, size, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms)>:
  match ok:
    case True{}:
      M1{q, e, {==}}
    case False{}:
      M2{{==}}

def mbrd(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +crc: U32, +size: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, r: Rr.Rd, h: RK(ta, to, pos, n, r), +stop: U32) -> MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_rd(r, p, stop, crc, size, Lg1.arrs(ks), ms)>:
  match r, h:
    case Rr.Rd{W.Wz{D.Br{a, +q, +n2, buf, cnt}, o, +pp, ph, last}, c, k, total, from, at, eof, st}, RA{+qa, +qo, +qp, +qn}:
      +e = U32.is_le(stop, U32.shln(U32.add(p, 8), 3n))
      %qa : MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_ok(C.in_data(at), _, p, q, n2, e, crc, size, o, pp, Lg1.arrs(ks), ms)>
      %qo : MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_ok(C.in_data(at), Arr.AR.toArr(ta), p, q, n2, e, crc, size, _, pp, Lg1.arrs(ks), ms)>
      %Equal.sym(U32, pp, pos, qp) : MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_ok(C.in_data(at), Arr.AR.toArr(ta), p, q, n2, e, crc, size, Arr.AR.toArr(to), _, Lg1.arrs(ks), ms)>
      %Equal.sym(U32, n2, n, qn) : MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_ok(C.in_data(at), Arr.AR.toArr(ta), p, q, _, e, crc, size, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms)>
      mbok(C.in_data(at), ta, to, pos, p, n, crc, size, ks, ms, q, e)

# Exported: the header read after a member that ends at byte p
def MBRD(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +crc: U32, +size: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +stop: U32) -> MO<ta, to, pos, p, n, crc, size, ks, ms, C.mb_rd(Rr.st_hdr(Rr.at_byte(Arr.AR.toArr(ta), U32.add(p, 8), n, Arr.AR.toArr(to), pos), 0, False{}, Rr.AHdr{}, Rr.RDone{}), p, stop, crc, size, Lg1.arrs(ks), ms)>:
  mbrd(ta, to, pos, p, n, crc, size, ks, ms, Rr.st_hdr(Rr.at_byte(Arr.AR.toArr(ta), U32.add(p, 8), n, Arr.AR.toArr(to), pos), 0, False{}, Rr.AHdr{}, Rr.RDone{}), HDAT(Bool.and(False{}, U32.is_eq(U32.add(p, 8), n)), Bool.or(False{}, Bool.and(U32.is_le(U32.add(U32.add(p, 8), 4), n), U32.is_le(U32.add(p, 8), U32.add(U32.add(p, 8), 4)))), ta, to, pos, U32.add(p, 8), n, 0, False{}, Rr.AHdr{}, Rr.RDone{}), stop)

type MC<-ta: Arr.D.BT, -to: Arr.D.BT, -pos: U32, -p: U32, -n: U32, -ks: List<&2, Lg1.Cr>, -ms: List<&2, C.Mk>, -g: C.Gw> is Data:
  MC{crc: U32, size: U32, m: MO<ta, to, pos, p, n, crc, size, ks, ms, g>}

def mbsize(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, r: Array<U32> & U32, +e: {Wg.rA(r) == Arr.AR.toArr(ta) : Array<U32>}, +crc: U32, +stop: U32) -> MC<ta, to, pos, p, n, ks, ms, C.mb_size(r, p, n, stop, crc, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms)>:
  match r:
    case (a, +size):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e) : MC<ta, to, pos, p, n, ks, ms, C.mb_rd(Rr.st_hdr(Rr.at_byte(_, U32.add(p, 8), n, Arr.AR.toArr(to), pos), 0, False{}, Rr.AHdr{}, Rr.RDone{}), p, stop, crc, size, Lg1.arrs(ks), ms)>
      MC{crc, size, MBRD(ta, to, pos, p, n, crc, size, ks, ms, stop)}

def mbcrc(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, r: Array<U32> & U32, +e: {Wg.rA(r) == Arr.AR.toArr(ta) : Array<U32>}, +stop: U32) -> MC<ta, to, pos, p, n, ks, ms, C.mb_crc(r, p, n, stop, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms)>:
  match r:
    case (a, +crc):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(ta), e) : MC<ta, to, pos, p, n, ks, ms, C.mb_size(Words.le32_at(_, U32.add(p, 4)), p, n, stop, crc, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms)>
      mbsize(ta, to, pos, p, n, ks, ms, Words.le32_at(Arr.AR.toArr(ta), U32.add(p, 4)), Wg.QX(Array<U32> & U32, Wg.rA, Words.le32_at(Arr.AR.toArr(ta), U32.add(p, 4)), Arr.AR.toArr(ta), Wg.Q.le32(Arr.AR.toArr(ta), U32.add(p, 4))), crc, stop)

# Exported: a member's end with any trailer
def MB(+ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +stop: U32) -> MC<ta, to, pos, p, n, ks, ms, C.mb_crc(Words.le32_at(Arr.AR.toArr(ta), p), p, n, stop, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms)>:
  mbcrc(ta, to, pos, p, n, ks, ms, Words.le32_at(Arr.AR.toArr(ta), p), Wg.QX(Array<U32> & U32, Wg.rA, Words.le32_at(Arr.AR.toArr(ta), p), Arr.AR.toArr(ta), Wg.Q.le32(Arr.AR.toArr(ta), p)), stop)

# Any step of a region
# --------------------

def imp(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      True{}

def imp.r(a: Bool) -> {imp(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def imp.t(a: Bool) -> {imp(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def IMP(a: Bool, +b: Bool, +h: {imp(a, b) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, ha)

# the state after: O1 a member's trailer noted, O2 nothing noted, O3 the
# chunk put aside
type GO<-ok: Bool, -to: Arr.D.BT, -pos: U32, -ks: List<&2, Lg1.Cr>, -ms: List<&2, C.Mk>, -g: C.Gw> is Data:
  O1{crc: U32, size: U32, ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, ph: Fg.Pd, last: Bool, act: U32, q: U32, done: Bool, hz: {Fg.pok(ph) == True{} : Bool}, hg: {g == C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, done, Lg1.arrs(ks), Con{C.Mk{pos, crc, size}, ms}} : C.Gw}}
  O2{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, ph: Fg.Pd, last: Bool, act: U32, q: U32, done: Bool, hz: {imp(ok, Fg.pok(ph)) == True{} : Bool}, hg: {g == C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, done, Lg1.arrs(ks), ms} : C.Gw}}
  O3{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, ph: Fg.Pd, last: Bool, act: U32, q: U32, done: Bool, t2: Arr.D.BT, p2: U32, bp2: U32, hg: {g == C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, t2, p2, ph, last}), act, q, done, Lg1.arrs(Con{Lg1.Cr{to, pos, bp2, ms}, ks}), []} : C.Gw}}

def omc(ok: Bool, +ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +p: U32, +n: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, -g: C.Gw, h: MC<ta, to, pos, p, n, ks, ms, g>) -> GO<ok, to, pos, ks, ms, g>:
  match h:
    case MC{+crc, +size, M1{+q, True{}, +hg}}:
      O1{crc, size, ta, q, n, 0, 0, Fg.QF{Fg.QH{}}, False{}, 3, U32.shln(q, 3n), True{}, {==}, hg}
    case MC{+crc, +size, M1{+q, False{}, +hg}}:
      O1{crc, size, ta, q, n, 0, 0, Fg.QH{}, False{}, 3, U32.shln(q, 3n), False{}, {==}, hg}
    case MC{+crc, +size, M2{+hg}}:
      O2{ta, p, n, 0, 0, Fg.QE{}, True{}, 0, U32.shln(p, 3n), True{}, imp.t(ok), hg}

# the region as it is, what it wants act
def okeep(+ok: Bool, +to: Arr.D.BT, +pos: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, -a: Array<U32>, ha: Tb.TA<Tb.K0{}, a>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +ph: Fg.Pd, +last: Bool, +act: U32, +q: U32, +done: Bool, +hz: {imp(ok, Fg.pok(ph)) == True{} : Bool}) -> GO<ok, to, pos, ks, ms, C.Gw{W.Wz{D.Br{a, bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, act, q, done, Lg1.arrs(ks), ms}>:
  match ha:
    case Tb.TA{+ta, +qa, +h0}:
      %qa : GO<ok, to, pos, ks, ms, C.Gw{W.Wz{D.Br{_, bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, act, q, done, Lg1.arrs(ks), ms}>
      O2{ta, bp, n, buf, cnt, ph, last, act, q, done, hz, {==}}

# the chunk put aside for the fresh one o2
def oput1(+ok: Bool, +to: Arr.D.BT, +pos: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, -a: Array<U32>, ha: Tb.TA<Tb.K0{}, a>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +ph: Fg.Pd, +last: Bool, +q: U32, -o2: Array<U32>, h2: Tb.TA<Tb.K0{}, o2>) -> GO<ok, to, pos, ks, ms, C.sl_put(C.Cpy{Arr.AR.toArr(to), o2}, D.Br{a, bp, n, buf, cnt}, pos, Fg.phd(ph), last, U32.shrn(q, 3n), 1, q, False{}, Lg1.arrs(ks), ms)>:
  match ha, h2:
    case Tb.TA{+ta, +qa, +h0}, Tb.TA{+t2, +q2, +h3}:
      %qa : GO<ok, to, pos, ks, ms, C.sl_put(C.Cpy{Arr.AR.toArr(to), o2}, D.Br{_, bp, n, buf, cnt}, pos, Fg.phd(ph), last, U32.shrn(q, 3n), 1, q, False{}, Lg1.arrs(ks), ms)>
      %q2 : GO<ok, to, pos, ks, ms, C.sl_put(C.Cpy{Arr.AR.toArr(to), _}, D.Br{Arr.AR.toArr(ta), bp, n, buf, cnt}, pos, Fg.phd(ph), last, U32.shrn(q, 3n), 1, q, False{}, Lg1.arrs(ks), ms)>
      O3{ta, bp, n, buf, cnt, ph, last, 1, q, False{}, t2, C.hist(), U32.shrn(q, 3n), {==}}

def oput(+ok: Bool, +to: Arr.D.BT, +pos: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +w: Fg.Pd, +last: Bool, +q: U32, +l: Nat, +e0: Nat) -> GO<ok, to, pos, ks, ms, C.gr_go0((Fg.phd(w), 1), D.Br{a, bp, n, buf, cnt}, Arr.AR.toArr(to), pos, last, q, Lg1.arrs(ks), ms, l, e0)>:
  oput1(ok, to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, w, last, q, Ml.mk_arr(l, e0), Tb.ANY(Ml.mk_arr(l, e0)))

# a block boundary at its stop
def ohead(more: Bool, +ok: Bool, +to: Arr.D.BT, +pos: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +last: Bool, +q: U32, +l: Nat, +e0: Nat) -> GO<ok, to, pos, ks, ms, C.gr_go0(C.gr_hd(more), D.Br{a, bp, n, buf, cnt}, Arr.AR.toArr(to), pos, last, q, Lg1.arrs(ks), ms, l, e0)>:
  match more:
    case True{}:
      okeep(ok, to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QH{}, last, 2, q, False{}, imp.t(ok))
    case False{}:
      okeep(ok, to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QF{Fg.QH{}}, last, 0, q, True{}, imp.t(ok))

# a phase other than the end's
def ogo(ph: Fg.Pd, +to: Arr.D.BT, +pos: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, a: Array<U32>, +more: Bool, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +last: Bool, +q: U32, +l: Nat, +e0: Nat) -> GO<Fg.pok(ph), to, pos, ks, ms, C.gr_go0(C.gr_ph(Fg.phd(ph), more), D.Br{a, bp, n, buf, cnt}, Arr.AR.toArr(to), pos, last, q, Lg1.arrs(ks), ms, l, e0)>:
  match ph:
    case Fg.QH{}:
      okeep(Fg.pok(Fg.QH{}), to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QH{}, last, 0, q, True{}, imp.r(Fg.pok(Fg.QH{})))
    case Fg.QU{+t1, +t2, +t3, +t4, +t5, +t6}:
      okeep(Fg.pok(Fg.QU{t1, t2, t3, t4, t5, t6}), to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QU{t1, t2, t3, t4, t5, t6}, last, 0, q, True{}, imp.r(Fg.pok(Fg.QU{t1, t2, t3, t4, t5, t6})))
    case Fg.QS{+left}:
      okeep(Fg.pok(Fg.QS{left}), to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QS{left}, last, 0, q, True{}, imp.r(Fg.pok(Fg.QS{left})))
    case Fg.QE{}:
      okeep(Fg.pok(Fg.QE{}), to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QE{}, last, 0, q, True{}, imp.r(Fg.pok(Fg.QE{})))
    case Fg.QF{Fg.QH{}}:
      ohead(more, True{}, to, pos, ks, ms, a, bp, n, buf, cnt, last, q, l, e0)
    case Fg.QF{Fg.QU{+t1, +t2, +t3, +t4, +t5, +t6}}:
      oput(Fg.pok(Fg.QU{t1, t2, t3, t4, t5, t6}), to, pos, ks, ms, a, bp, n, buf, cnt, Fg.QU{t1, t2, t3, t4, t5, t6}, last, q, l, e0)
    case Fg.QF{Fg.QS{+left}}:
      oput(Fg.pok(Fg.QS{left}), to, pos, ks, ms, a, bp, n, buf, cnt, Fg.QS{left}, last, q, l, e0)
    case Fg.QF{Fg.QE{}}:
      oput(Fg.pok(Fg.QE{}), to, pos, ks, ms, a, bp, n, buf, cnt, Fg.QE{}, last, q, l, e0)
    case Fg.QF{Fg.QF{+w}}:
      oput(Fg.pok(Fg.QF{w}), to, pos, ks, ms, a, bp, n, buf, cnt, Fg.QF{w}, last, q, l, e0)
    case Fg.QF{Fg.QI{+w}}:
      oput(Fg.pok(Fg.QI{w}), to, pos, ks, ms, a, bp, n, buf, cnt, Fg.QI{w}, last, q, l, e0)
    case Fg.QI{+w}:
      okeep(Fg.pok(Fg.QI{w}), to, pos, ks, ms, a, Tb.ANY(a), bp, n, buf, cnt, Fg.QI{w}, last, 0, q, True{}, imp.r(Fg.pok(Fg.QI{w})))

def obits(ph: Fg.Pd, +to: Arr.D.BT, +pos: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, r: Array<U32> & U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +last: Bool, +q: U32, +l: Nat, +e0: Nat) -> GO<Fg.pok(ph), to, pos, ks, ms, C.gr_bits(r, bp, n, buf, cnt, Arr.AR.toArr(to), pos, Fg.phd(ph), last, q, Lg1.arrs(ks), ms, l, e0)>:
  match r:
    case (a, +v):
      ogo(ph, to, pos, ks, ms, a, U32.is_ne(U32.and(v, 7), 4), bp, n, buf, cnt, last, q, l, e0)

# Exported: gr_of from any state
def GRO(ph: Fg.Pd, +ta: Arr.D.BT, +to: Arr.D.BT, +pos: U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +last: Bool, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +stop: U32, +l: Nat, +e0: Nat) -> GO<Fg.pok(ph), to, pos, ks, ms, C.gr_of(Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), stop, Lg1.arrs(ks), ms, l, e0)>:
  match ph:
    case Fg.QH{}:
      obits(Fg.QH{}, to, pos, ks, ms, F.bits32(Arr.AR.toArr(ta), U32.sub(U32.shln(bp, 3n), cnt)), bp, n, buf, cnt, last, U32.sub(U32.shln(bp, 3n), cnt), l, e0)
    case Fg.QU{+t1, +t2, +t3, +t4, +t5, +t6}:
      obits(Fg.QU{t1, t2, t3, t4, t5, t6}, to, pos, ks, ms, F.bits32(Arr.AR.toArr(ta), U32.sub(U32.shln(bp, 3n), cnt)), bp, n, buf, cnt, last, U32.sub(U32.shln(bp, 3n), cnt), l, e0)
    case Fg.QS{+left}:
      obits(Fg.QS{left}, to, pos, ks, ms, F.bits32(Arr.AR.toArr(ta), U32.sub(U32.shln(bp, 3n), cnt)), bp, n, buf, cnt, last, U32.sub(U32.shln(bp, 3n), cnt), l, e0)
    case Fg.QE{}:
      +p = U32.sub(bp, U32.shrn(cnt, 3n))
      omc(True{}, ta, to, pos, p, n, ks, ms, C.mb_crc(Words.le32_at(Arr.AR.toArr(ta), p), p, n, stop, Arr.AR.toArr(to), pos, Lg1.arrs(ks), ms), MB(ta, to, pos, p, n, ks, ms, stop))
    case Fg.QF{+w}:
      obits(Fg.QF{w}, to, pos, ks, ms, F.bits32(Arr.AR.toArr(ta), U32.sub(U32.shln(bp, 3n), cnt)), bp, n, buf, cnt, last, U32.sub(U32.shln(bp, 3n), cnt), l, e0)
    case Fg.QI{+w}:
      obits(Fg.QI{w}, to, pos, ks, ms, F.bits32(Arr.AR.toArr(ta), U32.sub(U32.shln(bp, 3n), cnt)), bp, n, buf, cnt, last, U32.sub(U32.shln(bp, 3n), cnt), l, e0)
