# A region's jobs, counted (PAR-PLAN.md 10, the rest's item 2: H1 of the
# job count). seg_gr starts with room CMAX = 4; gr_of adds a chunk exactly
# when its act is 1 (sl_put), and seg_gr then takes one off the room and
# stops when none is left. So the region spec_go finds has at most 5
# chunks (SPC; VSC for a view of lrg), whatever the input: no semantics
# of the decoder is used, only the shape of chain.bend's functions. And
# ja_step adds one job per chunk of the region it takes and one for its
# end, none when it does not take it (JST.v), so a region of ljr1 adds at
# most 6 jobs (RJ6). Each f.v runs f once and says what is known of its
# value (lbad's VP, copied here), so that the value is made once: the
# checker counts a runtime value's uses in live and copyable positions.
import Base
import ../../../byte-words/words.bend as Words
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/reader.bend as Rr
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../seg.bend as SG
import ../seg.bend as P
import ../find.bend as F
import ../mark.bend as Ml
import ../resw.bend as Rw
import ../chain.bend as C
import ./lja.bend as Lj
import ./lhit1.bend as Lh1
import ./ljr1.bend as Ljr
import ./lrg.bend as Lrg
import ./lhn1.bend as Hn

# A value with what is known of it (lbad's VP)
# --------------------------------------------

def VP(-T: Type, -Q: T -> Data, -x: T) -> Type:
  Sigma<&1, &1, T, v => {v == x : T} & Q(v)>

def RET(-T: Type, -Q: T -> Data, x: T, h: Q(x)) -> VP(T, Q, x):
  (x, ({==}, h))

def bnd(-T: Type, -U: Type, -Q: U -> Data, -g: T -> U, -x: T, -v: T, +e: {v == x : T}, r: VP(U, Q, g(v))) -> VP(U, Q, g(x)):
  match r:
    case (w, k):
      match k:
        case (+kw, hq):
          (w, (Equal.trans(U, w, g(v), g(x), kw, Equal.cong(T, U, g, v, x, e)), hq))

def BIND(-T: Type, -U: Type, -Pr: T -> Data, -Q: U -> Data, -g: T -> U, -x: T, r: VP(T, Pr, x), q: @v: T -> Pr(v) -> VP(U, Q, g(v))) -> VP(U, Q, g(x)):
  match r:
    case (v, k):
      match k:
        case (+e, hp):
          bnd(T, U, Q, g, x, v, e, q(v, hp))

def vq(-T: Type, -Q: T -> Data, -x: T, -v: T, +e: {v == x : T}, h: Q(v)) -> Q(x):
  %e : Q(_)
  h

def SAY(-T: Type, -Q: T -> Data, -x: T, r: VP(T, Q, x)) -> Q(x):
  match r:
    case (v, k):
      match k:
        case (+e, h):
          vq(T, Q, x, v, e, h)

# what x is, used: the goal over the value made
def USE(-T: Type, -Q: T -> Data, -G: T -> Data, -x: T, r: VP(T, Q, x), f: @v: T -> Q(v) -> G(v)) -> G(x):
  match r:
    case (v, k):
      match k:
        case (+e, h):
          %e : G(_)
          f(v, h)

# Counts
# ------

def b1(+b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# Exported: the number of chunks
def lc(cs: List<&1, C.Ck>) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{c, t}:
      1n+lc(t)

# a segment's chunks and whether its act is 1
def gl(g: C.Gw) -> Nat:
  match g:
    case C.Gw{x, act, q, done, cs, ms}:
      lc(cs)

def ga(g: C.Gw) -> Bool:
  match g:
    case C.Gw{x, +act, q, done, cs, ms}:
      U32.is_eq(act, 1)

# gr_of's result: at most L chunks, one more when its act is 1
type GK<-g: C.Gw, -L: Nat> is Data:
  GK{C: Nat, A: Bool, hc: {gl(g) == C : Nat}, ha: {ga(g) == A : Bool}, hb: {Nat.is_lt(C, 1n+Nat.add(b1(A), L)) == True{} : Bool}}

# seg_gr's invariant: chunks and room R together at most 4, one more when
# act is 1
type GJ<-g: C.Gw, -R: Nat> is Data:
  GJ{C: Nat, A: Bool, hc: {gl(g) == C : Nat}, ha: {ga(g) == A : Bool}, hb: {Nat.is_lt(Nat.add(C, R), 1n+Nat.add(b1(A), 4n)) == True{} : Bool}}

# Exported: the chunks of a region's end
def geL(g: C.Ge) -> Nat:
  match g:
    case C.Ge{x, cs, ms}:
      lc(cs)

# Exported: the chunks of a region taken
def xc(x: C.Xs) -> Nat:
  match x:
    case C.Xs{y, t, cs, ms}:
      lc(cs)

# Exported: the chunks of a region found (0 for none)
def sxc(s: C.Sx) -> Nat:
  match s:
    case C.SNone{v}:
      0n
    case C.SOn{+stop}:
      0n
    case C.SGot{v, x, +key}:
      xc(x)

def pl(r: List<&1, C.Ck> & Bool) -> Nat:
  match r:
    case (cs, +ok):
      lc(cs)

# Numbers
# -------

def GK0(+L: Nat, +b: Bool) -> {Nat.is_lt(L, 1n+Nat.add(b1(b), L)) == True{} : Bool}:
  match b:
    case True{}:
      Nt.lt.succ(L, 1n+L, Nt.lt.self(L))
    case False{}:
      Nt.lt.self(L)

def GK1(+L: Nat, +b: Bool, +h: {b == True{} : Bool}) -> {Nat.is_lt(1n+L, 1n+Nat.add(b1(b), L)) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) : {Nat.is_lt(1n+L, 1n+Nat.add(b1(_), L)) == True{} : Bool}
  Nt.lt.self(L)

def LT6(+L: Nat, +b: Bool, +h: {Nat.is_lt(L, 1n+Nat.add(b1(b), 4n)) == True{} : Bool}) -> {Nat.is_lt(L, 6n) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Nt.lt.succ(L, 5n, h)

def END(+L: Nat, +Rn: Nat, +b: Bool, +h: {Nat.is_lt(Nat.add(L, Rn), 1n+Nat.add(b1(b), 4n)) == True{} : Bool}) -> {Nat.is_lt(L, 6n) == True{} : Bool}:
  LT6(L, b, Arr.V.Lt.mono(L, Rn, 1n+Nat.add(b1(b), 4n), h))

def SUB0(r: Nat) -> {Nat.sub(r, 0n) == r : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+p:
      {==}

def ADS(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  Arr.C4.Nat.add_succ(a, b)

# one off the room
def AR1(+L: Nat, Rn: Nat, +h1: {Nat.is_lt(Nat.add(L, Rn), 6n) == True{} : Bool}, +h2: {Nat.is_lt(0n, Rn) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, Nat.sub(Rn, 1n)), 5n) == True{} : Bool}:
  match Rn:
    case 0n:
      Nt.clash.ft({Nat.is_lt(Nat.add(L, Nat.sub(0n, 1n)), 5n) == True{} : Bool}, h2)
    case 1n+(+r):
      %Equal.sym(Nat, Nat.sub(r, 0n), r, SUB0(r)) : {Nat.is_lt(Nat.add(L, _), 5n) == True{} : Bool}
      %ADS(L, r) : {Nat.is_lt(_, 6n) == True{} : Bool}
      h1

# Exported: the room left after a step, with the chunks: at most 4
def SS(+a: Bool, +L: Nat, +room: U32, +hI: {Nat.is_lt(Nat.add(L, U32.to_nat(room)), 1n+Nat.add(b1(a), 4n)) == True{} : Bool}, +hF: {Nat.is_lt(0n, U32.to_nat(room)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(L, U32.to_nat((room - D.pick(a, 1, 0) : U32))), 5n) == True{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Nat, U32.to_nat((room - 1 : U32)), Nat.sub(U32.to_nat(room), 1n), Arr.BP.U.sub(room, 1, Nt.lt.nsucc(0n, U32.to_nat(room), hF))) : {Nat.is_lt(Nat.add(L, _), 5n) == True{} : Bool}
      AR1(L, U32.to_nat(room), hI, hF)
    case False{}:
      %Equal.sym(Nat, U32.to_nat((room - 0 : U32)), Nat.sub(U32.to_nat(room), 0n), Arr.BP.U.sub(room, 0, Nt.lt0(U32.to_nat(room)))) : {Nat.is_lt(Nat.add(L, _), 5n) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(U32.to_nat(room), 0n), U32.to_nat(room), SUB0(U32.to_nat(room))) : {Nat.is_lt(Nat.add(L, _), 5n) == True{} : Bool}
      hI

def AR2(+L2: Nat, +L: Nat, +Mn: Nat, +b: Bool, +h1: {Nat.is_lt(L2, 1n+Nat.add(b1(b), L)) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(L, Mn), 5n) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(L2, Mn), 1n+Nat.add(b1(b), 4n)) == True{} : Bool}:
  +B = b1(b)
  +s1 = Nt.add.le.l(L2, Nat.add(B, L), Mn, h1)
  +s2 = Nt.le.rwb(Nat.add(L2, Mn), Nat.add(Nat.add(B, L), Mn), Nat.add(B, Nat.add(L, Mn)), Arr.C4.Nat.add_assoc(B, L, Mn), s1)
  +s3 = Nt.add.le.r(B, Nat.add(L, Mn), 4n, h2)
  Nt.le.trans(Nat.add(L2, Mn), Nat.add(B, Nat.add(L, Mn)), Nat.add(B, 4n), s2, s3)

# Exported: a step's segment keeps seg_gr's invariant
def STEPI(-g: C.Gw, +L: Nat, +Mn: Nat, h: GK<g, L>, +hP: {Nat.is_lt(Nat.add(L, Mn), 5n) == True{} : Bool}) -> GJ<g, Mn>:
  match h:
    case GK{+C2, +A2, +hc, +ha, +hb}:
      GJ{C2, A2, hc, ha, AR2(C2, L, Mn, A2, hb, hP)}

def RWA(+C2: Nat, +R: Nat, +a: Bool, +A: Bool, +ha: {a == A : Bool}, +hb: {Nat.is_lt(Nat.add(C2, R), 1n+Nat.add(b1(A), 4n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(C2, R), 1n+Nat.add(b1(a), 4n)) == True{} : Bool}:
  %Equal.sym(Bool, a, A, ha) : {Nat.is_lt(Nat.add(C2, R), 1n+Nat.add(b1(_), 4n)) == True{} : Bool}
  hb

def E6(-cs: List<&1, C.Ck>, +C2: Nat, +hc: {lc(cs) == C2 : Nat}, +h: {Nat.is_lt(C2, 6n) == True{} : Bool}) -> {Nat.is_lt(lc(cs), 6n) == True{} : Bool}:
  %Equal.sym(Nat, lc(cs), C2, hc) : {Nat.is_lt(_, 6n) == True{} : Bool}
  h

def ORT(+b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def NZ.k(+m: U32, k: Nat, +hk: {U32.to_nat(m) == k : Nat}) -> {Bool.or(U32.is_eq(m, 0), Nat.is_lt(0n, U32.to_nat(m))) == True{} : Bool}:
  match k:
    case 0n:
      %Nt.uinj(0, m, Equal.trans(Nat, U32.to_nat(0), 0n, U32.to_nat(m), Arr.BP.U.zero(), Equal.sym(Nat, U32.to_nat(m), 0n, hk))) : {Bool.or(U32.is_eq(_, 0), Nat.is_lt(0n, U32.to_nat(_))) == True{} : Bool}
      {==}
    case 1n+(+j):
      %Equal.sym(Nat, U32.to_nat(m), 1n+j, hk) : {Bool.or(U32.is_eq(m, 0), Nat.is_lt(0n, _)) == True{} : Bool}
      ORT(U32.is_eq(m, 0))

# Exported: a word is 0 or more than 0
def NZ(+m: U32) -> {Bool.or(U32.is_eq(m, 0), Nat.is_lt(0n, U32.to_nat(m))) == True{} : Bool}:
  NZ.k(m, U32.to_nat(m), {==})

# gr_of: at most one chunk more, and only when its act is 1
# ---------------------------------------------------------

def C_sl_put.v(c: C.Cpy, br: D.Br, +pos: U32, ph: W.Ph, +last: Bool, +bp: U32, +act: U32, +q: U32, +done: Bool, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +L: Nat, +hL: {lc(cs) == L : Nat}, +h: {U32.is_eq(act, 1) == True{} : Bool})
    -> VP(C.Gw, g => GK<g, L>, C.sl_put(c, br, pos, ph, last, bp, act, q, done, cs, ms)):
  match c:
    case C.Cpy{src, dst}:
      RET(C.Gw, g => GK<g, L>, C.Gw{W.Wz{br, dst, C.hist(), ph, last}, act, q, done, Con{C.Ck{src, Rw.blank(), pos, bp, ms}, cs}, []},
        GK{1n+L, U32.is_eq(act, 1), Equal.cong(Nat, Nat, v => 1n+v, lc(cs), L, hL), {==}, GK1(L, U32.is_eq(act, 1), h)})

def C_gr_go.v(full: Bool, ph: W.Ph, +act: U32, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +q: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +L: Nat, +hL: {lc(cs) == L : Nat}, +hf: {U32.is_eq(act, 1) == full : Bool})
    -> VP(C.Gw, g => GK<g, L>, C.gr_go(full, ph, act, br, o, pos, last, q, cs, ms, l, e)):
  match full:
    case True{}:
      C_sl_put.v(C.Cpy{o, Ml.mk_arr(l, e)}, br, pos, ph, last, (q >> 3n : U32), act, q, False{}, cs, ms, L, hL, hf)
    case False{}:
      RET(C.Gw, g => GK<g, L>, C.Gw{W.Wz{br, o, pos, ph, last}, act, q, U32.is_eq(act, 0), cs, ms}, GK{L, U32.is_eq(act, 1), hL, {==}, GK0(L, U32.is_eq(act, 1))})

def C_gr_go0.v(r: W.Ph & U32, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +q: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.gr_go0(r, br, o, pos, last, q, cs, ms, l, e)):
  match r:
    case (ph, +act):
      C_gr_go.v(U32.is_eq(act, 1), ph, act, br, o, pos, last, q, cs, ms, l, e, L, hL, {==})

def C_gr_bits.v(r: Array<U32> & U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +q: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.gr_bits(r, bp, n, buf, cnt, o, pos, ph, last, q, cs, ms, l, e)):
  match r:
    case (a, +v):
      C_gr_go0.v(C.gr_ph(ph, U32.is_ne((v .&. 7 : U32), 4)), D.Br{a, bp, n, buf, cnt}, o, pos, last, q, cs, ms, l, e, L, hL)

def C_mb_no.v(a: Array<U32>, +e: U32, +n: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.mb_no(a, e, n, o, pos, cs, ms)):
  RET(C.Gw, g => GK<g, L>, C.Gw{W.Wz{D.Br{a, e, n, 0, 0}, o, pos, W.PEnd{}, True{}}, 0, (e << 3n : U32), True{}, cs, ms}, GK{L, U32.is_eq(0, 1), hL, {==}, GK0(L, U32.is_eq(0, 1))})

def C_mb_ok.v(ok: Bool, a: Array<U32>, +e: U32, +q: U32, +n: U32, +end: Bool, +crc: U32, +size: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.mb_ok(ok, a, e, q, n, end, crc, size, o, pos, cs, ms)):
  match ok:
    case True{}:
      RET(C.Gw, g => GK<g, L>, C.Gw{W.Wz{D.Br{a, q, n, 0, 0}, o, pos, C.mb_ph(end), False{}}, 3, (q << 3n : U32), end, cs, Con{C.Mk{pos, crc, size}, ms}}, GK{L, U32.is_eq(3, 1), hL, {==}, GK0(L, U32.is_eq(3, 1))})
    case False{}:
      C_mb_no.v(a, e, n, o, pos, cs, ms, L, hL)

def C_mb_rd.v(r: Rr.Rd, +e: U32, +stop: U32, +crc: U32, +size: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.mb_rd(r, e, stop, crc, size, cs, ms)):
  match r:
    case Rr.Rd{W.Wz{D.Br{a, +q, +n, +buf, +cnt}, o, +pos, ph, +last}, +c, +k, +total, +from, at, +eof, st}:
      C_mb_ok.v(C.in_data(at), a, e, q, n, U32.is_le(stop, ((e + 8) << 3n : U32)), crc, size, o, pos, cs, ms, L, hL)

def C_mb_size.v(r: Array<U32> & U32, +e: U32, +n: U32, +stop: U32, +crc: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.mb_size(r, e, n, stop, crc, o, pos, cs, ms)):
  match r:
    case (a, +size):
      C_mb_rd.v(Rr.st_hdr(Rr.at_byte(a, (e + 8 : U32), n, o, pos), 0, False{}, Rr.AHdr{}, Rr.RDone{}), e, stop, crc, size, cs, ms, L, hL)

def C_mb_crc.v(r: Array<U32> & U32, +e: U32, +n: U32, +stop: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.mb_crc(r, e, n, stop, o, pos, cs, ms)):
  match r:
    case (a, +crc):
      C_mb_size.v(Words.le32_at(a, (e + 4 : U32)), e, n, stop, crc, o, pos, cs, ms, L, hL)

def C_gr_at.v(r: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +stop: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.gr_at(r, br, o, pos, last, stop, cs, ms, l, e)):
  match r:
    case (ph, end):
      match end, br:
        case True{}, D.Br{a, +bp, +n, +buf, +cnt}:
          +p = (bp - (cnt >> 3n) : U32)
          C_mb_crc.v(Words.le32_at(a, p), p, n, stop, o, pos, cs, ms, L, hL)
        case False{}, D.Br{a, +bp, +n, +buf, +cnt}:
          +q = ((bp << 3n) - cnt : U32)
          C_gr_bits.v(F.bits32(a, q), bp, n, buf, cnt, o, pos, ph, last, q, cs, ms, l, e, L, hL)

# Exported: gr_of adds at most one chunk, and only when its act is 1
def C_gr_of.v(x: W.Wz, +stop: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Gw, g => GK<g, L>, C.gr_of(x, stop, cs, ms, l, e)):
  match x:
    case W.Wz{br, o, +pos, ph, +last}:
      C_gr_at.v(C.is_end(ph), br, o, pos, last, stop, cs, ms, l, e, L, hL)

# seg_gr
# ------

# Exported: seg_gr ends with at most 5 chunks from a segment with its
# invariant (hI) and room left unless full (hF)
def SEG.v(f: Nat, +n: U32, x: C.Gw, +stop: U32, +room: U32, full: Bool, +l: Nat, +e: Nat, hI: GJ<x, U32.to_nat(room)>, +hF: {Bool.or(full, Nat.is_lt(0n, U32.to_nat(room))) == True{} : Bool})
    -> VP(C.Ge, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, C.seg_gr(f, n, x, stop, room, full, l, e)):
  match f, x:
    case 0n, C.Gw{x0, +act, +q, done, cs, +ms}:
      match hI:
        case GJ{+C2, +A, +hc, +ha, +hb}:
          RET(C.Ge, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, C.Ge{x0, cs, ms}, E6(cs, C2, hc, END(C2, U32.to_nat(room), A, hb)))
    case 1n+(+p), C.Gw{x0, +act, +q, done, cs, +ms}:
      match done, full:
        case True{}, +fl:
          match hI:
            case GJ{+C2, +A, +hc, +ha, +hb}:
              RET(C.Ge, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, C.Ge{x0, cs, ms}, E6(cs, C2, hc, END(C2, U32.to_nat(room), A, hb)))
        case False{}, True{}:
          match hI:
            case GJ{+C2, +A, +hc, +ha, +hb}:
              RET(C.Ge, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, C.Ge{x0, cs, ms}, E6(cs, C2, hc, END(C2, U32.to_nat(room), A, hb)))
        case False{}, False{}:
          match hI:
            case GJ{+C2, +A, +hc, +ha, +hb}:
              +s = D.pick(U32.is_eq(act, 2), (q + 1 : U32), stop)
              +m = (room - D.pick(U32.is_eq(act, 1), 1, 0) : U32)
              BIND(C.Gw, C.Ge, g => GK<g, C2>, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, g => C.seg_gr(p, n, g, stop, m, U32.is_eq(m, 0), l, e), C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), x0, C.pl_lim(e), False{}, s), stop, cs, ms, l, e),
                C_gr_of.v(P.seg(Rr.fuel(n, C.pl_lim(e)), x0, C.pl_lim(e), False{}, s), stop, cs, ms, l, e, C2, hc),
                g => k => SEG.v(p, n, g, stop, m, U32.is_eq(m, 0), l, e, STEPI(g, C2, U32.to_nat(m), k, SS(U32.is_eq(act, 1), C2, room, RWA(C2, U32.to_nat(room), U32.is_eq(act, 1), A, ha, hb), hF)), NZ(m)))

# The region found
# ----------------

def FCN.v(r: List<&1, C.Ck> & Bool, o: Array<U32>, t: Array<U32>, +pos: U32, +bp: U32, +ms: List<&2, C.Mk>, +lim: U32, -rest: List<&1, C.Ck>, +k: {pl(r) == lc(rest) : Nat})
    -> VP(List<&1, C.Ck> & Bool, u => {pl(u) == 1n+lc(rest) : Nat}, C.fit_con(r, o, t, pos, bp, ms, lim)):
  match r:
    case (cs1, +ok):
      RET(List<&1, C.Ck> & Bool, u => {pl(u) == 1n+lc(rest) : Nat}, (Con{C.Ck{o, t, pos, bp, ms}, cs1}, Bool.and(U32.is_le(pos, lim), ok)), Equal.cong(Nat, Nat, v => 1n+v, lc(cs1), lc(rest), k))

# Exported: fit_cs keeps the chunks
def FCS.v(cs: List<&1, C.Ck>, +lim: U32) -> VP(List<&1, C.Ck> & Bool, u => {pl(u) == lc(cs) : Nat}, C.fit_cs(cs, lim)):
  match cs:
    case Nil{}:
      RET(List<&1, C.Ck> & Bool, u => {pl(u) == 0n : Nat}, ([], True{}), {==})
    case Con{C.Ck{o, t, +pos, +bp, +ms}, rest}:
      BIND(List<&1, C.Ck> & Bool, List<&1, C.Ck> & Bool, u => {pl(u) == lc(rest) : Nat}, u => {pl(u) == 1n+lc(rest) : Nat}, u => C.fit_con(u, o, t, pos, bp, ms, lim), C.fit_cs(rest, lim), FCS.v(rest, lim),
        u => k => FCN.v(u, o, t, pos, bp, ms, lim, rest, k))

def SXI(b: Bool, -v: C.Vw, -y: W.Wz, -t: Array<U32>, -cs1: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +key: U32, -cs: List<&1, C.Ck>, +hp: {lc(cs1) == lc(cs) : Nat}, +h6: {Nat.is_lt(lc(cs), 6n) == True{} : Bool})
    -> {Nat.is_lt(sxc(C.sx_if(b, v, C.Xs{y, t, cs1, ms}, key)), 6n) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, lc(cs1), lc(cs), hp) : {Nat.is_lt(_, 6n) == True{} : Bool}
      h6
    case False{}:
      {==}

def SXF(u: List<&1, C.Ck> & Bool, -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, -t: Array<U32>, +ms: List<&2, C.Mk>, -v: C.Vw, +key: U32, +lim: U32, -cs: List<&1, C.Ck>, +hp: {pl(u) == lc(cs) : Nat}, +h6: {Nat.is_lt(lc(cs), 6n) == True{} : Bool})
    -> {Nat.is_lt(sxc(C.sx_fit(u, br, o, pos, ph, last, t, ms, v, key, lim)), 6n) == True{} : Bool}:
  match u:
    case (cs1, +ok):
      SXI(Bool.and(U32.is_le(pos, lim), ok), v, W.Wz{br, o, pos, ph, last}, t, cs1, ms, key, cs, hp, h6)

def FCX(-cs: List<&1, C.Ck>, +lim: U32, r: VP(List<&1, C.Ck> & Bool, u => {pl(u) == lc(cs) : Nat}, C.fit_cs(cs, lim)), -br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, -t: Array<U32>, +ms: List<&2, C.Mk>, -v: C.Vw, +key: U32, +h6: {Nat.is_lt(lc(cs), 6n) == True{} : Bool})
    -> {Nat.is_lt(sxc(C.sx_fit(C.fit_cs(cs, lim), br, o, pos, ph, last, t, ms, v, key, lim)), 6n) == True{} : Bool}:
  USE(List<&1, C.Ck> & Bool, u => {pl(u) == lc(cs) : Nat}, w => {Nat.is_lt(sxc(C.sx_fit(w, br, o, pos, ph, last, t, ms, v, key, lim)), 6n) == True{} : Bool}, C.fit_cs(cs, lim), r,
    u => hp => SXF(u, br, o, pos, ph, last, t, ms, v, key, lim, cs, hp, h6))

# Exported: a region's end of at most 5 chunks gives a region of at most 5
def SXU(y: C.Ge, +n: U32, +inb: U32, +eof: Bool, +stop: U32, +key: U32, +lim: U32, +h: {Nat.is_lt(geL(y), 6n) == True{} : Bool})
    -> {Nat.is_lt(sxc(C.sx_of(C.unview(y), n, inb, eof, stop, key, lim)), 6n) == True{} : Bool}:
  match y:
    case C.Ge{W.Wz{D.Br{a, +bp, +nn, +buf, +cnt}, o, +pos, ph, +last}, cs, +ms}:
      FCX(cs, lim, FCS.v(cs, lim), D.Br{Array.new(U32, 0n, 0), bp, nn, buf, cnt}, o, pos, ph, last, Rw.blank(), ms, C.Vw{a, n, inb, eof, stop}, key, h)

def XS6(-Y: C.Ge, r: VP(C.Ge, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, Y), +n: U32, +inb: U32, +eof: Bool, +stop: U32, +key: U32, +lim: U32)
    -> {Nat.is_lt(sxc(C.sx_of(C.unview(Y), n, inb, eof, stop, key, lim)), 6n) == True{} : Bool}:
  USE(C.Ge, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, w => {Nat.is_lt(sxc(C.sx_of(C.unview(w), n, inb, eof, stop, key, lim)), 6n) == True{} : Bool}, Y, r,
    y => h => SXU(y, n, inb, eof, stop, key, lim, h))

# the first segment holds seg_gr's invariant at room CMAX
def G0.v(a: Array<U32>, +k: U32, +n: U32, +stop: U32, +l: Nat, +e: Nat)
    -> VP(C.Gw, g => GJ<g, U32.to_nat(C.CMAX())>, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e)):
  BIND(C.Gw, C.Gw, g => GK<g, 0n>, g => GJ<g, U32.to_nat(C.CMAX())>, g => g, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e),
    C_gr_of.v(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e, 0n, {==}),
    g => q => RET(C.Gw, g => GJ<g, U32.to_nat(C.CMAX())>, g, STEPI(g, 0n, U32.to_nat(C.CMAX()), q, {==})))

# Exported: the region spec_go finds has at most 5 chunks
def SPC(ok: Bool, a: Array<U32>, +k: U32, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat) -> {Nat.is_lt(sxc(C.spec_go(ok, a, k, n, inb, eof, vs, stop, l, e)), 6n) == True{} : Bool}:
  match ok:
    case True{}:
      XS6(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e), stop, C.CMAX(), False{}, l, e),
        BIND(C.Gw, C.Ge, g => GJ<g, U32.to_nat(C.CMAX())>, y => {Nat.is_lt(geL(y), 6n) == True{} : Bool}, g => C.seg_gr(U32.to_nat(n), n, g, stop, C.CMAX(), False{}, l, e), C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e),
          G0.v(a, k, n, stop, l, e), g => q => SEG.v(U32.to_nat(n), n, g, stop, C.CMAX(), False{}, l, e, q, {==})),
        n, inb, eof, vs, ((inb << 3n) + k : U32), C.pl_lim(e))
    case False{}:
      {==}

# Exported: the region of a view of lrg has at most 5 chunks
def VSC(+z: List<&2, U32>, +v: Lrg.Vd, +m: Nat, +e0: Nat) -> {Nat.is_lt(sxc(Lrg.vsx(z, v, m, e0)), 6n) == True{} : Bool}:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      SPC(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, m, e0)

# Jobs
# ----

# Exported: the number of jobs in a list
def jl1(js: List<&1, C.Jt>) -> Nat:
  match js:
    case Nil{}:
      0n
    case Con{j, t}:
      1n+jl1(t)

# Exported: the jobs so far of a ja_loop state
def jn(a: C.Ja) -> Nat:
  match a:
    case C.Ja{js, w, key, hd, rest}:
      jl1(js)

def JW.v(n: C.Nw, +ms: List<&2, C.Mk>, js: List<&1, C.Jt>, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +q: U32, +hd: Bool, rest: List<&1, C.Sx>, -J: Nat, +hJ: {jl1(js) == J : Nat})
    -> VP(C.Ja, u => {jn(u) == 1n+J : Nat}, C.ja_w(n, ms, js, inb, eof, vs, key, q, hd, rest)):
  match n:
    case C.Nw{x, w, w2}:
      RET(C.Ja, u => {jn(u) == 1n+J : Nat}, C.Ja{Con{C.JOne{C.Jb{x, ms, w, inb, eof, vs, key}}, js}, w2, q, hd, rest}, Equal.cong(Nat, Nat, v => 1n+v, jl1(js), J, hJ))

def JE.v(n: C.En, t2: Array<U32>, +ms: List<&2, C.Mk>, w: Array<U32>, js: List<&1, C.Jt>, +inb: U32, +eof: Bool, +vs: U32, +key: U32, rest: List<&1, C.Sx>, -J: Nat, +hJ: {jl1(js) == J : Nat})
    -> VP(C.Ja, u => {jn(u) == 1n+J : Nat}, C.ja_en(n, t2, ms, w, js, inb, eof, vs, key, rest)):
  match n:
    case C.En{x, +q, +hd}:
      JW.v(C.nw(x, w, t2), ms, js, inb, eof, vs, key, q, hd, rest, J, hJ)

def JCK.v(c: C.Ck, a: C.Ja, +inb: U32, +eof: Bool, +vs: U32, -J: Nat, +hJ: {jn(a) == J : Nat}) -> VP(C.Ja, u => {jn(u) == 1n+J : Nat}, C.ja_ck(c, a, inb, eof, vs)):
  match c, a:
    case C.Ck{o, t, +pos, +bp, +ms}, C.Ja{js, w, +key, hd, rest}:
      JE.v(C.en(W.Wz{D.Br{Array.new(U32, 0n, 0), bp, bp, 0, 0}, o, pos, W.PHead{}, False{}}, inb), t, ms, w, js, inb, eof, vs, key, rest, J, hJ)

def JFIN.v(x: W.Wz, t: Array<U32>, +ms: List<&2, C.Mk>, a: C.Ja, +inb: U32, +eof: Bool, +vs: U32, -J: Nat, +hJ: {jn(a) == J : Nat}) -> VP(C.Ja, u => {jn(u) == 1n+J : Nat}, C.ja_fin(x, t, ms, a, inb, eof, vs)):
  match a:
    case C.Ja{js, w, +key, hd, rest}:
      JE.v(C.en_ck(x, inb), t, ms, w, js, inb, eof, vs, key, rest, J, hJ)

def CLZ(-A: Type, -k: Nat, e: {1n+k == 0n : Nat}) -> A:
  Arr.C1.Bool.clash.tf(A, Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, e)))

def JN0(-a: C.Ja, +J: Nat, -L: Nat, +hJ: {jn(a) == J : Nat}, +hL: {0n == L : Nat}) -> {jn(a) == Nat.add(J, L) : Nat}:
  %hL : {jn(a) == Nat.add(J, _) : Nat}
  Equal.trans(Nat, jn(a), J, Nat.add(J, 0n), hJ, Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J)))

def ASC(-u: C.Ja, +J: Nat, +L: Nat, +h: {jn(u) == Nat.add(1n+J, L) : Nat}) -> {jn(u) == Nat.add(J, 1n+L) : Nat}:
  Equal.trans(Nat, jn(u), 1n+Nat.add(J, L), Nat.add(J, 1n+L), h, Equal.sym(Nat, Nat.add(J, 1n+L), 1n+Nat.add(J, L), Arr.C4.Nat.add_succ(J, L)))

# Exported: a job per chunk
def JCKS.v(cs: List<&1, C.Ck>, a: C.Ja, +inb: U32, +eof: Bool, +vs: U32, +J: Nat, +hJ: {jn(a) == J : Nat}, +L: Nat, +hL: {lc(cs) == L : Nat})
    -> VP(C.Ja, u => {jn(u) == Nat.add(J, L) : Nat}, C.ja_cks(cs, a, inb, eof, vs)):
  match cs:
    case Nil{}:
      RET(C.Ja, u => {jn(u) == Nat.add(J, L) : Nat}, a, JN0(a, J, L, hJ, hL))
    case Con{c, t}:
      match L:
        case 0n:
          CLZ(VP(C.Ja, u => {jn(u) == Nat.add(J, 0n) : Nat}, C.ja_cks(Con{c, t}, a, inb, eof, vs)), lc(t), hL)
        case 1n+(+L2):
          BIND(C.Ja, C.Ja, u => {jn(u) == 1n+J : Nat}, u => {jn(u) == Nat.add(J, 1n+L2) : Nat}, w => C.ja_cks(t, w, inb, eof, vs), C.ja_ck(c, a, inb, eof, vs), JCK.v(c, a, inb, eof, vs, J, hJ),
            w => k => BIND(C.Ja, C.Ja, u => {jn(u) == Nat.add(1n+J, L2) : Nat}, u => {jn(u) == Nat.add(J, 1n+L2) : Nat}, u => u, C.ja_cks(t, w, inb, eof, vs),
              JCKS.v(t, w, inb, eof, vs, 1n+J, k, L2, Equal.cong(Nat, Nat, y => Nt.prd(y), 1n+lc(t), 1n+L2, hL)),
              u => k2 => RET(C.Ja, u => {jn(u) == Nat.add(J, 1n+L2) : Nat}, u, ASC(u, J, L2, k2))))

def RV0(-acc: List<&1, C.Ck>, +A: Nat, -B: Nat, +hA: {lc(acc) == A : Nat}, +hB: {0n == B : Nat}) -> {lc(acc) == Nat.add(B, A) : Nat}:
  %hB : {lc(acc) == Nat.add(_, A) : Nat}
  hA

def RVS(-r: List<&1, C.Ck>, +A: Nat, +B: Nat, +k: {lc(r) == Nat.add(B, 1n+A) : Nat}) -> {lc(r) == 1n+Nat.add(B, A) : Nat}:
  Equal.trans(Nat, lc(r), Nat.add(B, 1n+A), 1n+Nat.add(B, A), k, Arr.C4.Nat.add_succ(B, A))

def REVG.v(xs: List<&1, C.Ck>, acc: List<&1, C.Ck>, +A: Nat, +hA: {lc(acc) == A : Nat}, +B: Nat, +hB: {lc(xs) == B : Nat})
    -> VP(List<&1, C.Ck>, r => {lc(r) == Nat.add(B, A) : Nat}, List.reverse.go(&1, C.Ck, xs, acc)):
  match xs:
    case Nil{}:
      RET(List<&1, C.Ck>, r => {lc(r) == Nat.add(B, A) : Nat}, acc, RV0(acc, A, B, hA, hB))
    case Con{h, t}:
      match B:
        case 0n:
          CLZ(VP(List<&1, C.Ck>, r => {lc(r) == Nat.add(0n, A) : Nat}, List.reverse.go(&1, C.Ck, Con{h, t}, acc)), lc(t), hB)
        case 1n+(+B2):
          BIND(List<&1, C.Ck>, List<&1, C.Ck>, r => {lc(r) == Nat.add(B2, 1n+A) : Nat}, r => {lc(r) == 1n+Nat.add(B2, A) : Nat}, r => r, List.reverse.go(&1, C.Ck, t, Con{h, acc}),
            REVG.v(t, Con{h, acc}, 1n+A, Equal.cong(Nat, Nat, y => 1n+y, lc(acc), A, hA), B2, Equal.cong(Nat, Nat, y => Nt.prd(y), 1n+lc(t), 1n+B2, hB)),
            r => k => RET(List<&1, C.Ck>, r => {lc(r) == 1n+Nat.add(B2, A) : Nat}, r, RVS(r, A, B2, k)))

def RVZ(-r: List<&1, C.Ck>, +X: Nat, +k: {lc(r) == Nat.add(X, 0n) : Nat}) -> {lc(r) == X : Nat}:
  Equal.trans(Nat, lc(r), Nat.add(X, 0n), X, k, Arr.C4.Nat.add_zero(X))

# Exported: the chunks turned round
def REV.v(cs: List<&1, C.Ck>, +X: Nat, +hX: {lc(cs) == X : Nat}) -> VP(List<&1, C.Ck>, r => {lc(r) == X : Nat}, List.reverse(&1, C.Ck, cs)):
  BIND(List<&1, C.Ck>, List<&1, C.Ck>, r => {lc(r) == Nat.add(X, 0n) : Nat}, r => {lc(r) == X : Nat}, r => r, List.reverse.go(&1, C.Ck, cs, []),
    REVG.v(cs, [], 0n, {==}, X, hX), r => k => RET(List<&1, C.Ck>, r => {lc(r) == X : Nat}, r, RVZ(r, X, k)))

# Exported: a region taken, its chunks and its end
def JXS.v(x: C.Xs, v: Array<U32>, a: C.Ja, +inb: U32, +eof: Bool, +vs: U32, +J: Nat, +hJ: {jn(a) == J : Nat}, +X: Nat, +hX: {xc(x) == X : Nat})
    -> VP(C.Ja, u => {jn(u) == 1n+Nat.add(J, X) : Nat}, C.ja_xs(x, v, a, inb, eof, vs)):
  match x:
    case C.Xs{y, t, cs, +ms}:
      BIND(List<&1, C.Ck>, C.Ja, r => {lc(r) == X : Nat}, u => {jn(u) == 1n+Nat.add(J, X) : Nat}, r => C.ja_fin(C.review(y, v), t, ms, C.ja_cks(r, a, inb, eof, vs), inb, eof, vs), List.reverse(&1, C.Ck, cs), REV.v(cs, X, hX),
        r => k => BIND(C.Ja, C.Ja, w => {jn(w) == Nat.add(J, X) : Nat}, u => {jn(u) == 1n+Nat.add(J, X) : Nat}, w => C.ja_fin(C.review(y, v), t, ms, w, inb, eof, vs), C.ja_cks(r, a, inb, eof, vs),
          JCKS.v(r, a, inb, eof, vs, J, hJ, X, k), w => k2 => JFIN.v(C.review(y, v), t, ms, w, inb, eof, vs, Nat.add(J, X), k2)))

# a step's bound: at most 1 + X jobs more
def HB(-u: C.Ja, +J: Nat, +X: Nat, +h: {jn(u) == 1n+Nat.add(J, X) : Nat}) -> {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}:
  %Equal.sym(Nat, jn(u), 1n+Nat.add(J, X), h) : {Nat.is_lt(_, 2n+Nat.add(X, J)) == True{} : Bool}
  %Arr.C4.Nat.add_comm(X, J) : {Nat.is_lt(1n+_, 2n+Nat.add(X, J)) == True{} : Bool}
  Nt.lt.self(1n+Nat.add(X, J))

def LJ(-js: List<&1, C.Jt>, +J: Nat, +X: Nat, +hJ: {jl1(js) == J : Nat}) -> {Nat.is_lt(jl1(js), 2n+Nat.add(X, J)) == True{} : Bool}:
  %Equal.sym(Nat, jl1(js), J, hJ) : {Nat.is_lt(_, 2n+Nat.add(X, J)) == True{} : Bool}
  Nt.lt.succ(J, 1n+Nat.add(X, J), Nt.le.addl(X, J))

def JGOT.v(hit: Bool, v: C.Vw, x: C.Xs, +k: U32, js: List<&1, C.Jt>, w: Array<U32>, +key: U32, rest: List<&1, C.Sx>, +J: Nat, +hJ: {jl1(js) == J : Nat}, +X: Nat, +hX: {xc(x) == X : Nat})
    -> VP(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, C.ja_got(hit, v, x, k, js, w, key, rest)):
  match hit, v:
    case True{}, C.Vw{a, +n, +inb, +eof, +vs}:
      BIND(C.Ja, C.Ja, u => {jn(u) == 1n+Nat.add(J, X) : Nat}, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, u => u, C.ja_xs(x, a, C.Ja{js, w, k, True{}, rest}, inb, eof, vs),
        JXS.v(x, a, C.Ja{js, w, k, True{}, rest}, inb, eof, vs, J, hJ, X, hX), u => q => RET(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, u, HB(u, J, X, q)))
    case False{}, v:
      RET(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, C.Ja{js, w, key, False{}, Con{C.SGot{v, x, k}, rest}}, LJ(js, J, X, hJ))

# Exported: a step adds at most one job more than its region's chunks
def JST.v(s: C.Sx, a: C.Ja, +J: Nat, +hJ: {jn(a) == J : Nat}, +X: Nat, +hX: {sxc(s) == X : Nat})
    -> VP(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, C.ja_step(s, a)):
  match s, a:
    case C.SNone{v}, C.Ja{js, w, +key, hd, rest}:
      RET(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, C.Ja{js, w, key, False{}, Con{C.SNone{v}, rest}}, LJ(js, J, X, hJ))
    case C.SOn{+stop}, C.Ja{js, w, +key, hd, rest}:
      RET(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J)) == True{} : Bool}, C.Ja{js, w, key, False{}, Con{C.SOn{stop}, rest}}, LJ(js, J, X, hJ))
    case C.SGot{v, x, +k}, C.Ja{js, w, +key, +hd, rest}:
      JGOT.v(hd && U32.is_eq(k, key), v, x, k, js, w, key, rest, J, hJ, X, hX)

# Exported: lja's jobs counted
def JTL(+z: List<&2, U32>, +ts: List<&2, Lj.Mt>) -> {jl1(Lj.jts(z, ts)) == Lj.lnm(ts) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      Equal.cong(Nat, Nat, v => 1n+v, jl1(Lj.jts(z, r)), Lj.lnm(r), JTL(z, r))

# Regions
# -------

# Exported: the jobs of rs (ljr1's acc), counted
def jr(+rs: List<&2, Ljr.Rg>) -> Nat:
  Lj.lnm(Lj.ones(Ljr.acc(rs)))

def RWL(-a: Nat, -b: Nat, +c: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(a, c) == True{} : Bool}) -> {Nat.is_lt(b, c) == True{} : Bool}:
  %e : {Nat.is_lt(_, c) == True{} : Bool}
  h

# Exported: a region taken (ljr1's es) adds at most one job more than its
# chunks
def RJ(+z: List<&2, U32>, +h: Ljr.Hr, +rs0: List<&2, Ljr.Rg>, +T0: Arr.D.BT, +kc: U32, +jl: List<&2, Lj.Jm>, +jx: Lj.Jm, +T1: Arr.D.BT, +key1: U32, +hd1: Bool,
    +es: {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja})
    -> {Nat.is_lt(jr(Con{Ljr.Rg{jl, jx}, rs0}), 2n+Nat.add(sxc(Ljr.hsx(z, h)), jr(rs0))) == True{} : Bool}:
  +X = sxc(Ljr.hsx(z, h))
  +J0 = jr(rs0)
  RWL(jn(C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []})), jr(Con{Ljr.Rg{jl, jx}, rs0}), 2n+Nat.add(X, J0),
    Equal.trans(Nat, jn(C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []})), jn(C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []}), jr(Con{Ljr.Rg{jl, jx}, rs0}),
      Equal.cong(C.Ja, Nat, u => jn(u), C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []}, es),
      JTL(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0})))),
    SAY(C.Ja, u => {Nat.is_lt(jn(u), 2n+Nat.add(X, J0)) == True{} : Bool}, C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}),
      JST.v(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}, J0, JTL(z, Lj.ones(Ljr.acc(rs0))), X, {==})))

# Exported: ljr1's es moved to copies of its run's state (RJS's
# recursion passes the state's indices erased, these copies live)
def TES(+z: List<&2, U32>, +h: Ljr.Hr, -rs0: List<&2, Ljr.Rg>, -T0: Arr.D.BT, -kc: U32, +rsc: List<&2, Ljr.Rg>, +hr: {rsc == rs0 : List<&2, Ljr.Rg>}, +T0c: Arr.D.BT, +ht: {T0c == T0 : Arr.D.BT}, +kcc: U32, +hk: {kcc == kc : U32},
    +jl: List<&2, Lj.Jm>, +jx: Lj.Jm, +T1: Arr.D.BT, +key1: U32, +hd1: Bool, +es: {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja})
    -> {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rsc))), Arr.AR.toArr(T0c), kcc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rsc}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja}:
  %Equal.sym(List<&2, Ljr.Rg>, rsc, rs0, hr) : {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(_))), Arr.AR.toArr(T0c), kcc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, _}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja}
  %Equal.sym(Arr.D.BT, T0c, T0, ht) : {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(_), kcc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja}
  %Equal.sym(U32, kcc, kc, hk) : {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), _, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja}
  es

def B6(+S: Nat, +R: Nat, +A: Nat, +h1: {Nat.is_lt(A, 2n+Nat.add(S, R)) == True{} : Bool}, +h6: {Nat.is_lt(S, 6n) == True{} : Bool}) -> {Nat.is_lt(A, 7n+R) == True{} : Bool}:
  Nt.lelt(A, 1n+Nat.add(S, R), 7n+R, h1, Nt.add.le.l(S, 5n, R, h6))

# Exported: a region found in a view (hs) adds at most 6 jobs
def RJ6(+z: List<&2, U32>, +v: Lrg.Vd, +m: Nat, +e0: Nat, +h: Ljr.Hr, +hs: {Lrg.vsx(z, v, m, e0) == Ljr.hsx(z, h) : C.Sx}, +rs0: List<&2, Ljr.Rg>, +T0: Arr.D.BT, +kc: U32, +jl: List<&2, Lj.Jm>, +jx: Lj.Jm, +T1: Arr.D.BT, +key1: U32, +hd1: Bool,
    +es: {C.ja_step(Ljr.hsx(z, h), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, jx}, rs0}))), Arr.AR.toArr(T1), key1, hd1, []} : C.Ja})
    -> {Nat.is_lt(jr(Con{Ljr.Rg{jl, jx}, rs0}), 7n+jr(rs0)) == True{} : Bool}:
  B6(sxc(Ljr.hsx(z, h)), jr(rs0), jr(Con{Ljr.Rg{jl, jx}, rs0}), RJ(z, h, rs0, T0, kc, jl, jx, T1, key1, hd1, es),
    RWL(sxc(Lrg.vsx(z, v, m, e0)), sxc(Ljr.hsx(z, h)), 6n, Equal.cong(C.Sx, Nat, s => sxc(s), Lrg.vsx(z, v, m, e0), Ljr.hsx(z, h), hs), VSC(z, v, m, e0)))

def A6(+b: Nat, +R: Nat) -> {Nat.add(b, 6n+R) == 6n+Nat.add(b, R) : Nat}:
  Equal.trans(Nat, Nat.add(b, 6n+R), Nat.add(6n+R, b), 6n+Nat.add(b, R),
    Arr.C4.Nat.add_comm(b, 6n+R),
    Equal.cong(Nat, Nat, v => 6n+v, Nat.add(R, b), Nat.add(b, R), Arr.C4.Nat.add_comm(R, b)))

# Exported: a run's step: the regions after one counted on top of it
def RJX(+k: Nat, +R: Nat, +R1: Nat, +J: Nat, +ih: {Nat.is_lt(J, 1n+Nat.add(Hn.b6(k), R1)) == True{} : Bool}, +h1: {Nat.is_lt(R1, 7n+R) == True{} : Bool})
    -> {Nat.is_lt(J, 1n+Nat.add(Hn.b6(1n+k), R)) == True{} : Bool}:
  Nt.le.trans(J, Nat.add(Hn.b6(k), R1), 6n+Nat.add(Hn.b6(k), R), ih,
    Nt.le.rwb(Nat.add(Hn.b6(k), R1), Nat.add(Hn.b6(k), 6n+R), 6n+Nat.add(Hn.b6(k), R), A6(Hn.b6(k), R), Nt.add.le.r(Hn.b6(k), R1, 6n+R, h1)))

def ONR(+js: List<&2, Lj.Jm>, +acc: List<&2, Lj.Jm>) -> {Lj.lnm(Lj.ones(Lh1.rvo(js, acc))) == Nat.add(Lj.lnm(Lj.ones(js)), Lj.lnm(Lj.ones(acc))) : Nat}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      Equal.trans(Nat, Lj.lnm(Lj.ones(Lh1.rvo(t, Con{j, acc}))), Nat.add(Lj.lnm(Lj.ones(t)), 1n+Lj.lnm(Lj.ones(acc))), 1n+Nat.add(Lj.lnm(Lj.ones(t)), Lj.lnm(Lj.ones(acc))),
        ONR(t, Con{j, acc}), Arr.C4.Nat.add_succ(Lj.lnm(Lj.ones(t)), Lj.lnm(Lj.ones(acc))))

# Exported: the jobs turned round (lhit1's rvo), counted
def ONR0(+js: List<&2, Lj.Jm>) -> {Lj.lnm(Lj.ones(Lh1.rvo(js, []))) == Lj.lnm(Lj.ones(js)) : Nat}:
  Equal.trans(Nat, Lj.lnm(Lj.ones(Lh1.rvo(js, []))), Nat.add(Lj.lnm(Lj.ones(js)), 0n), Lj.lnm(Lj.ones(js)), ONR(js, []), Arr.C4.Nat.add_zero(Lj.lnm(Lj.ones(js))))
