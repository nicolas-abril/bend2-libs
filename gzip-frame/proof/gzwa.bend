# Multi-member gzip, part 10: pass 1 does not depend on its output array
# (PROOF-PLAN.md in gralha-deflate, "Multi-member gzip"). The walk without
# the CRC check (chk False) reads the same bytes, ends at the same state
# and counts the same output whatever array it writes into: WE erases the
# array from a walk state, and each function of the walk has a copy here
# without it (s.*), over gze's erased inflater (EB). As in gze, Q.f runs f
# once and hands back its result v with v == f(..) and WE(v) == s.f(..),
# so the arrays (used once) need no copy. So dm's first pass, into a
# one-word array, ends as a run into any other array does (DM), and a
# fast-path inflate ends at the same byte whatever its array (FEN).
import Base
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ../gzip.bend as Gz
import ../head.bend as Gzh
import ./gze.bend as Ge
import ./gch2.bend as H2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

type WkE is Type:
  WgoE{a: Array<U32>, pos: U32, at: U32}
  WendE{a: Array<U32>, at: U32}
  WbadCrcE{}
  WbadSizeE{}
  WbadDataE{}

def WE(st: Gz.Wk) -> WkE:
  match st:
    case Gz.Wgo{a, out, pos, at}:
      WgoE{a, pos, at}
    case Gz.Wend{a, out, at}:
      WendE{a, at}
    case Gz.WbadCrc{}:
      WbadCrcE{}
    case Gz.WbadSize{}:
      WbadSizeE{}
    case Gz.WbadData{}:
      WbadDataE{}

type FinE is Type:
  FinE{a: Array<U32>, at: U32, end: U32}

def Ef(fi: Gz.Fin) -> FinE:
  match fi:
    case Gz.Fin{a, out, k, e}:
      FinE{a, k, e}

def s.fin_br(br: D.Br, +at: U32) -> FinE:
  match br:
    case D.Br{a, pos, n, buf, cnt}:
      +p = pos
      +c = cnt
      FinE{a, at, (p - (c >> 3n) : U32)}

def s.fin(st: Ge.Ie) -> FinE:
  match st:
    case Ge.Ie{br, cap, pos, last}:
      +t = pos
      s.fin_br(br, t)

def FB(br: D.Br, -out: Array<U32>, +at: U32) -> {Ef(Gz.fin_br(br, out, at)) == s.fin_br(br, at) : FinE}:
  match br:
    case D.Br{a, pos, n, buf, cnt}:
      {==}

def FE(st: D.Inf) -> {Ef(Gz.fin(st)) == s.fin(Ge.E(st)) : FinE}:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      FB(br, out, pos)

# Exported: the fast path's inflate (into an array sized by a count k)
# ends where a run into any packed array does
def FEN(+d: Nat, +z: List<&2, U32>, +q: U32, +n: U32, +k: U32, +e: Nat, +at: U32) -> {Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), at))) == Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Arr.AR.toArr(Pk.packr(e, [])), at))) : FinE}:
  Equal.trans(FinE, Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), at))), s.fin(Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{H2.AZ(d, z), q, n, 0, 0}, 4294966271, at, False{}})), Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Arr.AR.toArr(Pk.packr(e, [])), at))),
    Equal.trans(FinE, Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), at))), s.fin(Ge.E(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), 4294966271, at, False{}}))), s.fin(Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{H2.AZ(d, z), q, n, 0, 0}, 4294966271, at, False{}})), FE(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), 4294966271, at, False{}})), Equal.cong(Ge.Ie, FinE, i => s.fin(i), Ge.E(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), 4294966271, at, False{}})), Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{H2.AZ(d, z), q, n, 0, 0}, 4294966271, at, False{}}), Ge.EB(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Array.new(U32, Words.depth_for(((k >> 2n) + 3 : U32)), 0), 4294966271, at, False{}}))),
    Equal.sym(FinE, Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Arr.AR.toArr(Pk.packr(e, [])), at))), s.fin(Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{H2.AZ(d, z), q, n, 0, 0}, 4294966271, at, False{}})), Equal.trans(FinE, Ef(Gz.fin(Gz.gz_inf(H2.AZ(d, z), q, n, Arr.AR.toArr(Pk.packr(e, [])), at))), s.fin(Ge.E(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), 4294966271, at, False{}}))), s.fin(Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{H2.AZ(d, z), q, n, 0, 0}, 4294966271, at, False{}})), FE(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), 4294966271, at, False{}})), Equal.cong(Ge.Ie, FinE, i => s.fin(i), Ge.E(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), 4294966271, at, False{}})), Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{H2.AZ(d, z), q, n, 0, 0}, 4294966271, at, False{}}), Ge.EB(1n+U32.to_nat(n), D.Inf{D.Br{H2.AZ(d, z), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), 4294966271, at, False{}})))))

# The walk without its array
# ------------------------

def s.wk_fits(sz: Bool, fits: Bool, a: Array<U32>, +at: U32, +m: U32, +e: U32, +t: U32) -> WkE:
  match sz, fits:
    case False{}, k:
      WbadSizeE{}
    case True{}, False{}:
      WbadDataE{}
    case True{}, True{}:
      WgoE{a, (e + 8 : U32), t}

def s.wk_trl(r: Array<U32> & U32, +at: U32, +m: U32, +e: U32) -> WkE:
  (a, isize) = r
  +s = isize
  +t = (at + m : U32)
  s.wk_fits(U32.is_eq(s, m), U32.is_le(m, 1073741824) && U32.is_le(t, 1073741824), a, at, m, e, t)

def s.wk_fin(fi: FinE, +at: U32) -> WkE:
  match fi:
    case FinE{a, k, e}:
      +kk = k
      +ee = e
      s.wk_trl(Words.le32_at(a, (ee + 4 : U32)), at, (kk - at : U32), ee)

def s.wk_body(r: Array<U32> & U32, +at: U32, +n: U32) -> WkE:
  (a, q) = r
  +qq = q
  s.wk_fin(s.fin(Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{a, qq, n, 0, 0}, 4294966271, at, False{}})), at)

def s.wk_hok(ok: Bool, a: Array<U32>, +q: U32, +at: U32, +n: U32) -> WkE:
  match ok:
    case True{}:
      s.wk_body((a, q), at, n)
    case False{}:
      WbadDataE{}

def s.wk_hcv(r: Array<U32> & Bool, +q: U32, +at: U32, +n: U32) -> WkE:
  (a, ok) = r
  s.wk_hok(ok, a, q, at, n)

def s.wk_hdr(r: Array<U32> & U32, +pos: U32, +at: U32, +n: U32) -> WkE:
  (a, q) = r
  +qq = q
  s.wk_hcv(Gzh.hcrc_at(a, pos, qq), qq, at, n)

def s.wk_ok(ok: Bool, a: Array<U32>, +pos: U32, +at: U32, +n: U32) -> WkE:
  match ok:
    case True{}:
      s.wk_hdr(Gzh.gz_body_at(a, pos, n), pos, at, n)
    case False{}:
      WbadDataE{}

def s.wk_magic(r: Array<U32> & Bool, +pos: U32, +at: U32, +n: U32) -> WkE:
  (a, ok) = r
  s.wk_ok(ok, a, pos, at, n)

def s.wk_at(done: Bool, a: Array<U32>, +pos: U32, +at: U32, +n: U32) -> WkE:
  match done:
    case True{}:
      WendE{a, at}
    case False{}:
      s.wk_magic(Gzh.magic_at(a, pos), pos, at, n)

def s.walk(fuel: Nat, st: WkE, +n: U32) -> WkE:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case WgoE{a, pos, at}:
          +p = pos
          +t = at
          s.walk(f, s.wk_at(U32.is_eq(p, n), a, p, t, n), n)
        case WendE{a, at}:
          WendE{a, at}
        case WbadCrcE{}:
          WbadCrcE{}
        case WbadSizeE{}:
          WbadSizeE{}
        case WbadDataE{}:
          WbadDataE{}

# Sequencing (gze's SEQ, from one type to another): a run that ends in v
# (v == a, its erasure b), then g
def SEQH2(-A: Type, -B: Type, -C: Type, -D: Type, -e1: A -> B, -e2: C -> D, -g: A -> C, -sg: B -> D, -a: A, -b: B, -v: A, +hv: {v == a : A}, +he: {e1(v) == b : B}, r: Sigma<&1, &1, C, w => {w == g(v) : C} & {e2(w) == sg(e1(v)) : D}>) -> Sigma<&1, &1, C, w => {w == g(a) : C} & {e2(w) == sg(b) : D}>:
  match r:
    case (w, k):
      match k:
        case (+kv, +ke):
          (w, (Equal.trans(C, w, g(v), g(a), kv, Equal.cong(A, C, g, v, a, hv)), Equal.trans(D, e2(w), sg(e1(v)), sg(b), ke, Equal.cong(B, D, sg, e1(v), b, he))))

def SEQH(-A: Type, -B: Type, -C: Type, -D: Type, -e1: A -> B, -e2: C -> D, -g: A -> C, -sg: B -> D, -a: A, -b: B, r: Sigma<&1, &1, A, v => {v == a : A} & {e1(v) == b : B}>, q: @x: A -> Sigma<&1, &1, C, w => {w == g(x) : C} & {e2(w) == sg(e1(x)) : D}>) -> Sigma<&1, &1, C, w => {w == g(a) : C} & {e2(w) == sg(b) : D}>:
  match r:
    case (v, h):
      match h:
        case (+hv, +he):
          SEQH2(A, B, C, D, e1, e2, g, sg, a, b, v, hv, he, q(v))

# each step, run once
def Q.fits(sz: Bool, fits: Bool, a: Array<U32>, out: Array<U32>, +at: U32, +m: U32, +e: U32, +t: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_fits(sz, fits, False{}, a, out, at, m, e, t) : Gz.Wk} & {WE(w) == s.wk_fits(sz, fits, a, at, m, e, t) : WkE}>:
  match sz, fits:
    case False{}, k:
      (Gz.WbadSize{}, ({==}, {==}))
    case True{}, False{}:
      (Gz.WbadData{}, ({==}, {==}))
    case True{}, True{}:
      (Gz.Wgo{a, out, (e + 8 : U32), t}, ({==}, {==}))

def Q.trl(r: Array<U32> & U32, out: Array<U32>, +at: U32, +m: U32, +e: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_trl(r, out, at, m, e, False{}) : Gz.Wk} & {WE(w) == s.wk_trl(r, at, m, e) : WkE}>:
  match r:
    case (a, +isize):
      Q.fits(U32.is_eq(isize, m), U32.is_le(m, 1073741824) && U32.is_le((at + m : U32), 1073741824), a, out, at, m, e, (at + m : U32))

def Q.fi(st: D.Inf, +at: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_fin(Gz.fin(st), at, False{}) : Gz.Wk} & {WE(w) == s.wk_fin(s.fin(Ge.E(st)), at) : WkE}>:
  match st:
    case D.Inf{br, out, +cap, +pos, +last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +cnt}:
          Q.trl(Words.le32_at(a, (((p - (cnt >> 3n) : U32)) + 4 : U32)), out, at, (pos - at : U32), (p - (cnt >> 3n) : U32))

def Q.body(r: Array<U32> & U32, out: Array<U32>, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_body(r, out, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_body(r, at, n) : WkE}>:
  match r:
    case (a, +q):
      SEQH(D.Inf, Ge.Ie, Gz.Wk, WkE, Ge.E, WE, x => Gz.wk_fin(Gz.fin(x), at, False{}), x => s.wk_fin(s.fin(x), at), D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{a, q, n, 0, 0}, out, 4294966271, at, False{}}), Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{a, q, n, 0, 0}, 4294966271, at, False{}}), Ge.Q.blocks(1n+U32.to_nat(n), D.Inf{D.Br{a, q, n, 0, 0}, out, 4294966271, at, False{}}), x => Q.fi(x, at))

def Q.hok(ok: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_hcv((a, ok), out, q, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_hok(ok, a, q, at, n) : WkE}>:
  match ok:
    case True{}:
      Q.body((a, q), out, at, n)
    case False{}:
      (Gz.WbadData{}, ({==}, {==}))

def Q.hcv(r: Array<U32> & Bool, out: Array<U32>, +q: U32, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_hcv(r, out, q, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_hcv(r, q, at, n) : WkE}>:
  match r:
    case (a, ok):
      Q.hok(ok, a, out, q, at, n)

def Q.hdr(r: Array<U32> & U32, out: Array<U32>, +pos: U32, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_hdr(r, out, pos, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_hdr(r, pos, at, n) : WkE}>:
  match r:
    case (a, +q):
      Q.hcv(Gzh.hcrc_at(a, pos, q), out, q, at, n)

def Q.ok(ok: Bool, a: Array<U32>, out: Array<U32>, +pos: U32, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_magic((a, ok), out, pos, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_ok(ok, a, pos, at, n) : WkE}>:
  match ok:
    case True{}:
      Q.hdr(Gzh.gz_body_at(a, pos, n), out, pos, at, n)
    case False{}:
      (Gz.WbadData{}, ({==}, {==}))

def Q.mag(r: Array<U32> & Bool, out: Array<U32>, +pos: U32, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_magic(r, out, pos, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_magic(r, pos, at, n) : WkE}>:
  match r:
    case (a, ok):
      Q.ok(ok, a, out, pos, at, n)

def Q.at(done: Bool, a: Array<U32>, out: Array<U32>, +pos: U32, +at: U32, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.wk_at(done, a, out, pos, at, n, False{}) : Gz.Wk} & {WE(w) == s.wk_at(done, a, pos, at, n) : WkE}>:
  match done:
    case True{}:
      (Gz.Wend{a, out, at}, ({==}, {==}))
    case False{}:
      Q.mag(Gzh.magic_at(a, pos), out, pos, at, n)

def Q.walk(fuel: Nat, st: Gz.Wk, +n: U32) -> Sigma<&1, &1, Gz.Wk, w => {w == Gz.walk(fuel, st, n, False{}) : Gz.Wk} & {WE(w) == s.walk(fuel, WE(st), n) : WkE}>:
  match fuel:
    case 0n:
      (st, ({==}, {==}))
    case 1n+(+f):
      match st:
        case Gz.Wgo{a, out, +pos, +at}:
          SEQH(Gz.Wk, WkE, Gz.Wk, WkE, WE, WE, x => Gz.walk(f, x, n, False{}), x => s.walk(f, x, n), Gz.wk_at(U32.is_eq(pos, n), a, out, pos, at, n, False{}), s.wk_at(U32.is_eq(pos, n), a, pos, at, n), Q.at(U32.is_eq(pos, n), a, out, pos, at, n), x => Q.walk(f, x, n))
        case Gz.Wend{a, out, +at}:
          (Gz.Wend{a, out, at}, ({==}, {==}))
        case Gz.WbadCrc{}:
          (Gz.WbadCrc{}, ({==}, {==}))
        case Gz.WbadSize{}:
          (Gz.WbadSize{}, ({==}, {==}))
        case Gz.WbadData{}:
          (Gz.WbadData{}, ({==}, {==}))

def WX(-a: Gz.Wk, -b: WkE, r: Sigma<&1, &1, Gz.Wk, v => {v == a : Gz.Wk} & {WE(v) == b : WkE}>) -> {WE(a) == b : WkE}:
  match r:
    case (v, h):
      match h:
        case (+hv, +he):
          Equal.trans(WkE, WE(a), WE(v), b, Equal.cong(Gz.Wk, WkE, x => WE(x), a, v, Equal.sym(Gz.Wk, v, a, hv)), he)

# the walk without the CRC check, erased, is the copy's
def WW(fuel: Nat, st: Gz.Wk, +n: U32) -> {WE(Gz.walk(fuel, st, n, False{})) == s.walk(fuel, WE(st), n) : WkE}:
  WX(Gz.walk(fuel, st, n, False{}), s.walk(fuel, WE(st), n), Q.walk(fuel, st, n))

# dm's second pass reads pass 1's end without its array
def dE(st: WkE, +n: U32) -> Gz.Gv:
  match st:
    case WgoE{a, pos, at}:
      Gz.GzBadData{}
    case WendE{a, at}:
      +t = at
      Gz.dm_two(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{a, Array.new(U32, Words.depth_for(((t >> 2n) + 3 : U32)), 0), 0, 0}, n, True{}))
    case WbadCrcE{}:
      Gz.GzBadCrc{}
    case WbadSizeE{}:
      Gz.GzBadSize{}
    case WbadDataE{}:
      Gz.GzBadData{}

def DO(st: Gz.Wk, +n: U32) -> {Gz.dm_one(st, n) == dE(WE(st), n) : Gz.Gv}:
  match st:
    case Gz.Wgo{a, out, pos, at}:
      {==}
    case Gz.Wend{a, out, at}:
      {==}
    case Gz.WbadCrc{}:
      {==}
    case Gz.WbadSize{}:
      {==}
    case Gz.WbadData{}:
      {==}

# Exported: dm's first pass, run into a packed array at any depth e instead
def DM(+d: Nat, +z: List<&2, U32>, +n: U32, +e: Nat) -> {Gz.dm(H2.AZ(d, z), n) == dE(WE(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Arr.AR.toArr(Pk.packr(e, [])), 0, 0}, n, False{})), n) : Gz.Gv}:
  Equal.trans(Gz.Gv, Gz.dm(H2.AZ(d, z), n), dE(s.walk(1n+U32.to_nat(n), WgoE{H2.AZ(d, z), 0, 0}, n), n), dE(WE(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Arr.AR.toArr(Pk.packr(e, [])), 0, 0}, n, False{})), n),
    Equal.trans(Gz.Gv, Gz.dm(H2.AZ(d, z), n), dE(WE(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Array.new(U32, 0n, 0), 0, 0}, n, False{})), n), dE(s.walk(1n+U32.to_nat(n), WgoE{H2.AZ(d, z), 0, 0}, n), n),
      DO(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Array.new(U32, 0n, 0), 0, 0}, n, False{}), n),
      Equal.cong(WkE, Gz.Gv, s => dE(s, n), WE(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Array.new(U32, 0n, 0), 0, 0}, n, False{})), s.walk(1n+U32.to_nat(n), WgoE{H2.AZ(d, z), 0, 0}, n), WW(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Array.new(U32, 0n, 0), 0, 0}, n))),
    Equal.cong(WkE, Gz.Gv, s => dE(s, n), s.walk(1n+U32.to_nat(n), WgoE{H2.AZ(d, z), 0, 0}, n), WE(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Arr.AR.toArr(Pk.packr(e, [])), 0, 0}, n, False{})), Equal.sym(WkE, WE(Gz.walk(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Arr.AR.toArr(Pk.packr(e, [])), 0, 0}, n, False{})), s.walk(1n+U32.to_nat(n), WgoE{H2.AZ(d, z), 0, 0}, n), WW(1n+U32.to_nat(n), Gz.Wgo{H2.AZ(d, z), Arr.AR.toArr(Pk.packr(e, [])), 0, 0}, n))))
