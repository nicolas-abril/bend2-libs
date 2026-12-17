# The window decoder's slices against the block proofs (step 4 of
# PROOF-PLAN.md's "Streaming"). So far: a fixed block's header (WFX), which
# only sets the phase to the fixed tables' Huffman body.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./floop.bend as Fl
import ./stored.bend as So
import ./reader.bend as Rd
import ./tables.bend as Tb
import ./hufflens.bend as Hl
import ../deflate.bend as D
import ../window.bend as W
import ../fast.bend as F
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# a fixed or stored block's header is no BTYPE 11
def hty.fx(+fin: Bool) -> {U32.is_lt(Hb.hfx(fin), 6) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

def hty.st(+fin: Bool) -> {U32.is_lt(D.b2u(fin), 6) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: a header slice over a fixed block's 3 bits leaves the reader
# past them, in the fixed tables' Huffman phase
def WFX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}, -out: Array<U32>, +pos: U32) -> {W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos) == W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin} : W.Wz}:
  +X = Hb.hfx(fin)
  +bte = Hb.BT.eq(d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +e1 = Equal.cong(D.Br & U32, W.Wz, y => W.wh_head(y, out, pos), D.br_bits(3n, Hb.BR(d, rs, n, r)), (Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), bte)
  +e2 = Equal.cong(Bool, W.Wz, b => W.wh_run(b, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 0), False{}, Hb.hfx.f0(fin))
  +e3 = Equal.cong(Bool, W.Wz, b => W.wh_run(False{}, b, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 1), True{}, Hb.hfx.f1(fin))
  +e4 = Equal.cong(Bool, W.Wz, b => W.wh_run(False{}, True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, b), U32.is_eq(U32.and(X, 1), 1), fin, Hb.hfx.f2(fin))
  +et = Equal.cong(Bool, W.Wz, b => W.wh_type(b, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), U32.is_lt(X, 6), True{}, hty.fx(fin))
  Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), W.wh_head((Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), out, pos), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, e1,
   Equal.trans(W.Wz, W.wh_type(U32.is_lt(X, 6), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), W.wh_type(True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, et,
    Equal.trans(W.Wz, W.wh_run(U32.is_eq(U32.shrn(X, 1n), 0), U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(False{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, e2,
      Equal.trans(W.Wz, W.wh_run(False{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(False{}, True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, e3, e4))))

# Huffman slices
# --------------

# a slice w ends in mode m at some reader r2 with R ahead, os on the
# history. The fast loop's reader is not the one code_step leaves (its
# buffer holds more or fewer bits), so the lemmas only say r2 exists.
def WZR(-w: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat, +os: List<&2, U32>, +e: Nat, +pos: U32, -m: W.Ph, +last: Bool, +R: List<&2, Bool>) -> Data:
  Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, {w == W.Wz{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), pos, m, last} : W.Wz}, _ => Sigma<&2, &2, {Hb.rinv(r2) == True{} : Bool}, _ => {Hb.rview(rs, E, r2) == R : List<&2, Bool>}>>>

def WZ.F(-x: D.Cd, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +cap: U32, +last: Bool, +E: Nat, +os: List<&2, U32>, +pos: U32, +V: List<&2, Bool>,
    h: Fl.RES(x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, False{}, os, pos, V)) -> WZR(W.wc_of(x), d, rs, n, E, os, e, pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last, V):
  match h:
    case (+r2, +h1):
      match h1:
        case (+q, +h2):
          (r2, (Equal.cong(D.Cd, W.Wz, c => W.wc_of(c), x, D.Cd{D.Inf{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, q), h2))

def WZ.T(-x: D.Cd, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +cap: U32, +last: Bool, +E: Nat, +os: List<&2, U32>, +pos: U32, +V: List<&2, Bool>,
    h: Fl.RES(x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, True{}, os, pos, V)) -> WZR(W.wc_of(x), d, rs, n, E, os, e, pos, W.PHead{}, last, V):
  match h:
    case (+r2, +h1):
      match h1:
        case (+q, +h2):
          (r2, (Equal.cong(D.Cd, W.Wz, c => W.wc_of(c), x, D.Cd{D.Inf{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, q), h2))

def WZ.Fc(-x: D.Cd, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +cap: U32, +last: Bool, +E: Nat, +os: List<&2, U32>, +pos: U32, +V: List<&2, Bool>,
    h: Fl.RES(x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, False{}, os, pos, V)) -> WZR(W.wc_ofc(x), d, rs, n, E, os, e, pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last, V):
  match h:
    case (+r2, +h1):
      match h1:
        case (+q, +h2):
          (r2, (Equal.cong(D.Cd, W.Wz, c => W.wc_ofc(c), x, D.Cd{D.Inf{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, q), h2))

def WZ.Tc(-x: D.Cd, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +cap: U32, +last: Bool, +E: Nat, +os: List<&2, U32>, +pos: U32, +V: List<&2, Bool>,
    h: Fl.RES(x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, True{}, os, pos, V), +hk0: {U32.is_eq(cap, 0) == False{} : Bool}) -> WZR(W.wc_ofc(x), d, rs, n, E, os, e, pos, W.PHead{}, last, V):
  match h:
    case (+r2, +h1):
      match h1:
        case (+q, +h2):
          (r2, (Equal.trans(W.Wz, W.wc_ofc(x), W.wc_ofc(D.Cd{D.Inf{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}), W.Wz{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, last}, Equal.cong(D.Cd, W.Wz, c => W.wc_ofc(c), x, D.Cd{D.Inf{Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, q), Equal.cong(Bool, W.Wz, b => W.wc_end(b, Hb.BR(d, rs, n, r2), Arr.AR.toArr(Pk.packr(e, os)), pos, last), U32.is_eq(cap, 0), False{}, hk0)), h2))

# a slice that may take a symbol runs with k > 0
def knz.c(c: Bool, +a: Nat, +k: U32, +hk: {Nat.is_lt(a, U32.to_nat(k)) == True{} : Bool}, +q: {U32.is_eq(k, 0) == c : Bool}) -> {U32.is_eq(k, 0) == False{} : Bool}:
  match c:
    case False{}:
      q
    case True{}:
      +k0 = Tb.ueq(k, 0, q)
      Nt.nolt0({U32.is_eq(k, 0) == False{} : Bool}, a, Equal.trans(Bool, Nat.is_lt(a, 0n), Nat.is_lt(a, U32.to_nat(k)), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(a, U32.to_nat(z)), 0, k, Equal.sym(U32, k, 0, k0)), hk))

def knz(+a: Nat, +k: U32, +hk: {Nat.is_lt(a, U32.to_nat(k)) == True{} : Bool}) -> {U32.is_eq(k, 0) == False{} : Bool}:
  knz.c(U32.is_eq(k, 0), a, k, hk, {==})

# wc_run runs the loop
def WRE(+mfl: U32, +fast: Bool, +k: U32, -br: D.Br, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool) -> {W.wc_run(False{}, False{}, fast, k, br, out, pos, hs, last, mfl) == W.wc_go(fast, k, br, out, pos, hs, last, mfl) : W.Wz}:
  {==}

def WZR.tr(-w: W.Wz, -w2: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat, +os: List<&2, U32>, +e: Nat, +pos: U32, -m: W.Ph, +last: Bool, +R: List<&2, Bool>, q: {w2 == w : W.Wz}, h: WZR(w2, d, rs, n, E, os, e, pos, m, last, R)) -> WZR(w, d, rs, n, E, os, e, pos, m, last, R):
  %q : WZR(_, d, rs, n, E, os, e, pos, m, last, R)
  h

# Exported: k symbols of a Huffman block, k = |us| for tokens us without
# the end of block (floop's FCK): their bytes on the history, still in the
# block. The tokens fit the member's bytes Mo too (the history's last |Mo|
# bytes, |Mo| + mfl = |os|), so their copies pass the floor
def WCK(+mfl: U32, fast: Bool, +us: List<&2, St.Tk>, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +last: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(Wc.enctl(l1, l2, us), R) : List<&2, Bool>}, +hw: {Wc.tswl(us, l1, l2, os) == True{} : Bool}, +hO: {Nat.is_lt(15n+Pk.lenn(St.tsem(us, os)), Lk.Bd(e)) == True{} : Bool}, +hx: {St.tsx(us) == True{} : Bool}, +k: U32, +hk: {U32.to_nat(k) == Hb.lent(us) : Nat}, +Mo: List<&2, U32>, +hMw: {Wc.tswl(us, l1, l2, Mo) == True{} : Bool}, +hMl: {Pk.lenn(os) == Nat.add(Pk.lenn(Mo), U32.to_nat(mfl)) : Nat}) -> WZR(W.wc_run(False{}, False{}, fast, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, E, St.tsem(us, os), e, Hb.tsa(us, at), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last, R):
  match fast:
    case True{}:
      WZR.tr(W.wc_run(False{}, False{}, True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, E, St.tsem(us, os), e, Hb.tsa(us, at), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last, R,
        Equal.sym(W.Wz, W.wc_run(False{}, False{}, True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), WRE(mfl, True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last)),
        WZ.Fc(F.codes(k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, k, last, E, St.tsem(us, os), Hb.tsa(us, at), R, Fl.FCK(mfl, us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, e, he, h2e, last, k, r, hi, os, at, R, hR, hv, hw, hat, hO, hx, Mo, hMw, hMl, hk)))
    case False{}:
      WZR.tr(W.wc_run(False{}, False{}, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, E, St.tsem(us, os), e, Hb.tsa(us, at), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last, R,
        Equal.sym(W.Wz, W.wc_run(False{}, False{}, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), WRE(mfl, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last)),
        WZ.F(D.codes(U32.to_nat(k), D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), k, at, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}), d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, k, last, E, St.tsem(us, os), Hb.tsa(us, at), R, (Wc.tsrl(us, rs, l1, l2, r), (Equal.trans(D.Cd, D.codes(U32.to_nat(k), D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), k, at, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}), D.codes(Hb.lent(us), D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), k, at, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}), D.Cd{D.Inf{Hb.BR(d, rs, n, Wc.tsrl(us, rs, l1, l2, r)), Arr.AR.toArr(Pk.packr(e, St.tsem(us, os))), k, Hb.tsa(us, at), last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, Equal.cong(Nat, D.Cd, z => D.codes(z, D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), k, at, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}), U32.to_nat(k), Hb.lent(us), hk), Wc.CP.eq(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, e, he, h2e, os, at, hat, k, last, R, hR, hv, hw, Nt.lt.k(15n, Pk.lenn(St.tsem(us, os)), Lk.Bd(e), hO))), (Wc.CP.i(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, e, he, h2e, os, at, hat, k, last, R, hR, hv, hw, Nt.lt.k(15n, Pk.lenn(St.tsem(us, os)), Lk.Bd(e), hO)), Wc.CP.v(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, e, he, h2e, os, at, hat, k, last, R, hR, hv, hw, Nt.lt.k(15n, Pk.lenn(St.tsem(us, os)), Lk.Bd(e), hO)))))))

# Exported: the tokens ts and the end of block, k > |ts| symbols allowed
# (floop's FCE): between blocks
def WCE(+mfl: U32, fast: Bool, +ts: List<&2, St.Tk>, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +last: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(St.encts(l1, l2, ts), R) : List<&2, Bool>}, +hw: {Hb.tsw(ts, l1, l2, os) == True{} : Bool}, +hO: {Nat.is_lt(15n+Pk.lenn(St.tsem(ts, os)), Lk.Bd(e)) == True{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool}, +k: U32, +hk: {Nat.is_lt(Hb.lent(ts), U32.to_nat(k)) == True{} : Bool}, +Mo: List<&2, U32>, +hMw: {Hb.tsw(ts, l1, l2, Mo) == True{} : Bool}, +hMl: {Pk.lenn(os) == Nat.add(Pk.lenn(Mo), U32.to_nat(mfl)) : Nat}) -> WZR(W.wc_run(False{}, False{}, fast, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, E, St.tsem(ts, os), e, Hb.tsa(ts, at), W.PHead{}, last, R):
  match fast:
    case True{}:
      WZR.tr(W.wc_run(False{}, False{}, True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, E, St.tsem(ts, os), e, Hb.tsa(ts, at), W.PHead{}, last, R,
        Equal.sym(W.Wz, W.wc_run(False{}, False{}, True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), WRE(mfl, True{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last)),
        WZ.Tc(F.codes(k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, k, last, E, St.tsem(ts, os), Hb.tsa(ts, at), R, Fl.FCE(mfl, ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, e, he, h2e, last, k, r, hi, os, at, R, hR, hv, hw, hat, hO, hx, Mo, hMw, hMl, hk), knz(Hb.lent(ts), k, hk)))
    case False{}:
      WZR.tr(W.wc_run(False{}, False{}, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), d, rs, n, E, St.tsem(ts, os), e, Hb.tsa(ts, at), W.PHead{}, last, R,
        Equal.sym(W.Wz, W.wc_run(False{}, False{}, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), W.wc_go(False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last, mfl), WRE(mfl, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), at, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, last)),
        WZ.T(D.codes(U32.to_nat(k), D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), k, at, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}), d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, k, last, E, St.tsem(ts, os), Hb.tsa(ts, at), R, (Hb.tsr(ts, rs, l1, l2, r), (Hb.CL.eq(U32.to_nat(k), ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, e, he, h2e, os, at, hat, k, last, R, hR, hv, hw, Nt.lt.k(15n, Pk.lenn(St.tsem(ts, os)), Lk.Bd(e), hO), hk), (Hb.CL.i(U32.to_nat(k), ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, e, he, h2e, os, at, hat, k, last, R, hR, hv, hw, Nt.lt.k(15n, Pk.lenn(St.tsem(ts, os)), Lk.Bd(e), hO), hk), Hb.CL.v(U32.to_nat(k), ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, e, he, h2e, os, at, hat, k, last, R, hR, hv, hw, Nt.lt.k(15n, Pk.lenn(St.tsem(ts, os)), Lk.Bd(e), hO), hk))))))

# A Huffman slice's size
# ----------------------

def mul.lec(a: Nat, b: Nat, +c: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(a, c), 1n+Nat.mul(b, c)) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+p) 0n:
      Nt.nolt0({Nat.is_lt(Nat.mul(1n+p, c), 1n+Nat.mul(0n, c)) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      Nt.add.le.r(c, Nat.mul(p, c), Nat.mul(q, c), mul.lec(p, q, c, h))

def min.l.go(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, a, b)), 1n+U32.to_nat(a)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.refl(U32.to_nat(a))
    case False{}:
      Nt.nlt.le(U32.to_nat(b), U32.to_nat(a), Nt.u.nlt(a, b, e))

def min.r.go(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, a, b)), 1n+U32.to_nat(b)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.lt.le1(U32.to_nat(a), U32.to_nat(b), Nt.u.lt(a, b, e))
    case False{}:
      Nt.le.refl(U32.to_nat(b))

# Exported: min(a, b) is at most a and at most b
def min.l(+a: U32, +b: U32) -> {Nat.is_lt(U32.to_nat(W.min(a, b)), 1n+U32.to_nat(a)) == True{} : Bool}:
  min.l.go(U32.is_lt(a, b), a, b, {==})

def min.r(+a: U32, +b: U32) -> {Nat.is_lt(U32.to_nat(W.min(a, b)), 1n+U32.to_nat(b)) == True{} : Bool}:
  min.r.go(U32.is_lt(a, b), a, b, {==})

# a nonzero word is positive
def nz.go(x: Nat, +k: U32, +e: {U32.to_nat(k) == x : Nat}, +h: {U32.is_eq(k, 0) == False{} : Bool}) -> {Nat.is_lt(0n, x) == True{} : Bool}:
  match x:
    case 0n:
      +ek = Nt.uinj(k, 0, Equal.trans(Nat, U32.to_nat(k), 0n, U32.to_nat(0), e, {==}))
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(k, 0), True{}, Equal.sym(Bool, U32.is_eq(k, 0), False{}, h), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), k, 0, ek)))
    case 1n+(+p):
      {==}

def nz(+k: U32, +h: {U32.is_eq(k, 0) == False{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(k)) == True{} : Bool}:
  nz.go(U32.to_nat(k), k, {==}, h)

def pos.le0(-A: Type, K: Nat, +h0: {Nat.is_lt(0n, K) == True{} : Bool}, +hk: {Nat.is_lt(K, 1n) == True{} : Bool}) -> A:
  match K:
    case 0n:
      Nt.clash.ft(A, h0)
    case 1n+(+p):
      Nt.nolt0(A, p, hk)

def room.go(c: Bool, +pos: U32, +lim: U32, +e: {U32.is_lt(pos, lim) == c : Bool}, +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat(U32.div(D.pick(c, (lim - pos : U32), 0), 258))) == True{} : Bool}, +hkr: {U32.is_eq(U32.div(D.pick(c, (lim - pos : U32), 0), 258), 0) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match c:
    case False{}:
      Nt.clash.ft({Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hkr))
    case True{}:
      +P = U32.to_nat(pos)
      +L = U32.to_nat(lim)
      +K = U32.to_nat(k)
      +hLP = Arr.V.Lt.asym(P, L, Nt.u.lt(pos, lim, e))
      +eR = Arr.BP.U.sub(lim, pos, hLP)
      +Kr = U32.to_nat(U32.div((lim - pos : U32), 258))
      +Mr = U32.to_nat(U32.mod((lim - pos : U32), 258))
      +eq = Equal.trans(Nat, Nat.add(Nat.mul(Kr, 258n), Mr), U32.to_nat((lim - pos : U32)), Nat.sub(L, P), Nt.ud.eq((lim - pos : U32), 258, DM.div.ok((lim - pos : U32), 258, {==}, {==})), eR)
      +m1 = Nt.le.rwb(Nat.mul(Kr, 258n), Nat.add(Nat.mul(Kr, 258n), Mr), Nat.sub(L, P), eq, Nt.le.addr(Nat.mul(Kr, 258n), Mr))
      +m2 = Nt.le.trans(Nat.mul(K, 258n), Nat.mul(Kr, 258n), Nat.sub(L, P), mul.lec(K, Kr, 258n, hk), m1)
      +m3 = Nt.add.le.l(Nat.mul(K, 258n), Nat.sub(L, P), P, m2)
      +e4 = Equal.trans(Nat, Nat.add(Nat.sub(L, P), P), Nat.add(P, Nat.sub(L, P)), L, Arr.C4.Nat.add_comm(Nat.sub(L, P), P), Hl.add_sub(P, L, hLP))
      Nt.le.rwb(Nat.add(Nat.mul(K, 258n), P), Nat.add(Nat.sub(L, P), P), L, e4, m3)

# Exported: k symbols of at most 258 bytes each fit below lim, for k at
# most the slice's kr = room(pos, lim) / 258, kr nonzero
def SLo(+pos: U32, +lim: U32, +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat((W.room(pos, lim) / 258 : U32))) == True{} : Bool}, +hkr: {U32.is_eq((W.room(pos, lim) / 258 : U32), 0) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  room.go(U32.is_lt(pos, lim), pos, lim, {==}, k, hk, hkr)

def bud.go(c: Bool, +b: U32, +e: {U32.is_lt(16, b) == c : Bool}, +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat(D.pick(c, ((b - 16 : U32) / 6 : U32), 0))) == True{} : Bool}, +h0: {Nat.is_lt(0n, U32.to_nat(k)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), 6n), 16n), 1n+U32.to_nat(b)) == True{} : Bool}:
  match c:
    case False{}:
      pos.le0({Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), 6n), 16n), 1n+U32.to_nat(b)) == True{} : Bool}, U32.to_nat(k), h0, hk)
    case True{}:
      +B = U32.to_nat(b)
      +K = U32.to_nat(k)
      +hB = Arr.V.Lt.asym(16n, B, Nt.u.lt(16, b, e))
      +eR = Arr.BP.U.sub(b, 16, hB)
      +Ki = U32.to_nat(((b - 16 : U32) / 6 : U32))
      +Mi = U32.to_nat(((b - 16 : U32) % 6 : U32))
      +eq = Equal.trans(Nat, Nat.add(Nat.mul(Ki, 6n), Mi), U32.to_nat((b - 16 : U32)), Nat.sub(B, 16n), Nt.ud.eq((b - 16 : U32), 6, DM.div.ok((b - 16 : U32), 6, {==}, {==})), eR)
      +m1 = Nt.le.rwb(Nat.mul(Ki, 6n), Nat.add(Nat.mul(Ki, 6n), Mi), Nat.sub(B, 16n), eq, Nt.le.addr(Nat.mul(Ki, 6n), Mi))
      +m2 = Nt.le.trans(Nat.mul(K, 6n), Nat.mul(Ki, 6n), Nat.sub(B, 16n), mul.lec(K, Ki, 6n, hk), m1)
      +m3 = Nt.add.le.l(Nat.mul(K, 6n), Nat.sub(B, 16n), 16n, m2)
      +e4 = Equal.trans(Nat, Nat.add(Nat.sub(B, 16n), 16n), Nat.add(16n, Nat.sub(B, 16n)), B, Arr.C4.Nat.add_comm(Nat.sub(B, 16n), 16n), Hl.add_sub(16n, B, hB))
      Nt.le.rwb(Nat.add(Nat.mul(K, 6n), 16n), Nat.add(Nat.sub(B, 16n), 16n), B, e4, m3)

# Exported: k symbols of at most 6 bytes each (48 bits) and 16 bytes to
# spare fit in the budget b, for nonzero k at most the slice's ki
def SLi(+b: U32, +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat(D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0))) == True{} : Bool}, +h0: {U32.is_eq(k, 0) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), 6n), 16n), 1n+U32.to_nat(b)) == True{} : Bool}:
  bud.go(U32.is_lt(16, b), b, {==}, k, hk, nz(k, h0))

# Exported: a Huffman slice with room for symbols runs them (wc_run's
# symbols case) on k = min(kr, ki)
def SLH(+mfl: U32, +fast: Bool, -br: D.Br, +bud: U32, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool, +lim: U32, +hkr: {U32.is_eq((W.room(pos, lim) / 258 : U32), 0) == False{} : Bool}, +hk: {U32.is_eq(W.min((W.room(pos, lim) / 258 : U32), D.pick(U32.is_lt(16, bud), ((bud - 16 : U32) / 6 : U32), 0)), 0) == False{} : Bool}) -> {W.sl_huf(fast, (br, bud), out, pos, hs, last, lim, mfl) == W.wc_run(False{}, False{}, fast, W.min((W.room(pos, lim) / 258 : U32), D.pick(U32.is_lt(16, bud), ((bud - 16 : U32) / 6 : U32), 0)), br, out, pos, hs, last, mfl) : W.Wz}:
  +kr = (W.room(pos, lim) / 258 : U32)
  +kk = W.min((W.room(pos, lim) / 258 : U32), D.pick(U32.is_lt(16, bud), ((bud - 16 : U32) / 6 : U32), 0))
  Equal.trans(W.Wz, W.wc_run(U32.is_eq(kr, 0), U32.is_eq(kk, 0), fast, kk, br, out, pos, hs, last, mfl), W.wc_run(False{}, U32.is_eq(kk, 0), fast, kk, br, out, pos, hs, last, mfl), W.wc_run(False{}, False{}, fast, kk, br, out, pos, hs, last, mfl),
    Equal.cong(Bool, W.Wz, c => W.wc_run(c, U32.is_eq(kk, 0), fast, kk, br, out, pos, hs, last, mfl), U32.is_eq(kr, 0), False{}, hkr),
    Equal.cong(Bool, W.Wz, c => W.wc_run(False{}, c, fast, kk, br, out, pos, hs, last, mfl), U32.is_eq(kk, 0), False{}, hk))

# Stored slices
# -------------

# Exported: a stored block's header past its 3 bits: align, LEN, NLEN; the
# reader then empty (as stored.bend's st.ok), in the stored phase with LEN
# bytes to go (or before the next header if LEN is 0)
def WST(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +E: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hz: {U32.shrn(buf, C) == 0 : U32}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hb1: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}, +hE1: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(4n, Rd.mP(So.o1(rs, pos, buf, cnt, P, C))), Lk.Bd(d)) == True{} : Bool}, +hE2: {Nat.is_lt(Nat.add(4n, Rd.mP(So.o1(rs, pos, buf, cnt, P, C))), 1n+E) == True{} : Bool}, +hN: {U32.is_eq(U32.and(Rd.mbuf(So.o2(rs, pos, buf, cnt, P, C)), Rd.mask(16n)), U32.xor(So.slen(rs, pos, buf, cnt, P, C), 65535)) == True{} : Bool}, -out: Array<U32>, +at: U32, +last: Bool) -> {W.wh_stored(D.br_bitsx(16n, D.br_align(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt})), out, at, last) == W.wh_go(U32.is_eq(So.slen(rs, pos, buf, cnt, P, C), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(So.o2(rs, pos, buf, cnt, P, C)), n, 0, 0}, out, at, So.slen(rs, pos, buf, cnt, P, C), last) : W.Wz}:
  +r = U32.to_nat(U32.mod(cnt, 8))
  +buf1 = U32.shrn(buf, r)
  +cnt1 = (cnt - U32.mod(cnt, 8) : U32)
  +C1 = So.mC1(cnt, C)
  +a = So.o1(rs, pos, buf, cnt, P, C)
  +b = So.o2(rs, pos, buf, cnt, P, C)
  +buf2 = U32.shrn(Rd.mbuf(a), 16n)
  +cnt2 = (Rd.mcnt(a) - U32.from_nat(16n) : U32)
  +P2 = Rd.mP(a)
  +C2 = Nat.sub(Rd.mC(a), 16n)
  +lenv = So.slen(rs, pos, buf, cnt, P, C)
  +nlen = U32.and(Rd.mbuf(b), Rd.mask(16n))
  +hC1 = Rd.al.cnt(cnt, C, hC)
  +hC1_33 = Rd.sub.lt(C, r, 33n, hC33)
  +hz1 = Rd.al.hz(cnt, buf, C, hC, hz)
  +hP2 = Rd.rbx.pos(d, h2, rs, pos, buf1, cnt1, 16n, P, C1, hP, hC1, hC1_33, {==}, hb1)
  +hC2 = Rd.rbx.cnt(d, h2, rs, pos, buf1, cnt1, 16n, P, C1, hP, hC1, hC1_33, {==}, hb1)
  +hC2_33 = Rd.rbx.c33(rs, pos, buf1, cnt1, 16n, P, C1, hC1_33, {==})
  +hz2 = Rd.rbx.hz(rs, E, pos, buf1, cnt1, 16n, P, C1, hz1, {==}, hE1)
  +hz3 = Rd.rbx.hz(rs, E, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hz2, {==}, hE2)
  +c3 = So.st.c3(rs, pos, buf, cnt, P, C, hC, hC33)
  +eb3 = Equal.trans(U32, U32.shrn(Rd.mbuf(b), 16n), U32.shrn(U32.shrn(Rd.mbuf(b), 16n), Nat.sub(Rd.mC(b), 16n)), 0,
    Equal.cong(Nat, U32, z => U32.shrn(U32.shrn(Rd.mbuf(b), 16n), z), 0n, Nat.sub(Rd.mC(b), 16n), Equal.sym(Nat, Nat.sub(Rd.mC(b), 16n), 0n, c3)), hz3)
  +ec3 = So.tz((Rd.mcnt(b) - U32.from_nat(16n) : U32), Equal.trans(Nat, U32.to_nat((Rd.mcnt(b) - U32.from_nat(16n) : U32)), Nat.sub(Rd.mC(b), 16n), 0n, Rd.rbx.cnt(d, h2, rs, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hP2, hC2, hC2_33, {==}, hb2), c3))
  +e1 = Rd.bitsx.ok(d, hd, h2, rs, hl, n, hn, pos, buf1, cnt1, 16n, P, C1, hP, hC1, {==}, hb1)
  +e2 = Rd.bitsx.ok(d, hd, h2, rs, hl, n, hn, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hP2, hC2, {==}, hb2)
  +e3 = Equal.trans(D.Br, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0},
    Equal.cong(U32, D.Br, x => D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, x, (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, U32.shrn(Rd.mbuf(b), 16n), 0, eb3),
    Equal.cong(U32, D.Br, x => D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, x}, (Rd.mcnt(b) - U32.from_nat(16n) : U32), 0, ec3))
  Equal.trans(W.Wz, W.wh_stored(D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf1, cnt1}), out, at, last), W.wh_stored((D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}, lenv), out, at, last), W.wh_go(U32.is_eq(lenv, 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0}, out, at, lenv, last),
    Equal.cong(D.Br & U32, W.Wz, x => W.wh_stored(x, out, at, last), D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf1, cnt1}), (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}, lenv), e1),
    Equal.trans(W.Wz, W.wh_left(D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}), out, at, lenv, last), W.wh_left((D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, nlen), out, at, lenv, last), W.wh_go(U32.is_eq(lenv, 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0}, out, at, lenv, last),
      Equal.cong(D.Br & U32, W.Wz, x => W.wh_left(x, out, at, lenv, last), D.br_bitsx(16n, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(a), n, buf2, cnt2}), (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, nlen), e2),
      Equal.trans(W.Wz, W.wh_nlen(U32.is_eq(nlen, U32.xor(lenv, 65535)), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, out, at, lenv, last), W.wh_nlen(True{}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, out, at, lenv, last), W.wh_go(U32.is_eq(lenv, 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0}, out, at, lenv, last),
        Equal.cong(Bool, W.Wz, c => W.wh_nlen(c, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, out, at, lenv, last), U32.is_eq(nlen, U32.xor(lenv, 65535)), True{}, hN),
        Equal.cong(D.Br, W.Wz, x => W.wh_go(U32.is_eq(lenv, 0), x, out, at, lenv, last), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, U32.shrn(Rd.mbuf(b), 16n), (Rd.mcnt(b) - U32.from_nat(16n) : U32)}, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(b), n, 0, 0}, e3))))

# Exported: m bytes of a stored block (stored.bend's tail.ok): the reader
# m bytes on, the bytes on the history, left - m to go
def WSD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +ip: U32, +at: U32, +last: Bool, +m: U32, +M: Nat, +I: Nat, +hM: {U32.to_nat(m) == M : Nat}, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(M, I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(M, Pk.lenn(os)), Lk.Bd(e)) == True{} : Bool}, +left: U32) -> {W.ws_run(False{}, False{}, m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), at, last) == W.wh_go(U32.is_eq((left - m : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, So.scp(M, os, rs, I))), So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), at)), (left - m : U32), last) : W.Wz}:
  Equal.cong(D.Inf, W.Wz, x => W.ws_of(x, (left - m : U32)), D.stored_tail(D.stored_words(U32.to_nat(U32.shrn(m, 2n)), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), 0, at, last}), m), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), ip)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, So.scp(M, os, rs, I))), 0, So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), at)), last},
    So.tail.ok(d, hd, h2, rs, hl, e, he, h2e, os, n, ip, at, 0, last, m, M, I, hM, hI, hat, hbi, hbo))

# a stored block's 3 header bits as a number
def sb.lt(+fin: Bool) -> {Nat.is_lt(U32.to_nat(D.b2u(fin)), S.p2(3n)) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

def sb.f0(+fin: Bool) -> {U32.is_eq(U32.shrn(D.b2u(fin), 1n), 0) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

def sb.f2(+fin: Bool) -> {U32.is_eq(U32.and(D.b2u(fin), 1), 1) == fin : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: a header slice over a stored block's 3 bits goes on to its
# header (WST), with BFINAL as last
def WSH(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, D.b2u(fin)), R) : List<&2, Bool>}, -out: Array<U32>, +pos: U32) -> {W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos) == W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)))), out, pos, fin) : W.Wz}:
  +X = D.b2u(fin)
  +bte = Hb.BT.eq(d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, 3n, {==}, X, sb.lt(fin), R, hR, hv)
  +e1 = Equal.cong(D.Br & U32, W.Wz, y => W.wh_head(y, out, pos), D.br_bits(3n, Hb.BR(d, rs, n, r)), (Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), bte)
  +e2 = Equal.cong(Bool, W.Wz, b => W.wh_run(b, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 0), True{}, sb.f0(fin))
  +e3 = Equal.cong(Bool, W.Wz, b => W.wh_run(True{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, b), U32.is_eq(U32.and(X, 1), 1), fin, sb.f2(fin))
  +et = Equal.cong(Bool, W.Wz, b => W.wh_type(b, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), U32.is_lt(X, 6), True{}, hty.st(fin))
  Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), W.wh_head((Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), out, pos), W.wh_run(True{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, fin), e1,
   Equal.trans(W.Wz, W.wh_type(U32.is_lt(X, 6), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), W.wh_type(True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), W.wh_run(True{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, fin), et,
    Equal.trans(W.Wz, W.wh_run(U32.is_eq(U32.shrn(X, 1n), 0), U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(True{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(True{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, fin), e2, e3)))
