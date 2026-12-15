# Lemma B (PAR-PLAN.md 3), on the decoder's model of the stream
# (deflate/proof/stream.bend: blocks fs, their bytes sem after a history,
# most recent first). The chain knows, at a block boundary, cs11's BsTy:
# the blocks fs left, well formed after the true history H = A ++ W, whose
# bytes after it are the output. A speculative decode from there runs
# after the two planes P1, P2 of the markers M = marks(N) of the window W
# (N = 32768 elements: W is padded on the left at a member's start).
# - SEMR: sem commutes with rmap(w, ·) (it fixes bytes, and blocks write
#   bytes or copy what is there);
# - WFL: well-formedness depends on the history only through its length,
#   once that is at least 32768 (every distance is at most 32768);
# - ACCEPT: so the blocks are well formed after each plane, write
#   rmap(Pi, Y) after it, and the true output is rmap(W, Y) followed by
#   the older history A, for the one marker-level output Y = sem(fs, M).
#   By plst's RES2 the planes resolve through W to rmap(W, Y).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hdyn.bend as Hy
import ../../deflate/proof/wloc.bend as Wl
import ../../deflate/proof/cs5.bend as C5
import ../../deflate/proof/cr5.bend as C5r
import ../../deflate/deflate.bend as D
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/proof/enloop.bend as El
import ../../deflate/proof/enhist.bend as Eh
import ../specx.bend as X
import ./subst.bend as Sb
import ./valid.bend as Va
import ./plst.bend as Ps
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Lists, most recent first
# ------------------------

def rmap.lapp(+w: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>) -> {X.rmap(w, Lk.lapp(a, b)) == Lk.lapp(X.rmap(w, a), X.rmap(w, b)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{X.res(w, x), z}, X.rmap(w, Lk.lapp(t, b)), Lk.lapp(X.rmap(w, t), X.rmap(w, b)), rmap.lapp(w, t, b))

def rmap.lenn(+w: List<&2, U32>, +a: List<&2, U32>) -> {Pk.lenn(X.rmap(w, a)) == Pk.lenn(a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(X.rmap(w, t)), Pk.lenn(t), rmap.lenn(w, t))

def onto.r(+w: List<&2, U32>, +xs: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(X.rmap(w, xs), X.rmap(w, h)) == X.rmap(w, St.onto(xs, h)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      onto.r(w, t, Con{x, h})

def onto.lapp(+xs: List<&2, U32>, +h: List<&2, U32>, +g: List<&2, U32>) -> {St.onto(xs, Lk.lapp(h, g)) == Lk.lapp(St.onto(xs, h), g) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      onto.lapp(t, Con{x, h}, g)

# A ++ W, most recent first: W's, then A's
def onto.cat(+a: List<&2, U32>, +w: List<&2, U32>) -> {St.onto(List.append(&2, U32, a, w), []) == Lk.lapp(St.onto(w, []), St.onto(a, [])) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(List.append(&2, U32, a, w), []), St.onto(w, St.onto(a, [])), Lk.lapp(St.onto(w, []), St.onto(a, [])),
    C5.onto.app(a, w, []), onto.lapp(w, [], St.onto(a, [])))

# Model bytes commute with rmap
# -----------------------------

def res0(+w: List<&2, U32>) -> {X.res(w, 0) == 0 : U32}:
  Sb.res.byte(w, 0, {==})

def back.r(+w: List<&2, U32>, +h: List<&2, U32>, +d: Nat) -> {St.back(X.rmap(w, h), d) == X.res(w, St.back(h, d)) : U32}:
  match h d:
    case Nil{} d:
      Equal.sym(U32, X.res(w, 0), 0, res0(w))
    case Con{+x, +t} 0n:
      Equal.sym(U32, X.res(w, 0), 0, res0(w))
    case Con{+x, +t} 1n:
      {==}
    case Con{+x, +t} 2n+(+e):
      back.r(w, t, 1n+e)

def rep.r(n: Nat, +d: Nat, +w: List<&2, U32>, +h: List<&2, U32>) -> {St.rep(n, d, X.rmap(w, h)) == X.rmap(w, St.rep(n, d, h)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, St.rep(p, d, Con{St.back(X.rmap(w, h), d), X.rmap(w, h)}), St.rep(p, d, X.rmap(w, Con{St.back(h, d), h})), X.rmap(w, St.rep(p, d, Con{St.back(h, d), h})),
        Equal.cong(U32, List<&2, U32>, z => St.rep(p, d, Con{z, X.rmap(w, h)}), St.back(X.rmap(w, h), d), X.res(w, St.back(h, d)), back.r(w, h, d)),
        rep.r(p, d, w, Con{St.back(h, d), h}))

# a literal token's byte is below 256
def tkL.b(+l1: List<&2, Nat>, +b: U32, +h: {Hb.tkL(l1, b) == True{} : Bool}) -> {U32.is_lt(b, 256) == True{} : Bool}:
  +h1 = Arr.BP.and.r(U32.is_eq(U32.shrn(b, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b))), h)
  +h2 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b)), h1)
  Equal.trans(Bool, U32.is_lt(b, 256), Nat.is_lt(U32.to_nat(b), 256n), True{}, Arr.AR.u32.lt(b, 256), h2)

def tsem.r(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h0: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h0) == True{} : Bool}, +w: List<&2, U32>, +h: List<&2, U32>) -> {St.tsem(ts, X.rmap(w, h)) == X.rmap(w, St.tsem(ts, h)) : List<&2, U32>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +hk = Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h0}), hw)
          +hr = Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h0}), hw)
          Equal.trans(List<&2, U32>, St.tsem(q, Con{b, X.rmap(w, h)}), St.tsem(q, X.rmap(w, Con{b, h})), X.rmap(w, St.tsem(q, Con{b, h})),
            Equal.cong(U32, List<&2, U32>, z => St.tsem(q, Con{z, X.rmap(w, h)}), b, X.res(w, b), Equal.sym(U32, X.res(w, b), b, Sb.res.byte(w, b, tkL.b(l1, b, hk)))),
            tsem.r(q, l1, l2, Con{b, h0}, hr, w, Con{b, h}))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h0), Hb.tsw(q, l1, l2, St.rep(L, D, h0)), hw)
          Equal.trans(List<&2, U32>, St.tsem(q, St.rep(L, D, X.rmap(w, h))), St.tsem(q, X.rmap(w, St.rep(L, D, h))), X.rmap(w, St.tsem(q, St.rep(L, D, h))),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => St.tsem(q, z), St.rep(L, D, X.rmap(w, h)), X.rmap(w, St.rep(L, D, h)), rep.r(L, D, w, h)),
            tsem.r(q, l1, l2, St.rep(L, D, h0), hr, w, St.rep(L, D, h)))

def bok.r(+bs: List<&2, U32>, +hb: {Dc.bok(bs) == True{} : Bool}, +w: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(bs, X.rmap(w, h)) == X.rmap(w, St.onto(bs, h)) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +h1 = Arr.BP.and.l(U32.is_eq(U32.and(b, 255), b), Dc.bok(t), hb)
      +h2 = Arr.BP.and.r(U32.is_eq(U32.and(b, 255), b), Dc.bok(t), hb)
      +hl = C5r.byte.lt(b, h1)
      Equal.trans(List<&2, U32>, St.onto(t, Con{b, X.rmap(w, h)}), St.onto(t, X.rmap(w, Con{b, h})), X.rmap(w, St.onto(t, Con{b, h})),
        Equal.cong(U32, List<&2, U32>, z => St.onto(t, Con{z, X.rmap(w, h)}), b, X.res(w, b), Equal.sym(U32, X.res(w, b), b, Sb.res.byte(w, b, hl))),
        bok.r(t, h2, w, Con{b, h}))

def bsem.rc(b: St.Blk, +h0: List<&2, U32>, +Q: Nat, +hc: {Dc.okc(b, h0, Q) == True{} : Bool}, +w: List<&2, U32>, +h: List<&2, U32>) -> {St.bsem(b, X.rmap(w, h)) == X.rmap(w, St.bsem(b, h)) : List<&2, U32>}:
  match b:
    case St.BS{+bs}:
      bok.r(bs, Arr.BP.and.l(Dc.bok(bs), Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)), hc), w, h)
    case St.BF{+ts}:
      tsem.r(ts, St.fixlit(), St.fixdst(), h0, hc, w, h)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      tsem.r(ts, lit, dst, h0, Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h0), hc), w, h)

def bsem.r(+b: St.Blk, +h0: List<&2, U32>, +Q: Nat, +hk: {Dc.okb(b, h0, Q) == True{} : Bool}, +w: List<&2, U32>, +h: List<&2, U32>) -> {St.bsem(b, X.rmap(w, h)) == X.rmap(w, St.bsem(b, h)) : List<&2, U32>}:
  +hc = Arr.BP.and.l(Dc.okc(b, h0, Q), St.bx(b), hk)
  bsem.rc(b, h0, Q, hc, w, h)

# Exported: blocks well formed after some history write, after rmap(w, h),
# what they write after h, through rmap(w, ·)
def SEMR(+fs: List<&2, St.Fb>, +h0: List<&2, U32>, +Q: Nat, +hw: {Dc.wfg(fs, h0, Q) == True{} : Bool}, +w: List<&2, U32>, +h: List<&2, U32>) -> {St.sem(fs, X.rmap(w, h)) == X.rmap(w, St.sem(fs, h)) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +ok = Dc.okb(b, h0, Q)
          +c0 = Dc.beq(fin, Dc.isnilF(r))
          +wr = Dc.wfg(r, St.bsem(b, h0), Q)
          +hk = Arr.BP.and.l(ok, Bool.and(c0, wr), hw)
          +hr = Arr.BP.and.r(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))
          Equal.trans(List<&2, U32>, St.sem(r, St.bsem(b, X.rmap(w, h))), St.sem(r, X.rmap(w, St.bsem(b, h))), X.rmap(w, St.sem(r, St.bsem(b, h))),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(r, z), St.bsem(b, X.rmap(w, h)), X.rmap(w, St.bsem(b, h)), bsem.r(b, h0, Q, hk, w, h)),
            SEMR(r, St.bsem(b, h0), Q, hr, w, St.bsem(b, h)))

# Well-formedness over a long history
# -----------------------------------

def and.sw(a: Bool, +x: Bool, +y: Bool, h: {Bool.and(a, x) == True{} : Bool}, hy: {y == True{} : Bool}) -> {Bool.and(a, y) == True{} : Bool}:
  match a:
    case True{}:
      hy
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(False{}, y) == True{} : Bool}, h)

def not.t(c: Bool, +h: {c == False{} : Bool}) -> {Bool.not(c) == True{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.not(True{}) == True{} : Bool}, h)

def tkC.L(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h0) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}:
  +a1 = Nat.is_lt(U32.to_nat(lc), 29n)
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +x = Bool.not(Nat.is_lt(Pk.lenn(h0), St.tdist(dc, dx)))
  +y = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +r1 = Arr.BP.and.r(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))))), hk)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x)))), r1)
  +r3 = Arr.BP.and.r(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))), r2)
  +r4 = Arr.BP.and.r(a4, Bool.and(a5, Bool.and(a6, x)), r3)
  +r5 = Arr.BP.and.r(a5, Bool.and(a6, x), r4)
  +q = Wl.tkC.q(l1, l2, lc, lx, dc, dx, h0, P, eP, hk)
  +hy = not.t(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)), Wl.ge.tr(Pk.lenn(h), P, St.tdist(dc, dx), hl, q))
  and.sw(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))))), Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, y))))), hk,
    and.sw(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x)))), Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, y)))), r1,
      and.sw(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))), Bool.and(a4, Bool.and(a5, Bool.and(a6, y))), r2,
        and.sw(a4, Bool.and(a5, Bool.and(a6, x)), Bool.and(a5, Bool.and(a6, y)), r3,
          and.sw(a5, Bool.and(a6, x), Bool.and(a6, y), r4,
            and.sw(a6, x, y, r5, hy))))))

def tsw.L(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hw: {Hb.tsw(ts, l1, l2, h0) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Hb.tsw(ts, l1, l2, h) == True{} : Bool}:
  match ts:
    case Nil{}:
      hw
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +hr = Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h0}), hw)
          and.sw(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h0}), Hb.tsw(q, l1, l2, Con{b, h}), hw,
            tsw.L(q, l1, l2, Con{b, h0}, Con{b, h}, P, eP, hr, Dc.ge.s(Pk.lenn(h), P, hl)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h0), Hb.tsw(q, l1, l2, St.rep(L, D, h0)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h0), Hb.tsw(q, l1, l2, St.rep(L, D, h0)), hw)
          Eh.and.tt(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), tkC.L(l1, l2, lc, lx, dc, dx, h0, h, P, eP, hk, hl),
            tsw.L(q, l1, l2, St.rep(L, D, h0), St.rep(L, D, h), P, eP, hr, Wl.rep.ge(L, D, h, P, hl)))

def okc.L(b: St.Blk, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hc: {Dc.okc(b, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Dc.okc(b, h, P) == True{} : Bool}:
  match b:
    case St.BS{+bs}:
      hc
    case St.BF{+ts}:
      tsw.L(ts, St.fixlit(), St.fixdst(), h0, h, P, eP, hc, hl)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      and.sw(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, P), Hb.tsw(ts, lit, dst, h0), Hb.tsw(ts, lit, dst, h), hc,
        tsw.L(ts, lit, dst, h0, h, P, eP, Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, P), Hb.tsw(ts, lit, dst, h0), hc), hl))

def okb.L(+b: St.Blk, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Dc.okb(b, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Dc.okb(b, h, P) == True{} : Bool}:
  Eh.and.tt(Dc.okc(b, h, P), St.bx(b), okc.L(b, h0, h, P, eP, Arr.BP.and.l(Dc.okc(b, h0, P), St.bx(b), hk), hl), Arr.BP.and.r(Dc.okc(b, h0, P), St.bx(b), hk))

# a history of at least P stays so
def bsem.L(+b: St.Blk, +h: List<&2, U32>, +P: Nat, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.bsem(b, h)), P) == False{} : Bool}:
  Wl.ge.tr(Pk.lenn(St.bsem(b, h)), Pk.lenn(h), P, Nt.le.nlt(Pk.lenn(h), Pk.lenn(St.bsem(b, h)), Dc.bsem.ge(b, h)), hl)

# Exported: blocks well formed after some history are well formed after
# any history of at least P = 32768 elements
def WFL(+fs: List<&2, St.Fb>, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hw: {Dc.wfg(fs, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Dc.wfg(fs, h, P) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +ok = Dc.okb(b, h0, P)
          +c0 = Dc.beq(fin, Dc.isnilF(r))
          +wr = Dc.wfg(r, St.bsem(b, h0), P)
          +hk = Arr.BP.and.l(ok, Bool.and(c0, wr), hw)
          +h1 = Arr.BP.and.r(ok, Bool.and(c0, wr), hw)
          +hr = Arr.BP.and.r(c0, wr, h1)
          Eh.and.tt(Dc.okb(b, h, P), Bool.and(c0, Dc.wfg(r, St.bsem(b, h), P)), okb.L(b, h0, h, P, eP, hk, hl),
            and.sw(c0, wr, Dc.wfg(r, St.bsem(b, h), P), h1, WFL(r, St.bsem(b, h0), St.bsem(b, h), P, eP, hr, bsem.L(b, h, P, hl))))

# The accept step
# ---------------

# a window of N = 32768 elements, most recent first, is long enough
def wlen(+w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hw: {List.length(&2, U32, w) == N : Nat}, +P: Nat, +eP: {S.p2(15n) == P : Nat}) -> {Nat.is_lt(Pk.lenn(St.onto(w, [])), P) == False{} : Bool}:
  +e1 = Equal.trans(Nat, Pk.lenn(St.onto(w, [])), Nat.add(List.length(&2, U32, w), 0n), N, C5.onto.len(w, []), Equal.trans(Nat, Nat.add(List.length(&2, U32, w), 0n), List.length(&2, U32, w), N, Arr.C4.Nat.add_zero(List.length(&2, U32, w)), hw))
  +e2 = Equal.trans(Nat, Pk.lenn(St.onto(w, [])), N, 32768n, e1, Equal.trans(Nat, N, Nat.mul(128n, 256n), 32768n, Equal.sym(Nat, Nat.mul(128n, 256n), N, hN), Ps.M128()))
  +e3 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(w, [])), P), Nat.is_lt(32768n, P), Nat.is_lt(32768n, S.p2(15n)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), Pk.lenn(St.onto(w, [])), 32768n, e2), Equal.cong(Nat, Bool, z => Nat.is_lt(32768n, z), P, S.p2(15n), Equal.sym(Nat, S.p2(15n), P, eP)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(w, [])), P), Nat.is_lt(32768n, S.p2(15n)), False{}, e3, {==})

# the blocks after a window w of N elements (most recent first) write
# rmap(w, Y), Y their bytes after the markers
def semw(+fs: List<&2, St.Fb>, +h0: List<&2, U32>, +P: Nat, +hw: {Dc.wfg(fs, h0, P) == True{} : Bool}, +w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hl: {List.length(&2, U32, w) == N : Nat})
    -> {St.sem(fs, St.onto(w, [])) == X.rmap(w, St.sem(fs, St.onto(X.marks(N), []))) : List<&2, U32>}:
  +em = Va.marks.res(w, N, hl, Ps.NLE(N, hN))
  +eo = Equal.trans(List<&2, U32>, X.rmap(w, St.onto(X.marks(N), [])), St.onto(X.rmap(w, X.marks(N)), []), St.onto(w, []),
    Equal.sym(List<&2, U32>, St.onto(X.rmap(w, X.marks(N)), X.rmap(w, [])), X.rmap(w, St.onto(X.marks(N), [])), onto.r(w, X.marks(N), [])),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(z, []), X.rmap(w, X.marks(N)), w, em))
  Equal.trans(List<&2, U32>, St.sem(fs, St.onto(w, [])), St.sem(fs, X.rmap(w, St.onto(X.marks(N), []))), X.rmap(w, St.sem(fs, St.onto(X.marks(N), []))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(fs, z), St.onto(w, []), X.rmap(w, St.onto(X.marks(N), [])), Equal.sym(List<&2, U32>, X.rmap(w, St.onto(X.marks(N), [])), St.onto(w, []), eo)),
    SEMR(fs, h0, P, hw, w, St.onto(X.marks(N), [])))

# Exported (lemma B): blocks fs left at a block boundary, well formed after
# the true history A ++ W (W: N = 32768 elements) and writing out2 after
# it, are well formed after each plane Pi and write rmap(Pi, Y) after it,
# and out2 is rmap(W, Y) followed by A, for Y = sem(fs, marks(N)) (most
# recent first)
def ACCEPT(+fs: List<&2, St.Fb>, +A: List<&2, U32>, +W: List<&2, U32>, +out2: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hW: {List.length(&2, U32, W) == N : Nat},
    +hw: {Dc.wfg(fs, St.onto(List.append(&2, U32, A, W), []), P) == True{} : Bool}, +hs: {St.sem(fs, St.onto(List.append(&2, U32, A, W), [])) == St.onto(out2, []) : List<&2, U32>})
    -> {Dc.wfg(fs, St.onto(X.plane1(X.marks_go(N, 0)), []), P) == True{} : Bool}
     & {St.sem(fs, St.onto(X.plane1(X.marks_go(N, 0)), [])) == X.rmap(X.plane1(X.marks_go(N, 0)), St.sem(fs, St.onto(X.marks(N), []))) : List<&2, U32>}
     & {Dc.wfg(fs, St.onto(X.plane2(X.marks_go(N, 0)), []), P) == True{} : Bool}
     & {St.sem(fs, St.onto(X.plane2(X.marks_go(N, 0)), [])) == X.rmap(X.plane2(X.marks_go(N, 0)), St.sem(fs, St.onto(X.marks(N), []))) : List<&2, U32>}
     & {St.onto(out2, []) == Lk.lapp(X.rmap(W, St.sem(fs, St.onto(X.marks(N), []))), St.onto(A, [])) : List<&2, U32>}:
  +H = St.onto(List.append(&2, U32, A, W), [])
  +P1 = X.plane1(X.marks_go(N, 0))
  +P2 = X.plane2(X.marks_go(N, 0))
  +Y = St.sem(fs, St.onto(X.marks(N), []))
  +w1 = WFL(fs, H, St.onto(P1, []), P, eP, hw, wlen(P1, N, hN, Ps.PLEN1(N), P, eP))
  +w2 = WFL(fs, H, St.onto(P2, []), P, eP, hw, wlen(P2, N, hN, Ps.PLEN2(N), P, eP))
  +ww = WFL(fs, H, St.onto(W, []), P, eP, hw, wlen(W, N, hN, hW, P, eP))
  +ext = Eh.sem.ext(fs, St.onto(W, []), St.onto(A, []), P, True{}, Equal.trans(Bool, El.wfc(fs, St.onto(W, []), P, True{}), Dc.wfg(fs, St.onto(W, []), P), True{}, El.wfc.wfg(fs, St.onto(W, []), P), ww))
  +eT = Equal.trans(List<&2, U32>, St.onto(out2, []), St.sem(fs, Lk.lapp(St.onto(W, []), St.onto(A, []))), Lk.lapp(St.sem(fs, St.onto(W, [])), St.onto(A, [])),
    Equal.trans(List<&2, U32>, St.onto(out2, []), St.sem(fs, H), St.sem(fs, Lk.lapp(St.onto(W, []), St.onto(A, []))),
      Equal.sym(List<&2, U32>, St.sem(fs, H), St.onto(out2, []), hs),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(fs, z), H, Lk.lapp(St.onto(W, []), St.onto(A, [])), onto.cat(A, W))),
    ext)
  (w1, semw(fs, H, P, hw, P1, N, hN, Ps.PLEN1(N)), w2, semw(fs, H, P, hw, P2, N, hN, Ps.PLEN2(N)),
   Equal.trans(List<&2, U32>, St.onto(out2, []), Lk.lapp(St.sem(fs, St.onto(W, [])), St.onto(A, [])), Lk.lapp(X.rmap(W, Y), St.onto(A, [])), eT,
     Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(z, St.onto(A, [])), St.sem(fs, St.onto(W, [])), X.rmap(W, Y), semw(fs, H, P, hw, W, N, hN, hW))))
