# Copies stay within the last 32 KiB, for the windowed inflater
# (window.bend keeps only the most recent output, at least its last 32 KiB):
# a distance code's distance is at most 2^15 (tdist.le, a check of the 30
# codes' base + 2^extra on U32), so tokens valid over a history are valid
# over its most recent 2^15 bytes or more (tsw.shrink, tswl.shrink), and
# tokens without the end of block over a longer history give the same
# bytes, the older after them (tswl.ext, as enhist's tsw.ext).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./hblock.bend as Hb
import ./hufflens.bend as Hl
import ./hft.bend as Hf
import ./cs4.bend as Cd
import ./decoder.bend as Dc
import ./enhist.bend as Eh
import ./wcodes.bend as Wc
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# The distance codes
# ------------------

# code k's base plus 2^extra - 1 (its largest distance) is at most 2^15
def wk(+k: Nat) -> Bool:
  U32.is_le(U32.add(D.dist_base(U32.from_nat(k)), U32.sub(U32.shln(1, U32.to_nat(D.dist_extra(U32.from_nat(k)))), 1)), 32768)

def wall(n: Nat, +k: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(wk(k), wall(p, 1n+k))

def wall.at(n: Nat, +k: Nat, +h: {wall(n, k) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, n) == True{} : Bool}) -> {wk(Nat.add(m, k)) == True{} : Bool}:
  match n m:
    case 0n m:
      Nt.nolt0({wk(Nat.add(m, k)) == True{} : Bool}, m, hm)
    case 1n+(+p) 0n:
      Arr.BP.and.l(wk(k), wall(p, 1n+k), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, wk(1n+Nat.add(q, k)), wk(Nat.add(q, 1n+k)), True{}, Equal.cong(Nat, Bool, z => wk(z), 1n+Nat.add(q, k), Nat.add(q, 1n+k), Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), Arr.C4.Nat.add_succ(q, k))),
        wall.at(p, 1n+k, Arr.BP.and.r(wk(k), wall(p, 1n+k), h), q, hm))

def wchk() -> {wall(30n, 0n) == True{} : Bool}:
  {==}

def wkd(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {U32.is_le(U32.add(D.dist_base(dc), U32.sub(U32.shln(1, U32.to_nat(D.dist_extra(dc))), 1)), 32768) == True{} : Bool}:
  +k = U32.to_nat(dc)
  +w = Equal.trans(Bool, wk(k), wk(Nat.add(k, 0n)), True{}, Equal.cong(Nat, Bool, z => wk(z), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k))),
    wall.at(30n, 0n, wchk(), k, h))
  Equal.trans(Bool, U32.is_le(U32.add(D.dist_base(dc), U32.sub(U32.shln(1, U32.to_nat(D.dist_extra(dc))), 1)), 32768), wk(k), True{},
    Equal.cong(U32, Bool, u => U32.is_le(U32.add(D.dist_base(u), U32.sub(U32.shln(1, U32.to_nat(D.dist_extra(u))), 1)), 32768), dc, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), dc, Nt.fn.tn(dc))),
    w)

# a <= b <= c, as not-less-than
def ge.tr(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == False{} : Bool}, +h2: {Nat.is_lt(b, c) == False{} : Bool}) -> {Nat.is_lt(a, c) == False{} : Bool}:
  Nt.le.flip(c, a, Nt.le.trans(c, b, a, Nt.nlt.le(c, b, h2), Nt.nlt.le(b, a, h1)))

# 1 + (x - 1) is x, for x >= 1
def sub1(+x: Nat, +h: {Nat.is_lt(x, 1n) == False{} : Bool}) -> {1n+Nat.sub(x, 1n) == x : Nat}:
  Hl.add_sub(1n, x, h)

# Exported: a distance is at most 2^15
def tdist.le(+dc: U32, +dx: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hd: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}) -> {Nat.is_lt(P, St.tdist(dc, dx)) == False{} : Bool}:
  +B = U32.to_nat(D.dist_base(dc))
  +E = U32.to_nat(D.dist_extra(dc))
  +X = U32.to_nat(dx)
  +sh = U32.shln(1, E)
  +Sv = U32.to_nat(sh)
  +S1 = Nat.sub(Sv, 1n)
  +A = U32.add(D.dist_base(dc), U32.sub(sh, 1))
  +e15 = Equal.trans(Nat, Arr.AR.P2(15n), S.p2(15n), P, Hl.PP(15n), eP)
  +hE14 = Cd.DEb(dc, hd)
  +pw = Hf.pwv(E, Arr.BP.lt.trans(E, 14n, 32n, hE14, {==}))
  +eS = Equal.trans(Nat, Sv, Arr.AR.P2(E), S.p2(E), pw, Hl.PP(E))
  +hpos = Nt.le.flip(1n, Sv, Nt.le.rwb(1n, Arr.AR.P2(E), Sv, Equal.sym(Nat, Sv, Arr.AR.P2(E), pw), Nt.UL(E, 1n)))
  +hSP = Nt.lt.rw(Sv, Arr.AR.P2(E), P, pw,
    Nt.lt.sub2(Arr.AR.P2(E), P, Arr.AR.P2(15n), Equal.sym(Nat, Arr.AR.P2(15n), P, e15), Arr.AR.p2.lt(E, 15n, Arr.BP.lt.trans(E, 14n, 15n, hE14, {==}))))
  +eSub = Arr.BP.U.sub(sh, 1, hpos)
  +hS1P = Nt.lt.rw(U32.to_nat(U32.sub(sh, 1)), S1, P, eSub, Hf.sublt(Sv, 1n, P, hSP))
  +hu = Hl.SB(B, U32.to_nat(U32.sub(sh, 1)), 15n, 32n, P, eP, Arr.V.Lt.asym(B, P, Cd.DBb(dc, P, eP, hd)), Arr.V.Lt.asym(U32.to_nat(U32.sub(sh, 1)), P, hS1P), {==})
  +eA = Equal.trans(Nat, U32.to_nat(A), Nat.add(B, U32.to_nat(U32.sub(sh, 1))), Nat.add(B, S1), Arr.BP.U.add(D.dist_base(dc), U32.sub(sh, 1), hu),
    Equal.cong(Nat, Nat, z => Nat.add(B, z), U32.to_nat(U32.sub(sh, 1)), S1, eSub))
  +hle = Equal.trans(Bool, Nat.is_le(U32.to_nat(A), P), Nat.is_le(U32.to_nat(A), U32.to_nat(32768)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(A), z), P, U32.to_nat(32768), Equal.sym(Nat, U32.to_nat(32768), P, Hl.e32768(P, eP))),
    Hl.u.le(A, 32768, wkd(dc, hd)))
  +hnl = Hl.not.t(Nat.is_lt(P, U32.to_nat(A)), Equal.trans(Bool, Bool.not(Nat.is_lt(P, U32.to_nat(A))), Nat.is_le(U32.to_nat(A), P), True{}, Equal.sym(Bool, Nat.is_le(U32.to_nat(A), P), Bool.not(Nat.is_lt(P, U32.to_nat(A))), Arr.V.Le.lt(U32.to_nat(A), P)), hle))
  +hnl2 = Equal.trans(Bool, Nat.is_lt(P, Nat.add(B, S1)), Nat.is_lt(P, U32.to_nat(A)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), Nat.add(B, S1), U32.to_nat(A), Equal.sym(Nat, U32.to_nat(A), Nat.add(B, S1), eA)), hnl)
  +hxS = Nt.lt.sub2(X, 1n+S1, S.p2(E), Equal.trans(Nat, 1n+S1, Sv, S.p2(E), sub1(Sv, hpos), eS), hx)
  +hBX = Nt.le.flip(Nat.add(B, X), Nat.add(B, S1), Nt.add.le.r(B, X, S1, hxS))
  ge.tr(P, Nat.add(B, S1), Nat.add(B, X), hnl2, hBX)

# a copy token's distance is at most 2^15
def tkC.q(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Nat.is_lt(P, St.tdist(dc, dx)) == False{} : Bool}:
  +a1 = Nat.is_lt(U32.to_nat(lc), 29n)
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +x = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +r1 = Arr.BP.and.r(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))))), hk)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x)))), r1)
  +r3 = Arr.BP.and.r(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))), r2)
  +hd = Arr.BP.and.l(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x)))), r1)
  +hx = Arr.BP.and.l(a4, Bool.and(a5, Bool.and(a6, x)), r3)
  tdist.le(dc, dx, P, eP, hd, hx)

# Shorter histories
# -----------------

# a copy token valid over a history is valid over its most recent 2^15
# bytes or more
def tkC.shr(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +g: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hh: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)) == True{} : Bool}) -> {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}:
  +x = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +y = Bool.not(Nat.is_lt(Pk.lenn(Lk.lapp(h, g)), St.tdist(dc, dx)))
  +hx = Eh.not.f(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)), ge.tr(Pk.lenn(h), P, St.tdist(dc, dx), hh, tkC.q(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g), P, eP, hk)))
  +hy = Eh.not.f(Nat.is_lt(Pk.lenn(Lk.lapp(h, g)), St.tdist(dc, dx)), Eh.tkC.le(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g), hk))
  Equal.trans(Bool, Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), True{},
    Equal.cong(Bool, Bool, z => Bool.and(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), z)))))), x, y, Equal.trans(Bool, x, True{}, y, hx, Equal.sym(Bool, y, True{}, hy))),
    hk)

# a copy only grows the history
def rep.ge(L: Nat, +D: Nat, +h: List<&2, U32>, +Q: Nat, +hh: {Nat.is_lt(Pk.lenn(h), Q) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.rep(L, D, h)), Q) == False{} : Bool}:
  match L:
    case 0n:
      hh
    case 1n+(+p):
      rep.ge(p, D, Con{St.back(h, D), h}, Q, Dc.ge.s(Pk.lenn(h), Q, hh))

# the copy over the longer history is the copy over the shorter, the older
# bytes after it
def rep.q(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +g: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hh: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)) == True{} : Bool}) -> {St.rep(St.tlen(lc, lx), St.tdist(dc, dx), Lk.lapp(h, g)) == Lk.lapp(St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h), g) : List<&2, U32>}:
  Eh.rep.ext(St.tlen(lc, lx), St.tdist(dc, dx), h, g, ge.tr(Pk.lenn(h), P, St.tdist(dc, dx), hh, tkC.q(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g), P, eP, hk)))

# Exported: tokens valid over a history are valid over its most recent
# 2^15 bytes or more
def tsw.shrink(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +g: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hh: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}, +hw: {Hb.tsw(ts, l1, l2, Lk.lapp(h, g)) == True{} : Bool}) -> {Hb.tsw(ts, l1, l2, h) == True{} : Bool}:
  match ts:
    case Nil{}:
      hw
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Eh.and.tt(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, Lk.lapp(h, g)}), hw),
            tsw.shrink(q, l1, l2, Con{b, h}, g, P, eP, Dc.ge.s(Pk.lenn(h), P, hh), Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, Lk.lapp(h, g)}), hw)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), Hb.tsw(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), Hb.tsw(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), hw)
          +hr2 = Equal.trans(Bool, Hb.tsw(q, l1, l2, Lk.lapp(St.rep(L, D, h), g)), Hb.tsw(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hb.tsw(q, l1, l2, z), Lk.lapp(St.rep(L, D, h), g), St.rep(L, D, Lk.lapp(h, g)), Equal.sym(List<&2, U32>, St.rep(L, D, Lk.lapp(h, g)), Lk.lapp(St.rep(L, D, h), g), rep.q(l1, l2, lc, lx, dc, dx, h, g, P, eP, hh, hk))),
            hr)
          Eh.and.tt(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), tkC.shr(l1, l2, lc, lx, dc, dx, h, g, P, eP, hh, hk),
            tsw.shrink(q, l1, l2, St.rep(L, D, h), g, P, eP, rep.ge(L, D, h, P, hh), hr2))

# Exported: the same without the end of block (wcodes' tswl)
def tswl.shrink(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +g: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hh: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}, +hw: {Wc.tswl(ts, l1, l2, Lk.lapp(h, g)) == True{} : Bool}) -> {Wc.tswl(ts, l1, l2, h) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Eh.and.tt(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h}), Arr.BP.and.l(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, Lk.lapp(h, g)}), hw),
            tswl.shrink(q, l1, l2, Con{b, h}, g, P, eP, Dc.ge.s(Pk.lenn(h), P, hh), Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, Lk.lapp(h, g)}), hw)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), Wc.tswl(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), Wc.tswl(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), hw)
          +hr2 = Equal.trans(Bool, Wc.tswl(q, l1, l2, Lk.lapp(St.rep(L, D, h), g)), Wc.tswl(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Wc.tswl(q, l1, l2, z), Lk.lapp(St.rep(L, D, h), g), St.rep(L, D, Lk.lapp(h, g)), Equal.sym(List<&2, U32>, St.rep(L, D, Lk.lapp(h, g)), Lk.lapp(St.rep(L, D, h), g), rep.q(l1, l2, lc, lx, dc, dx, h, g, P, eP, hh, hk))),
            hr)
          Eh.and.tt(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(L, D, h)), tkC.shr(l1, l2, lc, lx, dc, dx, h, g, P, eP, hh, hk),
            tswl.shrink(q, l1, l2, St.rep(L, D, h), g, P, eP, rep.ge(L, D, h, P, hh), hr2))

# Exported: tokens without the end of block over a longer history give the
# same bytes, the older after them (enhist's tsw.ext for tswl)
def tswl.ext(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +g: List<&2, U32>, +hw: {Wc.tswl(ts, l1, l2, h) == True{} : Bool}) -> {St.tsem(ts, Lk.lapp(h, g)) == Lk.lapp(St.tsem(ts, h), g) : List<&2, U32>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tswl.ext(q, l1, l2, Con{b, h}, g, Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h}), hw))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(L, D, h)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(L, D, h)), hw)
          Equal.trans(List<&2, U32>, St.tsem(q, St.rep(L, D, Lk.lapp(h, g))), St.tsem(q, Lk.lapp(St.rep(L, D, h), g)), Lk.lapp(St.tsem(q, St.rep(L, D, h)), g),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => St.tsem(q, z), St.rep(L, D, Lk.lapp(h, g)), Lk.lapp(St.rep(L, D, h), g), Eh.rep.ext(L, D, h, g, Eh.tkC.le(l1, l2, lc, lx, dc, dx, h, hk))),
            tswl.ext(q, l1, l2, St.rep(L, D, h), g, hr))
