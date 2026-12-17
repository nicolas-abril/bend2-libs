# A gzip member's part of the history. The checked decoder takes a copy
# only within the member (distance + mfl <= pos, mfl where the member
# starts in the window, or as far back as 32768 bytes); the run invariant
# (whuf's GI) says the model is well formed after the window's last
# |os| - mfl bytes too (mwm). A model's well-formedness depends only on
# the history's length: hz(k), k zeros, stands for any k bytes (mwf.G:
# a longer history; mwf.L: one of 32768 bytes or more).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./hblock.bend as Hb
import ./hdyn.bend as Hy
import ./decoder.bend as Dc
import ./enhist.bend as Eh
import ./wloc.bend as Wl
import ./wmodel.bend as Wm
import ./hdec.bend as Hdc
import ./tables.bend as Tb
import ./reader.bend as Rd
import ../deflate.bend as D
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# k bytes of history
def hz(+k: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+j:
      Con{0, hz(j)}

def hz.len(k: Nat) -> {Pk.lenn(hz(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(hz(j)), j, hz.len(j))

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

def nlt.self(+x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  Nt.le.nlt(x, x, Nt.lt.self(x))

# the same bytes in front of two histories keep their order
def ltaddl(L: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(L, a), Nat.add(L, b)) == Nat.is_lt(a, b) : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+k:
      ltaddl(k, a, b)

def rep.lt(+L: Nat, +D: Nat, +h: List<&2, U32>, +h0: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(St.rep(L, D, h)), Pk.lenn(St.rep(L, D, h0))) == Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.rep(L, D, h)), Pk.lenn(St.rep(L, D, h0))), Nat.is_lt(Nat.add(L, Pk.lenn(h)), Nat.add(L, Pk.lenn(h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)),
    Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.rep(L, D, h)), Pk.lenn(St.rep(L, D, h0))), Nat.is_lt(Nat.add(L, Pk.lenn(h)), Pk.lenn(St.rep(L, D, h0))), Nat.is_lt(Nat.add(L, Pk.lenn(h)), Nat.add(L, Pk.lenn(h0))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(St.rep(L, D, h0))), Pk.lenn(St.rep(L, D, h)), Nat.add(L, Pk.lenn(h)), Hb.rep.len(L, D, h)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, Pk.lenn(h)), z), Pk.lenn(St.rep(L, D, h0)), Nat.add(L, Pk.lenn(h0)), Hb.rep.len(L, D, h0))),
    ltaddl(L, Pk.lenn(h), Pk.lenn(h0)))

# tokens put the same number of bytes onto any history
def tsem.lt(ts: List<&2, St.Tk>, +h: List<&2, U32>, +h0: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(St.tsem(ts, h)), Pk.lenn(St.tsem(ts, h0))) == Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsem.lt(q, Con{b, h}, Con{b, h0})
        case St.TC{+lc, +lx, +dc, +dx}:
          Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.tsem(q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h))), Pk.lenn(St.tsem(q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h0)))),
            Nat.is_lt(Pk.lenn(St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), Pk.lenn(St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)),
            tsem.lt(q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h0)),
            rep.lt(St.tlen(lc, lx), St.tdist(dc, dx), h, h0))

# Exported: c more bytes of history, c more after the tokens
def tsem.add(ts: List<&2, St.Tk>, +h: List<&2, U32>, +h0: List<&2, U32>, +c: Nat, +e: {Pk.lenn(h) == Nat.add(Pk.lenn(h0), c) : Nat}) -> {Pk.lenn(St.tsem(ts, h)) == Nat.add(Pk.lenn(St.tsem(ts, h0)), c) : Nat}:
  match ts:
    case Nil{}:
      e
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsem.add(q, Con{b, h}, Con{b, h0}, c, Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(h), Nat.add(Pk.lenn(h0), c), e))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +e2 : {Pk.lenn(St.rep(L, D, h)) == Nat.add(Pk.lenn(St.rep(L, D, h0)), c) : Nat} = Equal.trans(Nat, Pk.lenn(St.rep(L, D, h)), Nat.add(L, Pk.lenn(h)), Nat.add(Pk.lenn(St.rep(L, D, h0)), c), Hb.rep.len(L, D, h),
            Equal.trans(Nat, Nat.add(L, Pk.lenn(h)), Nat.add(L, Nat.add(Pk.lenn(h0), c)), Nat.add(Pk.lenn(St.rep(L, D, h0)), c),
              Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(h), Nat.add(Pk.lenn(h0), c), e),
              Equal.trans(Nat, Nat.add(L, Nat.add(Pk.lenn(h0), c)), Nat.add(Nat.add(L, Pk.lenn(h0)), c), Nat.add(Pk.lenn(St.rep(L, D, h0)), c),
                Equal.sym(Nat, Nat.add(Nat.add(L, Pk.lenn(h0)), c), Nat.add(L, Nat.add(Pk.lenn(h0), c)), Arr.C4.Nat.add_assoc(L, Pk.lenn(h0), c)),
                Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(L, Pk.lenn(h0)), Pk.lenn(St.rep(L, D, h0)), Equal.sym(Nat, Pk.lenn(St.rep(L, D, h0)), Nat.add(L, Pk.lenn(h0)), Hb.rep.len(L, D, h0))))))
          tsem.add(q, St.rep(L, D, h), St.rep(L, D, h0), c, e2)

# Exported: as tsem.add, for a stored block's bytes
def onto.add(+bs: List<&2, U32>, +h: List<&2, U32>, +h0: List<&2, U32>, +c: Nat, +e: {Pk.lenn(h) == Nat.add(Pk.lenn(h0), c) : Nat}) -> {Pk.lenn(St.onto(bs, h)) == Nat.add(Pk.lenn(St.onto(bs, h0)), c) : Nat}:
  +B = St.lenb(bs)
  Equal.trans(Nat, Pk.lenn(St.onto(bs, h)), Nat.add(B, Pk.lenn(h)), Nat.add(Pk.lenn(St.onto(bs, h0)), c), Dc.onto.len(bs, h),
    Equal.trans(Nat, Nat.add(B, Pk.lenn(h)), Nat.add(B, Nat.add(Pk.lenn(h0), c)), Nat.add(Pk.lenn(St.onto(bs, h0)), c),
      Equal.cong(Nat, Nat, z => Nat.add(B, z), Pk.lenn(h), Nat.add(Pk.lenn(h0), c), e),
      Equal.trans(Nat, Nat.add(B, Nat.add(Pk.lenn(h0), c)), Nat.add(Nat.add(B, Pk.lenn(h0)), c), Nat.add(Pk.lenn(St.onto(bs, h0)), c),
        Equal.sym(Nat, Nat.add(Nat.add(B, Pk.lenn(h0)), c), Nat.add(B, Nat.add(Pk.lenn(h0), c)), Arr.C4.Nat.add_assoc(B, Pk.lenn(h0), c)),
        Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(B, Pk.lenn(h0)), Pk.lenn(St.onto(bs, h0)), Equal.sym(Nat, Pk.lenn(St.onto(bs, h0)), Nat.add(B, Pk.lenn(h0)), Dc.onto.len(bs, h0))))))

def onto.lt(+bs: List<&2, U32>, +h: List<&2, U32>, +h0: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(St.onto(bs, h)), Pk.lenn(St.onto(bs, h0))) == Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) : Bool}:
  +B = St.lenb(bs)
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(bs, h)), Pk.lenn(St.onto(bs, h0))), Nat.is_lt(Nat.add(B, Pk.lenn(h)), Nat.add(B, Pk.lenn(h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)),
    Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(bs, h)), Pk.lenn(St.onto(bs, h0))), Nat.is_lt(Nat.add(B, Pk.lenn(h)), Pk.lenn(St.onto(bs, h0))), Nat.is_lt(Nat.add(B, Pk.lenn(h)), Nat.add(B, Pk.lenn(h0))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(St.onto(bs, h0))), Pk.lenn(St.onto(bs, h)), Nat.add(B, Pk.lenn(h)), Dc.onto.len(bs, h)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B, Pk.lenn(h)), z), Pk.lenn(St.onto(bs, h0)), Nat.add(B, Pk.lenn(h0)), Dc.onto.len(bs, h0))),
    ltaddl(B, Pk.lenn(h), Pk.lenn(h0)))

def bsem.lt(+b: St.Blk, +h: List<&2, U32>, +h0: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(St.bsem(b, h)), Pk.lenn(St.bsem(b, h0))) == Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) : Bool}:
  match b:
    case St.BS{+bs}:
      onto.lt(bs, h, h0)
    case St.BF{+ts}:
      tsem.lt(ts, h, h0)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      tsem.lt(ts, h, h0)

# A longer history
# ----------------

def tkC.G(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h0: List<&2, U32>, +h: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h0) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) == False{} : Bool}) -> {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}:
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
  +hx = Tb.not.t(Nat.is_lt(Pk.lenn(h0), St.tdist(dc, dx)), Arr.BP.and.r(a6, x, r5))
  +hy = not.t(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)), Wl.ge.tr(Pk.lenn(h), Pk.lenn(h0), St.tdist(dc, dx), hl, hx))
  and.sw(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))))), Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, y))))), hk,
    and.sw(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x)))), Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, y)))), r1,
      and.sw(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))), Bool.and(a4, Bool.and(a5, Bool.and(a6, y))), r2,
        and.sw(a4, Bool.and(a5, Bool.and(a6, x)), Bool.and(a5, Bool.and(a6, y)), r3,
          and.sw(a5, Bool.and(a6, x), Bool.and(a6, y), r4,
            and.sw(a6, x, y, r5, hy))))))

def tsw.G(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h0: List<&2, U32>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h0) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) == False{} : Bool}) -> {Hb.tsw(ts, l1, l2, h) == True{} : Bool}:
  match ts:
    case Nil{}:
      hw
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +hr = Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h0}), hw)
          and.sw(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h0}), Hb.tsw(q, l1, l2, Con{b, h}), hw,
            tsw.G(q, l1, l2, Con{b, h0}, Con{b, h}, hr, hl))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h0), Hb.tsw(q, l1, l2, St.rep(L, D, h0)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h0), Hb.tsw(q, l1, l2, St.rep(L, D, h0)), hw)
          Eh.and.tt(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), tkC.G(l1, l2, lc, lx, dc, dx, h0, h, hk, hl),
            tsw.G(q, l1, l2, St.rep(L, D, h0), St.rep(L, D, h), hr, Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.rep(L, D, h)), Pk.lenn(St.rep(L, D, h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)), False{}, rep.lt(L, D, h, h0), hl)))

def okc.G(b: St.Blk, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +hc: {Dc.okc(b, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) == False{} : Bool}) -> {Dc.okc(b, h, P) == True{} : Bool}:
  match b:
    case St.BS{+bs}:
      hc
    case St.BF{+ts}:
      tsw.G(ts, St.fixlit(), St.fixdst(), h0, h, hc, hl)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      and.sw(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, P), Hb.tsw(ts, lit, dst, h0), Hb.tsw(ts, lit, dst, h), hc,
        tsw.G(ts, lit, dst, h0, h, Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, P), Hb.tsw(ts, lit, dst, h0), hc), hl))

def okb.G(+b: St.Blk, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +hk: {Dc.okb(b, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) == False{} : Bool}) -> {Dc.okb(b, h, P) == True{} : Bool}:
  Eh.and.tt(Dc.okc(b, h, P), St.bx(b), okc.G(b, h0, h, P, Arr.BP.and.l(Dc.okc(b, h0, P), St.bx(b), hk), hl), Arr.BP.and.r(Dc.okc(b, h0, P), St.bx(b), hk))

def wfg.G(+fs: List<&2, St.Fb>, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +hw: {Dc.wfg(fs, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) == False{} : Bool}) -> {Dc.wfg(fs, h, P) == True{} : Bool}:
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
          Eh.and.tt(Dc.okb(b, h, P), Bool.and(c0, Dc.wfg(r, St.bsem(b, h), P)), okb.G(b, h0, h, P, hk, hl),
            and.sw(c0, wr, Dc.wfg(r, St.bsem(b, h), P), h1, wfg.G(r, St.bsem(b, h0), St.bsem(b, h), P, hr,
              Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.bsem(b, h)), Pk.lenn(St.bsem(b, h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)), False{}, bsem.lt(b, h, h0), hl))))

# Exported: a model well formed after h0 is so after any history as long
def mwf.G(+m: Wm.Mp, +h0: List<&2, U32>, +h: List<&2, U32>, +Q: Nat, +hw: {Wm.mwf(m, h0, Q) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)) == False{} : Bool}) -> {Wm.mwf(m, h, Q) == True{} : Bool}:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      wfg.G(fs, h0, h, Q, hw, hl)
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      +B = Dc.beq(fin, Dc.isnilF(fs))
      +w1 = Arr.BP.and.l(Hb.tsw(ts, l1, l2, h0), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h0), Q)), hw)
      +w2 = Arr.BP.and.r(Hb.tsw(ts, l1, l2, h0), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h0), Q)), hw)
      Eh.and.tt(Hb.tsw(ts, l1, l2, h), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h), Q)), tsw.G(ts, l1, l2, h0, h, w1, hl),
        and.sw(B, Dc.wfg(fs, St.tsem(ts, h0), Q), Dc.wfg(fs, St.tsem(ts, h), Q), w2, wfg.G(fs, St.tsem(ts, h0), St.tsem(ts, h), Q, Arr.BP.and.r(B, Dc.wfg(fs, St.tsem(ts, h0), Q), w2),
          Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.tsem(ts, h)), Pk.lenn(St.tsem(ts, h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)), False{}, tsem.lt(ts, h, h0), hl))))
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      +B = Dc.beq(fin, Dc.isnilF(fs))
      +w1 = Arr.BP.and.l(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h0), Q)), hw)
      +w2 = Arr.BP.and.r(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h0), Q)), hw)
      Eh.and.tt(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h), Q)), w1,
        and.sw(B, Dc.wfg(fs, St.onto(bs, h0), Q), Dc.wfg(fs, St.onto(bs, h), Q), w2, wfg.G(fs, St.onto(bs, h0), St.onto(bs, h), Q, Arr.BP.and.r(B, Dc.wfg(fs, St.onto(bs, h0), Q), w2),
          Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(bs, h)), Pk.lenn(St.onto(bs, h0))), Nat.is_lt(Pk.lenn(h), Pk.lenn(h0)), False{}, onto.lt(bs, h, h0), hl))))

# A history of 32768 bytes or more
# --------------------------------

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

def ge.grow(+h: List<&2, U32>, +h2: List<&2, U32>, +P: Nat, +hg: {Nat.is_lt(Pk.lenn(h), 1n+Pk.lenn(h2)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(h2), P) == False{} : Bool}:
  Wl.ge.tr(Pk.lenn(h2), Pk.lenn(h), P, Nt.le.nlt(Pk.lenn(h), Pk.lenn(h2), hg), hl)

def wfg.L(+fs: List<&2, St.Fb>, +h0: List<&2, U32>, +h: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hw: {Dc.wfg(fs, h0, P) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), P) == False{} : Bool}) -> {Dc.wfg(fs, h, P) == True{} : Bool}:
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
            and.sw(c0, wr, Dc.wfg(r, St.bsem(b, h), P), h1, wfg.L(r, St.bsem(b, h0), St.bsem(b, h), P, eP, hr, ge.grow(h, St.bsem(b, h), P, Dc.bsem.ge(b, h), hl))))

# Exported: a model well formed after some history is so after any of
# 32768 bytes or more
def mwf.L(+m: Wm.Mp, +h0: List<&2, U32>, +h: List<&2, U32>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +hw: {Wm.mwf(m, h0, Q) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(h), Q) == False{} : Bool}) -> {Wm.mwf(m, h, Q) == True{} : Bool}:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      wfg.L(fs, h0, h, Q, eQ, hw, hl)
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      +B = Dc.beq(fin, Dc.isnilF(fs))
      +w1 = Arr.BP.and.l(Hb.tsw(ts, l1, l2, h0), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h0), Q)), hw)
      +w2 = Arr.BP.and.r(Hb.tsw(ts, l1, l2, h0), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h0), Q)), hw)
      Eh.and.tt(Hb.tsw(ts, l1, l2, h), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h), Q)), tsw.L(ts, l1, l2, h0, h, Q, eQ, w1, hl),
        and.sw(B, Dc.wfg(fs, St.tsem(ts, h0), Q), Dc.wfg(fs, St.tsem(ts, h), Q), w2, wfg.L(fs, St.tsem(ts, h0), St.tsem(ts, h), Q, eQ, Arr.BP.and.r(B, Dc.wfg(fs, St.tsem(ts, h0), Q), w2),
          ge.grow(h, St.tsem(ts, h), Q, Hb.tsem.ge(ts, h), hl))))
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      +B = Dc.beq(fin, Dc.isnilF(fs))
      +w1 = Arr.BP.and.l(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h0), Q)), hw)
      +w2 = Arr.BP.and.r(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h0), Q)), hw)
      Eh.and.tt(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h), Q)), w1,
        and.sw(B, Dc.wfg(fs, St.onto(bs, h0), Q), Dc.wfg(fs, St.onto(bs, h), Q), w2, wfg.L(fs, St.onto(bs, h0), St.onto(bs, h), Q, eQ, Arr.BP.and.r(B, Dc.wfg(fs, St.onto(bs, h0), Q), w2),
          ge.grow(h, St.onto(bs, h), Q, Dc.bsem.ge(St.BS{bs}, h), hl))))

# The member's part
# -----------------

# Exported: the window os holds mfl bytes before the member's part, and
# the model is well formed after that part alone
def mwm(+m: Wm.Mp, +os: List<&2, U32>, +mfl: U32, +Q: Nat) -> Bool:
  Bool.and(Bool.not(Nat.is_lt(Pk.lenn(os), U32.to_nat(mfl))), Wm.mwf(m, hz(Nat.sub(Pk.lenn(os), U32.to_nat(mfl))), Q))

# the member's part as a history Mo: |os| = |Mo| + mfl
def MO(+os: List<&2, U32>, +mfl: U32) -> List<&2, U32>:
  hz(Nat.sub(Pk.lenn(os), U32.to_nat(mfl)))

def MO.ge(+m: Wm.Mp, +os: List<&2, U32>, +mfl: U32, +Q: Nat, +h: {mwm(m, os, mfl, Q) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), U32.to_nat(mfl)) == False{} : Bool}:
  Tb.not.t(Nat.is_lt(Pk.lenn(os), U32.to_nat(mfl)), Arr.BP.and.l(Bool.not(Nat.is_lt(Pk.lenn(os), U32.to_nat(mfl))), Wm.mwf(m, MO(os, mfl), Q), h))

# Exported: the model is well formed after Mo
def MO.w(+m: Wm.Mp, +os: List<&2, U32>, +mfl: U32, +Q: Nat, +h: {mwm(m, os, mfl, Q) == True{} : Bool}) -> {Wm.mwf(m, MO(os, mfl), Q) == True{} : Bool}:
  Arr.BP.and.r(Bool.not(Nat.is_lt(Pk.lenn(os), U32.to_nat(mfl))), Wm.mwf(m, MO(os, mfl), Q), h)

def subadd(+a: Nat, +c: Nat, +h: {Nat.is_lt(a, c) == False{} : Bool}) -> {a == Nat.add(Nat.sub(a, c), c) : Nat}:
  Equal.trans(Nat, a, Nat.add(c, Nat.sub(a, c)), Nat.add(Nat.sub(a, c), c), Equal.sym(Nat, Nat.add(c, Nat.sub(a, c)), a, Rd.add.sub(c, a, Nt.nlt.le(c, a, h))), Nt.add.comm(c, Nat.sub(a, c)))

# Exported: |os| = |Mo| + mfl
def MO.l(+m: Wm.Mp, +os: List<&2, U32>, +mfl: U32, +Q: Nat, +h: {mwm(m, os, mfl, Q) == True{} : Bool}) -> {Pk.lenn(os) == Nat.add(Pk.lenn(MO(os, mfl)), U32.to_nat(mfl)) : Nat}:
  +k = Nat.sub(Pk.lenn(os), U32.to_nat(mfl))
  Equal.trans(Nat, Pk.lenn(os), Nat.add(k, U32.to_nat(mfl)), Nat.add(Pk.lenn(MO(os, mfl)), U32.to_nat(mfl)), subadd(Pk.lenn(os), U32.to_nat(mfl), MO.ge(m, os, mfl, Q, h)),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(mfl)), k, Pk.lenn(MO(os, mfl)), Equal.sym(Nat, Pk.lenn(MO(os, mfl)), k, hz.len(k))))

# Exported: the member's part again, after a step that keeps the window
# (hg: os2 no shorter) and leaves a model well formed after some history
# Y as long as the part (|os2| = |Y| + mfl)
def MWM(+m2: Wm.Mp, +os2: List<&2, U32>, +mfl: U32, +Q: Nat, +Y: List<&2, U32>, +eY: {Pk.lenn(os2) == Nat.add(Pk.lenn(Y), U32.to_nat(mfl)) : Nat}, +w: {Wm.mwf(m2, Y, Q) == True{} : Bool}) -> {mwm(m2, os2, mfl, Q) == True{} : Bool}:
  +k = Nat.sub(Pk.lenn(os2), U32.to_nat(mfl))
  +ek : {k == Pk.lenn(Y) : Nat} = Equal.trans(Nat, k, Nat.sub(Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), U32.to_nat(mfl)), Pk.lenn(Y),
    Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(mfl)), Pk.lenn(os2), Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), Equal.trans(Nat, Pk.lenn(os2), Nat.add(Pk.lenn(Y), U32.to_nat(mfl)), Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), eY, Nt.add.comm(Pk.lenn(Y), U32.to_nat(mfl)))),
    Hdc.sub.add(U32.to_nat(mfl), Pk.lenn(Y)))
  +el : {Nat.is_lt(Pk.lenn(hz(k)), Pk.lenn(Y)) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(Pk.lenn(hz(k)), Pk.lenn(Y)), Nat.is_lt(Pk.lenn(Y), Pk.lenn(Y)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(Y)), Pk.lenn(hz(k)), Pk.lenn(Y), Equal.trans(Nat, Pk.lenn(hz(k)), k, Pk.lenn(Y), hz.len(k), ek)), nlt.self(Pk.lenn(Y)))
  +ge : {Nat.is_lt(Pk.lenn(os2), U32.to_nat(mfl)) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os2), U32.to_nat(mfl)), Nat.is_lt(Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), U32.to_nat(mfl)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(mfl)), Pk.lenn(os2), Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), Equal.trans(Nat, Pk.lenn(os2), Nat.add(Pk.lenn(Y), U32.to_nat(mfl)), Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), eY, Nt.add.comm(Pk.lenn(Y), U32.to_nat(mfl)))),
    Nt.le.nlt(U32.to_nat(mfl), Nat.add(U32.to_nat(mfl), Pk.lenn(Y)), Nt.le.addr(U32.to_nat(mfl), Pk.lenn(Y))))
  Eh.and.tt(Bool.not(Nat.is_lt(Pk.lenn(os2), U32.to_nat(mfl))), Wm.mwf(m2, hz(k), Q), not.t(Nat.is_lt(Pk.lenn(os2), U32.to_nat(mfl)), ge), mwf.G(m2, Y, hz(k), Q, w, el))

# Exported: MWM after tokens us (the model's history Y = tsem(us, Mo))
def MWM.ts(+m: Wm.Mp, +m2: Wm.Mp, +us: List<&2, St.Tk>, +os: List<&2, U32>, +mfl: U32, +Q: Nat, +h: {mwm(m, os, mfl, Q) == True{} : Bool}, +w: {Wm.mwf(m2, St.tsem(us, MO(os, mfl)), Q) == True{} : Bool}) -> {mwm(m2, St.tsem(us, os), mfl, Q) == True{} : Bool}:
  MWM(m2, St.tsem(us, os), mfl, Q, St.tsem(us, MO(os, mfl)), tsem.add(us, os, MO(os, mfl), U32.to_nat(mfl), MO.l(m, os, mfl, Q, h)), w)

# Exported: MWM after bytes bs (Y = onto(bs, Mo))
def MWM.on(+m: Wm.Mp, +m2: Wm.Mp, +bs: List<&2, U32>, +os: List<&2, U32>, +mfl: U32, +Q: Nat, +h: {mwm(m, os, mfl, Q) == True{} : Bool}, +w: {Wm.mwf(m2, St.onto(bs, MO(os, mfl)), Q) == True{} : Bool}) -> {mwm(m2, St.onto(bs, os), mfl, Q) == True{} : Bool}:
  MWM(m2, St.onto(bs, os), mfl, Q, St.onto(bs, MO(os, mfl)), onto.add(bs, os, MO(os, mfl), U32.to_nat(mfl), MO.l(m, os, mfl, Q, h)), w)

# Exported: MWM for a step that puts out nothing (Y = Mo)
def MWM.id(+m: Wm.Mp, +m2: Wm.Mp, +os: List<&2, U32>, +mfl: U32, +Q: Nat, +h: {mwm(m, os, mfl, Q) == True{} : Bool}, +w: {Wm.mwf(m2, MO(os, mfl), Q) == True{} : Bool}) -> {mwm(m2, os, mfl, Q) == True{} : Bool}:
  MWM(m2, os, mfl, Q, MO(os, mfl), MO.l(m, os, mfl, Q, h), w)

def sub0(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+k:
      {==}

# Exported: mwm for mfl = 0, from the whole window
def MWZ(+m: Wm.Mp, +os: List<&2, U32>, +Q: Nat, +w: {Wm.mwf(m, hz(Pk.lenn(os)), Q) == True{} : Bool}) -> {mwm(m, os, 0, Q) == True{} : Bool}:
  Eh.and.tt(Bool.not(Nat.is_lt(Pk.lenn(os), 0n)), Wm.mwf(m, hz(Nat.sub(Pk.lenn(os), 0n)), Q), not.t(Nat.is_lt(Pk.lenn(os), 0n), Nt.lt0(Pk.lenn(os))),
    Equal.trans(Bool, Wm.mwf(m, hz(Nat.sub(Pk.lenn(os), 0n)), Q), Wm.mwf(m, hz(Pk.lenn(os)), Q), True{}, Equal.cong(Nat, Bool, x => Wm.mwf(m, hz(x), Q), Nat.sub(Pk.lenn(os), 0n), Pk.lenn(os), sub0(Pk.lenn(os))), w))

def MWM.ge.c(c: Bool, +m: Wm.Mp, +h0: List<&2, U32>, +h1: List<&2, U32>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +w: {Wm.mwf(m, h0, Q) == True{} : Bool},
    +L1: Nat, +e1: {Pk.lenn(h1) == L1 : Nat}, +L0: Nat, +e0: {Pk.lenn(h0) == L0 : Nat}, +ec: {Nat.is_lt(L1, L0) == c : Bool},
    +hc: {Bool.or(Bool.not(c), Bool.not(Nat.is_lt(L1, Q))) == True{} : Bool}) -> {Wm.mwf(m, h1, Q) == True{} : Bool}:
  match c:
    case False{}:
      mwf.G(m, h0, h1, Q, w, Equal.trans(Bool, Nat.is_lt(Pk.lenn(h1), Pk.lenn(h0)), Nat.is_lt(L1, L0), False{},
        Equal.trans(Bool, Nat.is_lt(Pk.lenn(h1), Pk.lenn(h0)), Nat.is_lt(L1, Pk.lenn(h0)), Nat.is_lt(L1, L0), Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(h0)), Pk.lenn(h1), L1, e1), Equal.cong(Nat, Bool, x => Nat.is_lt(L1, x), Pk.lenn(h0), L0, e0)), ec))
    case True{}:
      mwf.L(m, h0, h1, Q, eQ, w, Equal.trans(Bool, Nat.is_lt(Pk.lenn(h1), Q), Nat.is_lt(L1, Q), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Q), Pk.lenn(h1), L1, e1), Tb.not.t(Nat.is_lt(L1, Q), hc)))

# Exported: the member's part for another floor f1 in a window os2, from
# the part for f0 in os, when the new part is as long (or longer), or of
# Q bytes or more
def MWM.ge(+m: Wm.Mp, +os: List<&2, U32>, +f0: U32, +os2: List<&2, U32>, +f1: U32, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +h: {mwm(m, os, f0, Q) == True{} : Bool},
    +hge: {Nat.is_lt(Pk.lenn(os2), U32.to_nat(f1)) == False{} : Bool},
    +hc: {Bool.or(Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Nat.sub(Pk.lenn(os), U32.to_nat(f0)))), Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Q))) == True{} : Bool})
    -> {mwm(m, os2, f1, Q) == True{} : Bool}:
  +L1 = Nat.sub(Pk.lenn(os2), U32.to_nat(f1))
  +L0 = Nat.sub(Pk.lenn(os), U32.to_nat(f0))
  Eh.and.tt(Bool.not(Nat.is_lt(Pk.lenn(os2), U32.to_nat(f1))), Wm.mwf(m, hz(L1), Q), not.t(Nat.is_lt(Pk.lenn(os2), U32.to_nat(f1)), hge),
    MWM.ge.c(Nat.is_lt(L1, L0), m, hz(L0), hz(L1), Q, eQ, MO.w(m, os, f0, Q, h), L1, hz.len(L1), L0, hz.len(L0), {==}, hc))

# Exported: the member's part from a model well formed after no history
# (a member's start), any floor in the window
def MWM.nil(+m: Wm.Mp, +os: List<&2, U32>, +f: U32, +Q: Nat, +w: {Wm.mwf(m, [], Q) == True{} : Bool}, +hge: {Nat.is_lt(Pk.lenn(os), U32.to_nat(f)) == False{} : Bool}) -> {mwm(m, os, f, Q) == True{} : Bool}:
  Eh.and.tt(Bool.not(Nat.is_lt(Pk.lenn(os), U32.to_nat(f))), Wm.mwf(m, MO(os, f), Q), not.t(Nat.is_lt(Pk.lenn(os), U32.to_nat(f)), hge), mwf.G(m, [], MO(os, f), Q, w, Nt.lt0(Pk.lenn(MO(os, f)))))
