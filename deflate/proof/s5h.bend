# Soundness S5: a stream's well-formedness after a history h depends only
# on h's length (a copy's check is its distance against |h|; literals,
# lengths and stored bytes do not look at h). S5's induction keeps the
# model's rest well formed after a history of the decoder's output length
# (base + pos), not after the output itself: the tokens G4F checks
# against the window (|os| = pos) are well formed after any longer
# history (TSWM / TSLM), and the rest after any history of the same
# length (MWFE).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./hblock.bend as Hb
import ./decoder.bend as Dc
import ./wcodes.bend as Wc
import ./hdyn.bend as Hy
import ./wmodel.bend as Wm
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Lengths
# -------

def REPE(n: Nat, +d: Nat, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Pk.lenn(St.rep(n, d, h1)) == Pk.lenn(St.rep(n, d, h2)) : Nat}:
  match n:
    case 0n:
      e
    case 1n+(+p):
      REPE(p, d, Con{St.back(h1, d), h1}, Con{St.back(h2, d), h2}, Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(h1), Pk.lenn(h2), e))

def REPM(n: Nat, +d: Nat, +h1: List<&2, U32>, +h2: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(h1), 1n+Pk.lenn(h2)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.rep(n, d, h1)), 1n+Pk.lenn(St.rep(n, d, h2))) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      REPM(p, d, Con{St.back(h1, d), h1}, Con{St.back(h2, d), h2}, h)

def ONTOE(+bs: List<&2, U32>, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Pk.lenn(St.onto(bs, h1)) == Pk.lenn(St.onto(bs, h2)) : Nat}:
  match bs:
    case Nil{}:
      e
    case Con{+b, +t}:
      ONTOE(t, Con{b, h1}, Con{b, h2}, Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(h1), Pk.lenn(h2), e))

def ONTOM(+bs: List<&2, U32>, +h1: List<&2, U32>, +h2: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(h1), 1n+Pk.lenn(h2)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.onto(bs, h1)), 1n+Pk.lenn(St.onto(bs, h2))) == True{} : Bool}:
  match bs:
    case Nil{}:
      h
    case Con{+b, +t}:
      ONTOM(t, Con{b, h1}, Con{b, h2}, h)

def TSEME(+ts: List<&2, St.Tk>, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Pk.lenn(St.tsem(ts, h1)) == Pk.lenn(St.tsem(ts, h2)) : Nat}:
  match ts:
    case Nil{}:
      e
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          TSEME(q, Con{b, h1}, Con{b, h2}, Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(h1), Pk.lenn(h2), e))
        case St.TC{+lc, +lx, +dc, +dx}:
          TSEME(q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h1), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h2), REPE(St.tlen(lc, lx), St.tdist(dc, dx), h1, h2, e))

def TSEMM(+ts: List<&2, St.Tk>, +h1: List<&2, U32>, +h2: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(h1), 1n+Pk.lenn(h2)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.tsem(ts, h1)), 1n+Pk.lenn(St.tsem(ts, h2))) == True{} : Bool}:
  match ts:
    case Nil{}:
      h
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          TSEMM(q, Con{b, h1}, Con{b, h2}, h)
        case St.TC{+lc, +lx, +dc, +dx}:
          TSEMM(q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h1), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h2), REPM(St.tlen(lc, lx), St.tdist(dc, dx), h1, h2, h))

def BSEME(+b: St.Blk, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Pk.lenn(St.bsem(b, h1)) == Pk.lenn(St.bsem(b, h2)) : Nat}:
  match b:
    case St.BS{+bs}:
      ONTOE(bs, h1, h2, e)
    case St.BF{+ts}:
      TSEME(ts, h1, h2, e)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      TSEME(ts, h1, h2, e)

# Copies
# ------

# a copy's check after h is its check after any h of the same length
def TKCE(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Hb.tkC(l1, l2, lc, lx, dc, dx, h1) == Hb.tkC(l1, l2, lc, lx, dc, dx, h2) : Bool}:
  Equal.cong(Nat, Bool, k => Bool.and(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(k, St.tdist(dc, dx))))))))),
    Pk.lenn(h1), Pk.lenn(h2), e)

def NOTF(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# not (k1 < D), k1 <= k2: not (k2 < D)
def NLM(+k1: Nat, +k2: Nat, +D: Nat, +h: {Nat.is_lt(k1, 1n+k2) == True{} : Bool}, +w: {Bool.not(Nat.is_lt(k1, D)) == True{} : Bool}) -> {Bool.not(Nat.is_lt(k2, D)) == True{} : Bool}:
  +f = Nt.le.flip(D, k2, Nt.le.trans(D, k1, k2, Nt.ge.lt(k1, D, NOTF(Nat.is_lt(k1, D), w)), h))
  Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(k2, D), False{}, f)

# tkC's shape: six checks, then the distance against the history's length
def AND6M(a1: Bool, a2: Bool, a3: Bool, a4: Bool, a5: Bool, a6: Bool, +k1: Nat, +k2: Nat, +D: Nat, +h: {Nat.is_lt(k1, 1n+k2) == True{} : Bool},
    +w: {Bool.and(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.not(Nat.is_lt(k1, D)))))))) == True{} : Bool})
    -> {Bool.and(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}:
  match a1:
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(False{}, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}, w)
    case True{}:
      match a2:
        case False{}:
          Arr.C1.Bool.clash.ft({Bool.and(True{}, Bool.and(False{}, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}, w)
        case True{}:
          match a3:
            case False{}:
              Arr.C1.Bool.clash.ft({Bool.and(True{}, Bool.and(True{}, Bool.and(False{}, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}, w)
            case True{}:
              match a4:
                case False{}:
                  Arr.C1.Bool.clash.ft({Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(False{}, Bool.and(a5, Bool.and(a6, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}, w)
                case True{}:
                  match a5:
                    case False{}:
                      Arr.C1.Bool.clash.ft({Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(False{}, Bool.and(a6, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}, w)
                    case True{}:
                      match a6:
                        case False{}:
                          Arr.C1.Bool.clash.ft({Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(False{}, Bool.not(Nat.is_lt(k2, D)))))))) == True{} : Bool}, w)
                        case True{}:
                          NLM(k1, k2, D, h, w)

# a copy's check after h holds after any longer history
def TKCM(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h1: List<&2, U32>, +h2: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(h1), 1n+Pk.lenn(h2)) == True{} : Bool}, +w: {Hb.tkC(l1, l2, lc, lx, dc, dx, h1) == True{} : Bool}) -> {Hb.tkC(l1, l2, lc, lx, dc, dx, h2) == True{} : Bool}:
  AND6M(Nat.is_lt(U32.to_nat(lc), 29n), Nat.is_lt(U32.to_nat(dc), 30n), Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Hb.live(l2, U32.to_nat(dc)), Pk.lenn(h1), Pk.lenn(h2), St.tdist(dc, dx), h, w)

# Token lists
# -----------

def AND2E(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e1: {a == c : Bool}, +e2: {b == d : Bool}) -> {Bool.and(a, b) == Bool.and(c, d) : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(c, b), Bool.and(c, d), Equal.cong(Bool, Bool, x => Bool.and(x, b), a, c, e1), Equal.cong(Bool, Bool, x => Bool.and(c, x), b, d, e2))

def TSWE(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Hb.tsw(ts, l1, l2, h1) == Hb.tsw(ts, l1, l2, h2) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Equal.cong(Bool, Bool, x => Bool.and(Hb.tkL(l1, b), x), Hb.tsw(q, l1, l2, Con{b, h1}), Hb.tsw(q, l1, l2, Con{b, h2}), TSWE(q, l1, l2, Con{b, h1}, Con{b, h2}, Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(h1), Pk.lenn(h2), e)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +n = St.tlen(lc, lx)
          +dd = St.tdist(dc, dx)
          AND2E(Hb.tkC(l1, l2, lc, lx, dc, dx, h1), Hb.tsw(q, l1, l2, St.rep(n, dd, h1)), Hb.tkC(l1, l2, lc, lx, dc, dx, h2), Hb.tsw(q, l1, l2, St.rep(n, dd, h2)), TKCE(l1, l2, lc, lx, dc, dx, h1, h2, e), TSWE(q, l1, l2, St.rep(n, dd, h1), St.rep(n, dd, h2), REPE(n, dd, h1, h2, e)))

def TSLE(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: List<&2, U32>, +h2: List<&2, U32>, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Wc.tswl(ts, l1, l2, h1) == Wc.tswl(ts, l1, l2, h2) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Equal.cong(Bool, Bool, x => Bool.and(Hb.tkL(l1, b), x), Wc.tswl(q, l1, l2, Con{b, h1}), Wc.tswl(q, l1, l2, Con{b, h2}), TSLE(q, l1, l2, Con{b, h1}, Con{b, h2}, Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(h1), Pk.lenn(h2), e)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +n = St.tlen(lc, lx)
          +dd = St.tdist(dc, dx)
          AND2E(Hb.tkC(l1, l2, lc, lx, dc, dx, h1), Wc.tswl(q, l1, l2, St.rep(n, dd, h1)), Hb.tkC(l1, l2, lc, lx, dc, dx, h2), Wc.tswl(q, l1, l2, St.rep(n, dd, h2)), TKCE(l1, l2, lc, lx, dc, dx, h1, h2, e), TSLE(q, l1, l2, St.rep(n, dd, h1), St.rep(n, dd, h2), REPE(n, dd, h1, h2, e)))

# Exported: tokens checked after h are well formed after any longer history
def TSWM(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: List<&2, U32>, +h2: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(h1), 1n+Pk.lenn(h2)) == True{} : Bool}, +w: {Hb.tsw(ts, l1, l2, h1) == True{} : Bool}) -> {Hb.tsw(ts, l1, l2, h2) == True{} : Bool}:
  match ts:
    case Nil{}:
      w
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Arr.BP.and.mk(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h2}), Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h1}), w), TSWM(q, l1, l2, Con{b, h1}, Con{b, h2}, h, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h1}), w)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +n = St.tlen(lc, lx)
          +dd = St.tdist(dc, dx)
          Arr.BP.and.mk(Hb.tkC(l1, l2, lc, lx, dc, dx, h2), Hb.tsw(q, l1, l2, St.rep(n, dd, h2)), TKCM(l1, l2, lc, lx, dc, dx, h1, h2, h, Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h1), Hb.tsw(q, l1, l2, St.rep(n, dd, h1)), w)),
            TSWM(q, l1, l2, St.rep(n, dd, h1), St.rep(n, dd, h2), REPM(n, dd, h1, h2, h), Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h1), Hb.tsw(q, l1, l2, St.rep(n, dd, h1)), w)))

def TSLM(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: List<&2, U32>, +h2: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(h1), 1n+Pk.lenn(h2)) == True{} : Bool}, +w: {Wc.tswl(ts, l1, l2, h1) == True{} : Bool}) -> {Wc.tswl(ts, l1, l2, h2) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Arr.BP.and.mk(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h2}), Arr.BP.and.l(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h1}), w), TSLM(q, l1, l2, Con{b, h1}, Con{b, h2}, h, Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h1}), w)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +n = St.tlen(lc, lx)
          +dd = St.tdist(dc, dx)
          Arr.BP.and.mk(Hb.tkC(l1, l2, lc, lx, dc, dx, h2), Wc.tswl(q, l1, l2, St.rep(n, dd, h2)), TKCM(l1, l2, lc, lx, dc, dx, h1, h2, h, Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h1), Wc.tswl(q, l1, l2, St.rep(n, dd, h1)), w)),
            TSLM(q, l1, l2, St.rep(n, dd, h1), St.rep(n, dd, h2), REPM(n, dd, h1, h2, h), Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h1), Wc.tswl(q, l1, l2, St.rep(n, dd, h1)), w)))

# Blocks and streams
# ------------------

def OKCE(+b: St.Blk, +h1: List<&2, U32>, +h2: List<&2, U32>, +Q: Nat, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Dc.okc(b, h1, Q) == Dc.okc(b, h2, Q) : Bool}:
  match b:
    case St.BS{+bs}:
      {==}
    case St.BF{+ts}:
      TSWE(ts, St.fixlit(), St.fixdst(), h1, h2, e)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      Equal.cong(Bool, Bool, x => Bool.and(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), x), Hb.tsw(ts, lit, dst, h1), Hb.tsw(ts, lit, dst, h2), TSWE(ts, lit, dst, h1, h2, e))

# Exported: a stream well formed after h is so after any h of h's length
def WFGE(+fs: List<&2, St.Fb>, +h1: List<&2, U32>, +h2: List<&2, U32>, +Q: Nat, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Dc.wfg(fs, h1, Q) == Dc.wfg(fs, h2, Q) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          AND2E(Dc.okb(b, h1, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.bsem(b, h1), Q)), Dc.okb(b, h2, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.bsem(b, h2), Q)),
            Equal.cong(Bool, Bool, x => Bool.and(x, St.bx(b)), Dc.okc(b, h1, Q), Dc.okc(b, h2, Q), OKCE(b, h1, h2, Q, e)),
            Equal.cong(Bool, Bool, x => Bool.and(Dc.beq(fin, Dc.isnilF(r)), x), Dc.wfg(r, St.bsem(b, h1), Q), Dc.wfg(r, St.bsem(b, h2), Q), WFGE(r, St.bsem(b, h1), St.bsem(b, h2), Q, BSEME(b, h1, h2, e))))

# Exported: the model's rest, likewise (wmodel's mwf)
def MWFE(+m: Wm.Mp, +h1: List<&2, U32>, +h2: List<&2, U32>, +Q: Nat, +e: {Pk.lenn(h1) == Pk.lenn(h2) : Nat}) -> {Wm.mwf(m, h1, Q) == Wm.mwf(m, h2, Q) : Bool}:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      WFGE(fs, h1, h2, Q, e)
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      AND2E(Hb.tsw(ts, l1, l2, h1), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(ts, h1), Q)), Hb.tsw(ts, l1, l2, h2), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(ts, h2), Q)), TSWE(ts, l1, l2, h1, h2, e),
        Equal.cong(Bool, Bool, x => Bool.and(Dc.beq(fin, Dc.isnilF(fs)), x), Dc.wfg(fs, St.tsem(ts, h1), Q), Dc.wfg(fs, St.tsem(ts, h2), Q), WFGE(fs, St.tsem(ts, h1), St.tsem(ts, h2), Q, TSEME(ts, h1, h2, e))))
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      Equal.cong(Bool, Bool, x => Bool.and(Dc.bok(bs), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), x)), Dc.wfg(fs, St.onto(bs, h1), Q), Dc.wfg(fs, St.onto(bs, h2), Q), WFGE(fs, St.onto(bs, h1), St.onto(bs, h2), Q, ONTOE(bs, h1, h2, e)))
