# L7, encoder chunks, part 8: history extension. A chunk's blocks decode
# over its dictionary; when every copy reaches back only within the
# history (okb / wfc), the same blocks decode over any longer history (the
# dictionary then older bytes, most recent first) to the same bytes in
# front of the older ones. And the dictionary and the chunk's bytes as
# prefixes of the input's bytes (pre over the chunk tree vs the input
# tree), and pre of the packed input as the input's bytes.
# See PROOF-PLAN.md (Encoder chunks, part 4).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./decoder.bend as Dc
import ./hblock.bend as Hb
import ./hdyn.bend as Hy
import ./lzp.bend as P
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./enloop.bend as El
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Bool and Nat helpers
# --------------------

def and.tt(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, c => Bool.and(c, b), a, True{}, ha), hb)

def not.t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def not.f(b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({Bool.not(True{}) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      {==}

def lt.ss(p: Nat) -> {Nat.is_lt(p, 2n+p) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      lt.ss(q)

# a longer list is no shorter
def le.lapp(+h: List<&2, U32>, +X: Nat, +g: List<&2, U32>, +hh: {Nat.is_lt(Pk.lenn(h), X) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.lapp(h, g)), X) == False{} : Bool}:
  match h:
    case Nil{}:
      match X:
        case 0n:
          Pk.lt0(Pk.lenn(g))
        case 1n+(+e):
          Arr.C1.Bool.clash.ft({Nat.is_lt(Pk.lenn(g), 1n+e) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hh))
    case Con{+x, +t}:
      match X:
        case 0n:
          {==}
        case 1n+(+e):
          le.lapp(t, e, g, hh)

# Copies over a longer history
# ----------------------------

# a byte within the history is the same byte with older bytes after it
def back.ext(+h: List<&2, U32>, +D: Nat, +g: List<&2, U32>, +hD: {Nat.is_lt(Pk.lenn(h), D) == False{} : Bool}) -> {St.back(Lk.lapp(h, g), D) == St.back(h, D) : U32}:
  match h:
    case Nil{}:
      match D:
        case 0n:
          match g:
            case Nil{}:
              {==}
            case Con{+y, +r}:
              {==}
        case 1n+(+e):
          Arr.C1.Bool.clash.ft({St.back(g, 1n+e) == St.back([], 1n+e) : U32}, Equal.sym(Bool, True{}, False{}, hD))
    case Con{+x, +t}:
      match D:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n+(+e):
          back.ext(t, 1n+e, g, hD)

def rep.ext(L: Nat, +D: Nat, +h: List<&2, U32>, +g: List<&2, U32>, +hD: {Nat.is_lt(Pk.lenn(h), D) == False{} : Bool}) -> {St.rep(L, D, Lk.lapp(h, g)) == Lk.lapp(St.rep(L, D, h), g) : List<&2, U32>}:
  match L:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, St.rep(p, D, Con{St.back(Lk.lapp(h, g), D), Lk.lapp(h, g)}), St.rep(p, D, Lk.lapp(Con{St.back(h, D), h}, g)), Lk.lapp(St.rep(p, D, Con{St.back(h, D), h}), g),
        Equal.cong(U32, List<&2, U32>, z => St.rep(p, D, Con{z, Lk.lapp(h, g)}), St.back(Lk.lapp(h, g), D), St.back(h, D), back.ext(h, D, g, hD)),
        rep.ext(p, D, Con{St.back(h, D), h}, g, Dc.ge.s(Pk.lenn(h), D, hD)))

# a copy token's distance is within its history
def tkC.le(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)) == False{} : Bool}:
  +a1 = Nat.is_lt(U32.to_nat(lc), 29n)
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), Sp.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), Sp.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +x = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +r1 = Arr.BP.and.r(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))))), hk)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x)))), r1)
  +r3 = Arr.BP.and.r(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, x))), r2)
  +r4 = Arr.BP.and.r(a4, Bool.and(a5, Bool.and(a6, x)), r3)
  +r5 = Arr.BP.and.r(a5, Bool.and(a6, x), r4)
  +r6 = Arr.BP.and.r(a6, x, r5)
  not.t(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)), r6)

# the copy token stays valid over a longer history
def tkC.ext(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +g: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)) == True{} : Bool}:
  +x = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +y = Bool.not(Nat.is_lt(Pk.lenn(Lk.lapp(h, g)), St.tdist(dc, dx)))
  +hx = not.f(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)), tkC.le(l1, l2, lc, lx, dc, dx, h, hk))
  +hy = not.f(Nat.is_lt(Pk.lenn(Lk.lapp(h, g)), St.tdist(dc, dx)), le.lapp(h, St.tdist(dc, dx), g, tkC.le(l1, l2, lc, lx, dc, dx, h, hk)))
  Equal.trans(Bool, Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), Hb.tkC(l1, l2, lc, lx, dc, dx, h), True{},
    Equal.cong(Bool, Bool, z => Bool.and(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), Sp.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), Sp.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), z)))))), y, x, Equal.trans(Bool, y, True{}, x, hy, Equal.sym(Bool, x, True{}, hx))),
    hk)

# Exported: tokens over a longer history give the same bytes, the older after
def tsw.ext(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +g: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {St.tsem(ts, Lk.lapp(h, g)) == Lk.lapp(St.tsem(ts, h), g) : List<&2, U32>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsw.ext(q, l1, l2, Con{b, h}, g, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), hw)
          Equal.trans(List<&2, U32>, St.tsem(q, St.rep(L, D, Lk.lapp(h, g))), St.tsem(q, Lk.lapp(St.rep(L, D, h), g)), Lk.lapp(St.tsem(q, St.rep(L, D, h)), g),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => St.tsem(q, z), St.rep(L, D, Lk.lapp(h, g)), Lk.lapp(St.rep(L, D, h), g), rep.ext(L, D, h, g, tkC.le(l1, l2, lc, lx, dc, dx, h, hk))),
            tsw.ext(q, l1, l2, St.rep(L, D, h), g, hr))

# Exported: tokens valid over a history are valid over a longer one
def tsw.mono(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +g: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Hb.tsw(ts, l1, l2, Lk.lapp(h, g)) == True{} : Bool}:
  match ts:
    case Nil{}:
      hw
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          and.tt(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, Lk.lapp(h, g)}), Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw),
            tsw.mono(q, l1, l2, Con{b, h}, g, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +L = St.tlen(lc, lx)
          +D = St.tdist(dc, dx)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(L, D, h)), hw)
          and.tt(Hb.tkC(l1, l2, lc, lx, dc, dx, Lk.lapp(h, g)), Hb.tsw(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), tkC.ext(l1, l2, lc, lx, dc, dx, h, g, hk),
            Equal.trans(Bool, Hb.tsw(q, l1, l2, St.rep(L, D, Lk.lapp(h, g))), Hb.tsw(q, l1, l2, Lk.lapp(St.rep(L, D, h), g)), True{},
              Equal.cong(List<&2, U32>, Bool, z => Hb.tsw(q, l1, l2, z), St.rep(L, D, Lk.lapp(h, g)), Lk.lapp(St.rep(L, D, h), g), rep.ext(L, D, h, g, tkC.le(l1, l2, lc, lx, dc, dx, h, hk))),
              tsw.mono(q, l1, l2, St.rep(L, D, h), g, hr)))

# Blocks
# ------

def onto.ext(bs: List<&2, U32>, +h: List<&2, U32>, +g: List<&2, U32>) -> {St.onto(bs, Lk.lapp(h, g)) == Lk.lapp(St.onto(bs, h), g) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      onto.ext(t, Con{b, h}, g)

def okc.mono(b: St.Blk, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +hk: {Dc.okc(b, h, Q) == True{} : Bool}) -> {Dc.okc(b, Lk.lapp(h, g), Q) == True{} : Bool}:
  match b:
    case St.BS{+bs}:
      hk
    case St.BF{+ts}:
      tsw.mono(ts, St.fixlit(), St.fixdst(), h, g, hk)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      and.tt(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, Lk.lapp(h, g)), Arr.BP.and.l(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), hk),
        tsw.mono(ts, lit, dst, h, g, Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), hk)))

def okb.mono(+b: St.Blk, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +hk: {Dc.okb(b, h, Q) == True{} : Bool}) -> {Dc.okb(b, Lk.lapp(h, g), Q) == True{} : Bool}:
  and.tt(Dc.okc(b, Lk.lapp(h, g), Q), St.bx(b), okc.mono(b, h, g, Q, Arr.BP.and.l(Dc.okc(b, h, Q), St.bx(b), hk)), Arr.BP.and.r(Dc.okc(b, h, Q), St.bx(b), hk))

def bsem.extc(b: St.Blk, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +hk: {Dc.okc(b, h, Q) == True{} : Bool}) -> {St.bsem(b, Lk.lapp(h, g)) == Lk.lapp(St.bsem(b, h), g) : List<&2, U32>}:
  match b:
    case St.BS{+bs}:
      onto.ext(bs, h, g)
    case St.BF{+ts}:
      tsw.ext(ts, St.fixlit(), St.fixdst(), h, g, hk)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      tsw.ext(ts, lit, dst, h, g, Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), hk))

def bsem.ext(+b: St.Blk, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +hk: {Dc.okb(b, h, Q) == True{} : Bool}) -> {St.bsem(b, Lk.lapp(h, g)) == Lk.lapp(St.bsem(b, h), g) : List<&2, U32>}:
  bsem.extc(b, h, g, Q, Arr.BP.and.l(Dc.okc(b, h, Q), St.bx(b), hk))

# Exported: well-formed blocks over a longer history give the same bytes,
# the older after them
def sem.ext(fs: List<&2, St.Fb>, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +Fl: Bool, +hw: {El.wfc(fs, h, Q, Fl) == True{} : Bool}) -> {St.sem(fs, Lk.lapp(h, g)) == Lk.lapp(St.sem(fs, h), g) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +ok = Dc.okb(b, h, Q)
          +c0 = Dc.beq(fin, Bool.and(Fl, Dc.isnilF(r)))
          +wr = El.wfc(r, St.bsem(b, h), Q, Fl)
          Equal.trans(List<&2, U32>, St.sem(r, St.bsem(b, Lk.lapp(h, g))), St.sem(r, Lk.lapp(St.bsem(b, h), g)), Lk.lapp(St.sem(r, St.bsem(b, h)), g),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(r, z), St.bsem(b, Lk.lapp(h, g)), Lk.lapp(St.bsem(b, h), g), bsem.ext(b, h, g, Q, Arr.BP.and.l(ok, Bool.and(c0, wr), hw))),
            sem.ext(r, St.bsem(b, h), g, Q, Fl, Arr.BP.and.r(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))))

# Exported: and they stay well formed
def wfc.mono(fs: List<&2, St.Fb>, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +Fl: Bool, +hw: {El.wfc(fs, h, Q, Fl) == True{} : Bool}) -> {El.wfc(fs, Lk.lapp(h, g), Q, Fl) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +ok = Dc.okb(b, h, Q)
          +c0 = Dc.beq(fin, Bool.and(Fl, Dc.isnilF(r)))
          +wr = El.wfc(r, St.bsem(b, h), Q, Fl)
          +hc = Arr.BP.and.l(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))
          +hr = Arr.BP.and.r(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))
          and.tt(Dc.okb(b, Lk.lapp(h, g), Q), Bool.and(c0, El.wfc(r, St.bsem(b, Lk.lapp(h, g)), Q, Fl)), okb.mono(b, h, g, Q, Arr.BP.and.l(ok, Bool.and(c0, wr), hw)),
            and.tt(c0, El.wfc(r, St.bsem(b, Lk.lapp(h, g)), Q, Fl), hc,
              Equal.trans(Bool, El.wfc(r, St.bsem(b, Lk.lapp(h, g)), Q, Fl), El.wfc(r, Lk.lapp(St.bsem(b, h), g), Q, Fl), True{},
                Equal.cong(List<&2, U32>, Bool, z => El.wfc(r, z, Q, Fl), St.bsem(b, Lk.lapp(h, g)), Lk.lapp(St.bsem(b, h), g), bsem.ext(b, h, g, Q, Arr.BP.and.l(ok, Bool.and(c0, wr), hw))),
                wfc.mono(r, St.bsem(b, h), g, Q, Fl, hr))))

# Prefixes of the input
# ---------------------

# reading bytes 0 .. k - 1 in front of acc, then putting them onto h
def pre.UL(k: Nat, +d: Nat, +t: Arr.D.BT, +acc: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Lk.UL(d, t, k, acc), h) == St.onto(acc, Lk.lapp(P.pre(d, t, k), h)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      pre.UL(p, d, t, Con{Pk.M.byte(d, t, p), acc}, h)

# Exported: the packed input's bytes before its end are the input's bytes,
# most recent first
def pre.bytes(+d: Nat, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}) -> {P.pre(d, Pk.packr(d, Lk.rev_onto(xs, [])), Pk.lenn(Lk.rev_onto(xs, []))) == St.onto(BL.bytes(xs), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(xs, [])
  +k = Pk.lenn(Lk.rev_onto(xs, []))
  +T = Pk.packr(d, Lk.rev_onto(xs, []))
  +e1 = Equal.trans(List<&2, U32>, P.pre(d, T, k), Lk.lapp(P.pre(d, T, k), []), St.onto(Lk.UL(d, T, k, []), []), Equal.sym(List<&2, U32>, Lk.lapp(P.pre(d, T, k), []), P.pre(d, T, k), Lk.lapp.nil(P.pre(d, T, k))),
    Equal.sym(List<&2, U32>, St.onto(Lk.UL(d, T, k, []), []), Lk.lapp(P.pre(d, T, k), []), pre.UL(k, d, T, [], [])))
  +e2 = Equal.trans(List<&2, U32>, Lk.UL(d, T, k, []), Lk.SL(rs, k, []), BL.bytes(xs), Lk.US(d, rs, k, [], Nt.lt.le1(k, Lk.Bd(d), hl), hl),
    Equal.trans(List<&2, U32>, Lk.SL(rs, k, []), Lk.RM(rs, []), BL.bytes(xs), Lk.SR(rs, []),
      Equal.trans(List<&2, U32>, Lk.RM(rs, []), Lk.bytes_onto(xs, []), BL.bytes(xs), Lk.RO(xs, [], []), Lk.bo(xs))))
  Equal.trans(List<&2, U32>, P.pre(d, T, k), St.onto(Lk.UL(d, T, k, []), []), St.onto(BL.bytes(xs), []), e1,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), Lk.UL(d, T, k, []), BL.bytes(xs), e2))

# Exported: chunk k's first J bytes, then the input's bytes before its base,
# are the input's bytes before base + J (chunks2's CKB per byte)
def PSEG(J: Nat, +k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +S0: Arr.D.BT,
    +hJ: {Nat.is_lt(Pk.q4(J), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))) == True{} : Bool})
    -> {P.pre(23n, S0, Nat.add(U32.to_nat(C.cb(0, k)), J)) == Lk.lapp(P.pre(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), J), P.pre(23n, S0, U32.to_nat(C.cb(0, k)))) : List<&2, U32>}:
  match J:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => P.pre(23n, S0, z), Nat.add(U32.to_nat(C.cb(0, k)), 0n), U32.to_nat(C.cb(0, k)), Arr.C4.Nat.add_zero(U32.to_nat(C.cb(0, k))))
    case 1n+(+p):
      +B = U32.to_nat(C.cb(0, k))
      +NW = U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))
      +T = C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0))
      +hp = Nt.lelt(Pk.q4(p), Pk.q4(1n+p), NW, C2.q4.mono(p, 1n+p, lt.ss(p)), hJ)
      +eb = C2.CKB(k, n, hS, S0, p, hp)
      Equal.trans(List<&2, U32>, P.pre(23n, S0, Nat.add(B, 1n+p)), P.pre(23n, S0, 1n+Nat.add(B, p)), Con{Pk.M.byte(17n, T, p), Lk.lapp(P.pre(17n, T, p), P.pre(23n, S0, B))},
        Equal.cong(Nat, List<&2, U32>, z => P.pre(23n, S0, z), Nat.add(B, 1n+p), 1n+Nat.add(B, p), Arr.C4.Nat.add_succ(B, p)),
        Equal.trans(List<&2, U32>, Con{Pk.M.byte(23n, S0, Nat.add(B, p)), P.pre(23n, S0, Nat.add(B, p))}, Con{Pk.M.byte(17n, T, p), P.pre(23n, S0, Nat.add(B, p))}, Con{Pk.M.byte(17n, T, p), Lk.lapp(P.pre(17n, T, p), P.pre(23n, S0, B))},
          Equal.cong(U32, List<&2, U32>, z => Con{z, P.pre(23n, S0, Nat.add(B, p))}, Pk.M.byte(23n, S0, Nat.add(B, p)), Pk.M.byte(17n, T, p), Equal.sym(U32, Pk.M.byte(17n, T, p), Pk.M.byte(23n, S0, Nat.add(B, p)), eb)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pk.M.byte(17n, T, p), z}, P.pre(23n, S0, Nat.add(B, p)), Lk.lapp(P.pre(17n, T, p), P.pre(23n, S0, B)), PSEG(p, k, n, hS, S0, hp))))
