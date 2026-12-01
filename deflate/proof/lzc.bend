# L6, the chain walk: ch_loop on arrays mirrored by trees follows a Data
# model (reads of the input as V4, of prev as A.at), given that its reads
# stay in the arrays. See PROOF-PLAN.md (LZ77 layer).
import Base
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./lzb.bend as Lb
import ./lz77.bend as L
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

def ule(+x: U32, +m: U32) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)) == True{} : Bool}:
  match x m:
    case U32{+a} U32{+b}:
      L.and.le(32n, a, b)

# prev reads: index (c - 1) & 32767 is inside a 2^15-entry array
def ixb.g(+x: U32, +m: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hm: {m == U32.sub(Arr.AR.A.pow(d), 1) : U32}) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), Arr.AR.P2(d)) == True{} : Bool}:
  +em = Equal.trans(Nat, U32.to_nat(m), U32.to_nat(U32.sub(Arr.AR.A.pow(d), 1)), Arr.AR.M(d), Equal.cong(U32, Nat, z => U32.to_nat(z), m, U32.sub(Arr.AR.A.pow(d), 1), hm), Arr.AR.msub(d, Arr.AR.A.pow(d), Arr.AR.pow.val(d, hd)))
  +h1 = ule(x, m)
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+Arr.AR.M(d)), Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+z), Arr.AR.M(d), U32.to_nat(m), Equal.sym(Nat, U32.to_nat(m), Arr.AR.M(d), em)), h1)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, m)), Arr.AR.P2(d)), Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+Arr.AR.M(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(x, m)), z), Arr.AR.P2(d), 1n+Arr.AR.M(d), Arr.AR.p2m(d)), h2)

def ixb(+c: U32) -> {Nat.is_lt(U32.to_nat(((c - 1) .&. 32767 : U32)), Arr.AR.P2(15n)) == True{} : Bool}:
  ixb.g((c - 1 : U32), 32767, 15n, {==}, {==})

# The model
# ---------

type ChR is Data:
  ChR{bl: U32, bd: U32, tail: U32, cand: U32, more: Bool}

def chr(+t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, r: ChR) -> D.Ch:
  match r:
    case ChR{bl, bd, tail, cand, more}:
      D.Ch{Arr.AR.toArr(t), Arr.AR.toArr(tp), first, bl, bd, tail, cand, more}

def mnext(+nx: U32, +bl: U32, +bd: U32, +tail: U32, +i: U32, +nice: U32, +left: U32) -> ChR:
  ChR{bl, bd, tail, nx, U32.is_ne(nx, 0) && U32.is_le((i - (nx - 1) : U32), 32768) && U32.is_lt(bl, nice) && U32.is_gt(left, 1)}

def mskip(+tp: Arr.D.BT, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +nice: U32, +left: U32) -> ChR:
  mnext(Arr.AR.A.at(15n, tp, U32.to_nat(((c - 1) .&. 32767 : U32))), bl, bd, tail, i, nice, left)

def mupd(+d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +l: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +dd: U32, +i: U32, +nice: U32, +left: U32, better: Bool) -> ChR:
  match better:
    case True{}:
      mskip(tp, l, dd, L.V4(d, t, U32.to_nat((i + l - 3 : U32))), c, i, nice, left)
    case False{}:
      mskip(tp, bl, bd, tail, c, i, nice, left)

def mext(+d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +bl: U32, +bd: U32, +tail: U32, +c: U32, +dd: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, ok: Bool) -> ChR:
  match ok:
    case False{}:
      mskip(tp, bl, bd, tail, c, i, nice, left)
    case True{}:
      +l = L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen)
      mupd(d, t, tp, l, bl, bd, tail, c, dd, i, nice, left, U32.is_gt(l, bl))

def mtq(+d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +dd: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, same: Bool) -> ChR:
  match same:
    case False{}:
      mskip(tp, bl, bd, tail, c, i, nice, left)
    case True{}:
      mext(d, t, tp, bl, bd, tail, c, dd, i, maxlen, nice, left, U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first))

# one step of the walk on candidate cand
def mstep(+d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32) -> ChR:
  +b = D.pick(U32.is_lt(bl, 3), 3, bl)
  mtq(d, t, tp, first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left, U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 + b - 3 : U32))), tail))

def mloop(fuel: Nat, +d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, r: ChR, +i: U32, +maxlen: U32, +nice: U32, +left: U32) -> ChR:
  match fuel r:
    case 0n r:
      r
    case 1n+(+p) ChR{+bl, +bd, +tail, +cand, more}:
      match more:
        case False{}:
          ChR{bl, bd, tail, cand, False{}}
        case True{}:
          mloop(p, d, t, tp, first, mstep(d, t, tp, first, bl, bd, tail, cand, i, maxlen, nice, left), i, maxlen, nice, (left - 1 : U32))

# Reads in bounds
# ---------------

def wb(+d: Nat, +J: U32) -> Bool:
  Nat.is_lt(1n+Pk.q4(U32.to_nat(J)), Arr.AR.P2(d))

def bupd(+d: Nat, +i: U32, +l: U32, better: Bool) -> Bool:
  match better:
    case True{}:
      wb(d, (i + l - 3 : U32))
    case False{}:
      True{}

def bext(+d: Nat, +t: Arr.D.BT, +bl: U32, +c: U32, +i: U32, +maxlen: U32, ok: Bool) -> Bool:
  match ok:
    case False{}:
      True{}
    case True{}:
      +l = L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen)
      Bool.and(L.rb(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen, Arr.AR.P2(d)), bupd(d, i, l, U32.is_gt(l, bl)))

def btq(+d: Nat, +t: Arr.D.BT, +first: U32, +bl: U32, +c: U32, +i: U32, +maxlen: U32, same: Bool) -> Bool:
  match same:
    case False{}:
      True{}
    case True{}:
      Bool.and(wb(d, (c - 1 : U32)), bext(d, t, bl, c, i, maxlen, U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first)))

def bstep(+d: Nat, +t: Arr.D.BT, +first: U32, +bl: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32) -> Bool:
  +b = D.pick(U32.is_lt(bl, 3), 3, bl)
  Bool.and(wb(d, (c - 1 + b - 3 : U32)), btq(d, t, first, bl, c, i, maxlen, U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 + b - 3 : U32))), tail)))

def bloop(fuel: Nat, +d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, r: ChR, +i: U32, +maxlen: U32, +nice: U32, +left: U32) -> Bool:
  match fuel r:
    case 0n r:
      True{}
    case 1n+(+p) ChR{+bl, +bd, +tail, +cand, more}:
      match more:
        case False{}:
          True{}
        case True{}:
          Bool.and(bstep(d, t, first, bl, tail, cand, i, maxlen), bloop(p, d, t, tp, first, mstep(d, t, tp, first, bl, bd, tail, cand, i, maxlen, nice, left), i, maxlen, nice, (left - 1 : U32)))

# Refinement
# ----------

def R.skip(+d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +nice: U32, +left: U32) -> {D.ch_skip(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, bl, bd, tail, c, i, nice, left) == chr(t, tp, first, mskip(tp, bl, bd, tail, c, i, nice, left)) : D.Ch}:
  +ix = ((c - 1) .&. 32767 : U32)
  Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_next(r, Arr.AR.toArr(t), first, bl, bd, tail, i, nice, left), Array.get(U32, Arr.AR.toArr(tp), ix), (Arr.AR.toArr(tp), Arr.AR.A.at(15n, tp, U32.to_nat(ix))), Arr.AR.get.ok(15n, Arr.AR.toArr(tp), tp, {==}, hp, {==}, ix, ixb(c)))

def R.upd(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +first: U32, +l: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +dd: U32, +i: U32, +nice: U32, +left: U32, better: Bool, +hb: {bupd(d, i, l, better) == True{} : Bool}) -> {D.ch_upd(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, l, bl, bd, tail, c, dd, i, nice, left, better) == chr(t, tp, first, mupd(d, t, tp, l, bl, bd, tail, c, dd, i, nice, left, better)) : D.Ch}:
  match better:
    case True{}:
      +J = (i + l - 3 : U32)
      Equal.trans(D.Ch, D.ch_tail(Words.le32_at(Arr.AR.toArr(t), J), Arr.AR.toArr(tp), first, l, dd, c, i, nice, left), D.ch_skip(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, l, dd, L.V4(d, t, U32.to_nat(J)), c, i, nice, left), chr(t, tp, first, mskip(tp, l, dd, L.V4(d, t, U32.to_nat(J)), c, i, nice, left)),
        Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_tail(r, Arr.AR.toArr(tp), first, l, dd, c, i, nice, left), Words.le32_at(Arr.AR.toArr(t), J), (Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(J))), L.le32.ok(d, t, h, hd, J, hb)),
        R.skip(d, t, tp, hp, first, l, dd, L.V4(d, t, U32.to_nat(J)), c, i, nice, left))
    case False{}:
      R.skip(d, t, tp, hp, first, bl, bd, tail, c, i, nice, left)

def R.ext(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +dd: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, ok: Bool, +hb: {bext(d, t, bl, c, i, maxlen, ok) == True{} : Bool}) -> {D.ch_ext(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, maxlen, nice, left, ok) == chr(t, tp, first, mext(d, t, tp, bl, bd, tail, c, dd, i, maxlen, nice, left, ok)) : D.Ch}:
  match ok:
    case False{}:
      R.skip(d, t, tp, hp, first, bl, bd, tail, c, i, nice, left)
    case True{}:
      +a = (i + 4 : U32)
      +b = (c + 3 : U32)
      +mo = U32.is_gt(maxlen, 4)
      +l = L.mwm(64n, d, t, a, b, 4, mo, maxlen)
      +hr = Arr.BP.and.l(L.rb(64n, d, t, a, b, 4, mo, maxlen, Arr.AR.P2(d)), bupd(d, i, l, U32.is_gt(l, bl)), hb)
      +hu = Arr.BP.and.r(L.rb(64n, d, t, a, b, 4, mo, maxlen, Arr.AR.P2(d)), bupd(d, i, l, U32.is_gt(l, bl)), hb)
      Equal.trans(D.Ch, D.ch_len(D.mw_fin(D.mw_loop(64n, D.Mw{Arr.AR.toArr(t), a, b, 4, mo}, maxlen)), Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, nice, left), D.ch_upd(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, l, bl, bd, tail, c, dd, i, nice, left, U32.is_gt(l, bl)), chr(t, tp, first, mupd(d, t, tp, l, bl, bd, tail, c, dd, i, nice, left, U32.is_gt(l, bl))),
        Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_len(r, Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, nice, left), D.mw_fin(D.mw_loop(64n, D.Mw{Arr.AR.toArr(t), a, b, 4, mo}, maxlen)), (Arr.AR.toArr(t), l), L.MWR(64n, d, t, h, hd, a, b, 4, mo, maxlen, hr)),
        R.upd(d, t, h, hd, tp, hp, first, l, bl, bd, tail, c, dd, i, nice, left, U32.is_gt(l, bl), hu))

def R.tq(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +dd: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, same: Bool, +hb: {btq(d, t, first, bl, c, i, maxlen, same) == True{} : Bool}) -> {D.ch_tq(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, maxlen, nice, left, same) == chr(t, tp, first, mtq(d, t, tp, first, bl, bd, tail, c, dd, i, maxlen, nice, left, same)) : D.Ch}:
  match same:
    case False{}:
      R.skip(d, t, tp, hp, first, bl, bd, tail, c, i, nice, left)
    case True{}:
      +J = (c - 1 : U32)
      +ok = U32.is_eq(L.V4(d, t, U32.to_nat(J)), first)
      +hw = Arr.BP.and.l(wb(d, J), bext(d, t, bl, c, i, maxlen, ok), hb)
      +he = Arr.BP.and.r(wb(d, J), bext(d, t, bl, c, i, maxlen, ok), hb)
      Equal.trans(D.Ch, D.ch_head(Words.le32_at(Arr.AR.toArr(t), J), Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, maxlen, nice, left), D.ch_ext(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, maxlen, nice, left, ok), chr(t, tp, first, mext(d, t, tp, bl, bd, tail, c, dd, i, maxlen, nice, left, ok)),
        Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_head(r, Arr.AR.toArr(tp), first, bl, bd, tail, c, dd, i, maxlen, nice, left), Words.le32_at(Arr.AR.toArr(t), J), (Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(J))), L.le32.ok(d, t, h, hd, J, hw)),
        R.ext(d, t, h, hd, tp, hp, first, bl, bd, tail, c, dd, i, maxlen, nice, left, ok, he))

def R.step(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, +hb: {bstep(d, t, first, bl, tail, c, i, maxlen) == True{} : Bool}) -> {D.ch_tl(Words.le32_at(Arr.AR.toArr(t), (c - 1 + D.pick(U32.is_lt(bl, 3), 3, bl) - 3 : U32)), Arr.AR.toArr(tp), first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left) == chr(t, tp, first, mstep(d, t, tp, first, bl, bd, tail, c, i, maxlen, nice, left)) : D.Ch}:
  +J = (c - 1 + D.pick(U32.is_lt(bl, 3), 3, bl) - 3 : U32)
  +same = U32.is_eq(L.V4(d, t, U32.to_nat(J)), tail)
  +hw = Arr.BP.and.l(wb(d, J), btq(d, t, first, bl, c, i, maxlen, same), hb)
  +hq = Arr.BP.and.r(wb(d, J), btq(d, t, first, bl, c, i, maxlen, same), hb)
  Equal.trans(D.Ch, D.ch_tl(Words.le32_at(Arr.AR.toArr(t), J), Arr.AR.toArr(tp), first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left), D.ch_tq(Arr.AR.toArr(t), Arr.AR.toArr(tp), first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left, same), chr(t, tp, first, mtq(d, t, tp, first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left, same)),
    Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_tl(r, Arr.AR.toArr(tp), first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left), Words.le32_at(Arr.AR.toArr(t), J), (Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(J))), L.le32.ok(d, t, h, hd, J, hw)),
    R.tq(d, t, h, hd, tp, hp, first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left, same, hq))

# the walk follows its model
def R.loop(fuel: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +first: U32, +r: ChR, +i: U32, +maxlen: U32, +nice: U32, +left: U32, +hb: {bloop(fuel, d, t, tp, first, r, i, maxlen, nice, left) == True{} : Bool}) -> {D.ch_loop(fuel, chr(t, tp, first, r), i, maxlen, nice, left) == chr(t, tp, first, mloop(fuel, d, t, tp, first, r, i, maxlen, nice, left)) : D.Ch}:
  match fuel r:
    case 0n r:
      {==}
    case 1n+(+p) ChR{+bl, +bd, +tail, +cand, more}:
      match more:
        case False{}:
          {==}
        case True{}:
          +nx = mstep(d, t, tp, first, bl, bd, tail, cand, i, maxlen, nice, left)
          +hs = Arr.BP.and.l(bstep(d, t, first, bl, tail, cand, i, maxlen), bloop(p, d, t, tp, first, nx, i, maxlen, nice, (left - 1 : U32)), hb)
          +hl = Arr.BP.and.r(bstep(d, t, first, bl, tail, cand, i, maxlen), bloop(p, d, t, tp, first, nx, i, maxlen, nice, (left - 1 : U32)), hb)
          +J = (cand - 1 + D.pick(U32.is_lt(bl, 3), 3, bl) - 3 : U32)
          Equal.trans(D.Ch, D.ch_loop(p, D.ch_tl(Words.le32_at(Arr.AR.toArr(t), J), Arr.AR.toArr(tp), first, bl, bd, tail, cand, (i - (cand - 1) : U32), i, maxlen, nice, left), i, maxlen, nice, (left - 1 : U32)), D.ch_loop(p, chr(t, tp, first, nx), i, maxlen, nice, (left - 1 : U32)), chr(t, tp, first, mloop(p, d, t, tp, first, nx, i, maxlen, nice, (left - 1 : U32))),
            Equal.cong(D.Ch, D.Ch, z => D.ch_loop(p, z, i, maxlen, nice, (left - 1 : U32)), D.ch_tl(Words.le32_at(Arr.AR.toArr(t), J), Arr.AR.toArr(tp), first, bl, bd, tail, cand, (i - (cand - 1) : U32), i, maxlen, nice, left), chr(t, tp, first, nx), R.step(d, t, h, hd, tp, hp, first, bl, bd, tail, cand, i, maxlen, nice, left, hs)),
            R.loop(p, d, t, h, hd, tp, hp, first, nx, i, maxlen, nice, (left - 1 : U32), hl))
