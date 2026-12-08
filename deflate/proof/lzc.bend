# L6, the chain walk: ch_loop on arrays mirrored by trees follows a Data
# model (reads of the input as V4, of prev as A.at), given that its reads
# stay in the arrays. See PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ./lzb.bend as Lb
import ./lz77.bend as L
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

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

def clash.ft(-A: Type, h: {False{} == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, h)

def clash.tf(-A: Type, h: {True{} == False{} : Bool}) -> A:
  Arr.C1.Bool.clash.tf(A, h)

# Soundness of a match update
# ---------------------------

# a match the walk may keep: dist in 1..32768 and at most i, len at most
# maxlen, and its len bytes at i equal those dist back
def valid(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +l: U32, +bd: U32) -> Bool:
  Bool.and(Nat.is_lt(0n, U32.to_nat(bd)), Bool.and(U32.is_le(bd, 32768), Bool.and(Nat.is_lt(U32.to_nat(bd), 1n+I), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(bd)))))))

def sub0(q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      {==}

def sub.pos(C: Nat, I: Nat, h: {Nat.is_lt(C, I) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(I, C)) == True{} : Bool}:
  match C I:
    case C 0n:
      clash.ft({Nat.is_lt(0n, Nat.sub(0n, C)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(C, 0n), True{}, Equal.sym(Bool, Nat.is_lt(C, 0n), False{}, Arr.V.Lt.no0(C)), h))
    case 0n 1n+(+i):
      {==}
    case 1n+(+c) 1n+(+i):
      sub.pos(c, i, h)

def sub.le(C: Nat, I: Nat) -> {Nat.is_lt(Nat.sub(I, C), 1n+I) == True{} : Bool}:
  match C I:
    case C 0n:
      {==}
    case 0n 1n+(+i):
      Nt.lt.self2(1n+i)
    case 1n+(+c) 1n+(+i):
      Nt.lt.succ(Nat.sub(i, c), 1n+i, sub.le(c, i))

def subself(I: Nat) -> {Nat.sub(I, I) == 0n : Nat}:
  match I:
    case 0n:
      {==}
    case 1n+(+i):
      subself(i)

# (1 + i) - x = 1 + (i - x) for x <= i
def subsucc(i: Nat, x: Nat, h: {Nat.is_lt(x, 1n+i) == True{} : Bool}) -> {Nat.sub(1n+i, x) == 1n+Nat.sub(i, x) : Nat}:
  match i x:
    case i 0n:
      Equal.cong(Nat, Nat, z => 1n+z, i, Nat.sub(i, 0n), Equal.sym(Nat, Nat.sub(i, 0n), i, sub0(i)))
    case 0n 1n+(+y):
      clash.ft({Nat.sub(1n, 1n+y) == 1n+Nat.sub(0n, 1n+y) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Arr.V.Lt.no0(y)), h))
    case 1n+(+j) 1n+(+y):
      subsucc(j, y, h)

def subsub(C: Nat, I: Nat, h: {Nat.is_lt(I, C) == False{} : Bool}) -> {Nat.sub(I, Nat.sub(I, C)) == C : Nat}:
  match C I:
    case 0n 0n:
      {==}
    case 0n 1n+(+i):
      Equal.trans(Nat, Nat.sub(1n+i, Nat.sub(1n+i, 0n)), Nat.sub(1n+i, 1n+i), 0n, Equal.cong(Nat, Nat, z => Nat.sub(1n+i, z), Nat.sub(1n+i, 0n), 1n+i, sub0(1n+i)), subself(i))
    case 1n+(+c) 0n:
      clash.tf({Nat.sub(0n, Nat.sub(0n, 1n+c)) == 1n+c : Nat}, h)
    case 1n+(+c) 1n+(+i):
      Equal.trans(Nat, Nat.sub(1n+i, Nat.sub(i, c)), 1n+Nat.sub(i, Nat.sub(i, c)), 1n+c, subsucc(i, Nat.sub(i, c), sub.le(c, i)), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(i, Nat.sub(i, c)), c, subsub(c, i, h)))

# a + 4 <= 4 + a + m, and 1 + c + 3 <= 4 + a + m for c < a
def le.add(+a: Nat, +m: Nat) -> {Nat.is_lt(a, 1n+Nat.add(a, m)) == True{} : Bool}:
  L.le.add(a, m)

def le.i4(+I: Nat, +ML: Nat) -> {Nat.is_lt(Nat.add(I, 4n), 1n+(4n+Nat.add(I, ML))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(I, 4n), 5n+Nat.add(I, ML)), Nat.is_lt(4n+I, 5n+Nat.add(I, ML)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 5n+Nat.add(I, ML)), Nat.add(I, 4n), 4n+I, L.add4z(I)), le.add(I, ML))

def le.c4(+C1: Nat, +I: Nat, +ML: Nat, +hlt: {Nat.is_lt(C1, I) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+C1, 3n), 1n+(4n+Nat.add(I, ML))) == True{} : Bool}:
  +e = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(C1, 3n), 3n+C1, Arr.C4.Nat.add_comm(C1, 3n))
  +h1 = L.lt.trans(C1, I, 1n+Nat.add(I, ML), hlt, le.add(I, ML))
  Equal.trans(Bool, Nat.is_lt(Nat.add(1n+C1, 3n), 5n+Nat.add(I, ML)), Nat.is_lt(4n+C1, 5n+Nat.add(I, ML)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 5n+Nat.add(I, ML)), Nat.add(1n+C1, 3n), 4n+C1, e), h1)

# valid from what the compare loop ends with
def Vupd.fin(+d: Nat, +t: Arr.D.BT, +i: U32, +c: U32, +maxlen: U32, +I: Nat, +C1: Nat, +more: Bool, +hI: {U32.to_nat(i) == I : Nat}, +ec1: {U32.to_nat((c - 1 : U32)) == C1 : Nat}, +hlt: {Nat.is_lt(C1, I) == True{} : Bool}, +hw: {U32.is_le((i - (c - 1) : U32), 32768) == True{} : Bool}, +gd: {L.Good(64n, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen) == True{} : Bool}) -> {valid(d, t, I, U32.to_nat(maxlen), L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen), (i - (c - 1) : U32)) == True{} : Bool}:
  +l = L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen)
  +ML = U32.to_nat(maxlen)
  +dd = (i - (c - 1) : U32)
  +rbv = L.rb(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen, Arr.AR.P2(d))
  +er = Arr.BP.and.l(L.eqrun(U32.to_nat(l), d, t, I, C1), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), rbv), gd)
  +lm = Arr.BP.and.l(Nat.is_lt(U32.to_nat(l), 1n+ML), rbv, Arr.BP.and.r(L.eqrun(U32.to_nat(l), d, t, I, C1), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), rbv), gd))
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.is_lt(I, C1), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.is_lt(I, U32.to_nat((c - 1 : U32))), Nat.is_lt(I, C1), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat((c - 1 : U32))), U32.to_nat(i), I, hI), Equal.cong(Nat, Bool, z => Nat.is_lt(I, z), U32.to_nat((c - 1 : U32)), C1, ec1)),
    Arr.V.Lt.asym(C1, I, hlt))
  +edd = Equal.trans(Nat, U32.to_nat(dd), Nat.sub(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.sub(I, C1), Arr.BP.U.sub(i, (c - 1 : U32), ge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.sub(I, U32.to_nat((c - 1 : U32))), Nat.sub(I, C1), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat((c - 1 : U32))), U32.to_nat(i), I, hI), Equal.cong(Nat, Nat, z => Nat.sub(I, z), U32.to_nat((c - 1 : U32)), C1, ec1)))
  +p0 = Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(dd)), Nat.is_lt(0n, Nat.sub(I, C1)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(dd), Nat.sub(I, C1), edd), sub.pos(C1, I, hlt))
  +p2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(dd), 1n+I), Nat.is_lt(Nat.sub(I, C1), 1n+I), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+I), U32.to_nat(dd), Nat.sub(I, C1), edd), sub.le(C1, I))
  +es = Equal.trans(Nat, Nat.sub(I, U32.to_nat(dd)), Nat.sub(I, Nat.sub(I, C1)), C1, Equal.cong(Nat, Nat, z => Nat.sub(I, z), U32.to_nat(dd), Nat.sub(I, C1), edd), subsub(C1, I, Arr.V.Lt.asym(C1, I, hlt)))
  +p4 = Equal.trans(Bool, L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd))), L.eqrun(U32.to_nat(l), d, t, I, C1), True{}, Equal.cong(Nat, Bool, z => L.eqrun(U32.to_nat(l), d, t, I, z), Nat.sub(I, U32.to_nat(dd)), C1, es), er)
  Arr.BP.and.mk(Nat.is_lt(0n, U32.to_nat(dd)), Bool.and(U32.is_le(dd, 32768), Bool.and(Nat.is_lt(U32.to_nat(dd), 1n+I), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd)))))), p0,
    Arr.BP.and.mk(U32.is_le(dd, 32768), Bool.and(Nat.is_lt(U32.to_nat(dd), 1n+I), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd))))), hw,
      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(dd), 1n+I), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd)))), p2,
        Arr.BP.and.mk(Nat.is_lt(U32.to_nat(l), 1n+ML), L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd))), lm, p4))))

# the compare loop's start: 4 equal bytes at I and C1, reading on from I + 4 and C1 + 4
def INV0(more: Bool, +maxlen: U32, +em: {U32.is_gt(maxlen, 4) == more : Bool}, +d: Nat, +t: Arr.D.BT, +i: U32, +c: U32, +I: Nat, +C1: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hc: {U32.to_nat(c) == 1n+C1 : Nat}, +e4: {L.eqrun(4n, d, t, I, C1) == True{} : Bool}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hbI: {Nat.is_lt(Nat.add(I, 4n), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hbC: {Nat.is_lt(Nat.add(1n+C1, 3n), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}) -> {L.Inv(more, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, maxlen) == True{} : Bool}:
  match more:
    case False{}:
      Arr.BP.and.mk(L.eqrun(4n, d, t, I, C1), Nat.is_lt(4n, 1n+U32.to_nat(maxlen)), e4, hm)
    case True{}:
      +ML = U32.to_nat(maxlen)
      +B = Nat.double(Nat.double(Arr.AR.P2(d)))
      +g = Equal.trans(Bool, Nat.is_gt(ML, U32.to_nat(4)), U32.is_gt(maxlen, 4), True{}, L.u.gt(maxlen, 4), em)
      +l4 = L.gt.lt(ML, U32.to_nat(4), g)
      +hb1 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(4)), B), Nat.is_lt(Nat.add(I, 4n), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 4n), B), U32.to_nat(i), I, hI), hbI)
      +ea = Equal.trans(Nat, U32.to_nat((i + 4 : U32)), Nat.add(U32.to_nat(i), U32.to_nat(4)), 4n+I, L.uadd(i, 4, B, hb1, L.Bd.lt(d, h2)),
        Equal.trans(Nat, Nat.add(U32.to_nat(i), 4n), Nat.add(I, 4n), 4n+I, Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(i), I, hI), L.add4z(I)))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(c), U32.to_nat(3)), B), Nat.is_lt(Nat.add(1n+C1, 3n), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 3n), B), U32.to_nat(c), 1n+C1, hc), hbC)
      +ec = Equal.trans(Nat, U32.to_nat((c + 3 : U32)), Nat.add(U32.to_nat(c), U32.to_nat(3)), 4n+C1, L.uadd(c, 3, B, hb2, L.Bd.lt(d, h2)),
        Equal.trans(Nat, Nat.add(U32.to_nat(c), 3n), Nat.add(1n+C1, 3n), 4n+C1, Equal.cong(Nat, Nat, z => Nat.add(z, 3n), U32.to_nat(c), 1n+C1, hc), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(C1, 3n), 3n+C1, Arr.C4.Nat.add_comm(C1, 3n))))
      Arr.BP.and.mk(L.eqrun(4n, d, t, I, C1), Bool.and(Nat.is_lt(4n, ML), Bool.and(Nat.is_eq(U32.to_nat((i + 4 : U32)), 4n+I), Nat.is_eq(U32.to_nat((c + 3 : U32)), 4n+C1))), e4,
        Arr.BP.and.mk(Nat.is_lt(4n, ML), Bool.and(Nat.is_eq(U32.to_nat((i + 4 : U32)), 4n+I), Nat.is_eq(U32.to_nat((c + 3 : U32)), 4n+C1)), l4,
          Arr.BP.and.mk(Nat.is_eq(U32.to_nat((i + 4 : U32)), 4n+I), Nat.is_eq(U32.to_nat((c + 3 : U32)), 4n+C1), L.is_eq.of(U32.to_nat((i + 4 : U32)), 4n+I, ea), L.is_eq.of(U32.to_nat((c + 3 : U32)), 4n+C1, ec))))

# A candidate c whose four bytes at c - 1 are first (the four at i), extended by
# the compare loop to l: (l, i - (c - 1)) is a valid match
def Vupd(+d: Nat, +t: Arr.D.BT, +i: U32, +c: U32, +first: U32, +maxlen: U32, +I: Nat, +C1: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hc: {U32.to_nat(c) == 1n+C1 : Nat}, +hlt: {Nat.is_lt(C1, I) == True{} : Bool},
    +hf: {first == L.V4(d, t, I) : U32}, +hok: {U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first) == True{} : Bool},
    +hw: {U32.is_le((i - (c - 1) : U32), 32768) == True{} : Bool},
    +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {valid(d, t, I, U32.to_nat(maxlen), L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen), (i - (c - 1) : U32)) == True{} : Bool}:
  +ML = U32.to_nat(maxlen)
  +P = Arr.AR.P2(d)
  +B = Nat.double(Nat.double(P))
  +ec1 = Equal.trans(Nat, U32.to_nat((c - 1 : U32)), Nat.sub(U32.to_nat(c), U32.to_nat(1)), C1,
    Arr.BP.U.sub(c, 1, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(1)), Nat.is_lt(1n+C1, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U32.to_nat(c), 1n+C1, hc), Arr.V.Lt.no0(C1))),
    Equal.trans(Nat, Nat.sub(U32.to_nat(c), U32.to_nat(1)), Nat.sub(C1, 0n), C1, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(1)), U32.to_nat(c), 1n+C1, hc), sub0(C1)))
  +v1 = L.ueq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first, hok)
  +v2 = Equal.trans(U32, L.V4(d, t, C1), L.V4(d, t, U32.to_nat((c - 1 : U32))), L.V4(d, t, I), Equal.cong(Nat, U32, z => L.V4(d, t, z), C1, U32.to_nat((c - 1 : U32)), Equal.sym(Nat, U32.to_nat((c - 1 : U32)), C1, ec1)), Equal.trans(U32, L.V4(d, t, U32.to_nat((c - 1 : U32))), first, L.V4(d, t, I), v1, hf))
  +e4 = L.v4.eq(d, t, I, C1, Equal.sym(U32, L.V4(d, t, C1), L.V4(d, t, I), v2))
  +hXc = Equal.trans(Bool, Nat.is_lt(1n+Pk.q4(Nat.add(ML, I)), P), Nat.is_lt(1n+Pk.q4(Nat.add(I, ML)), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), P), Nat.add(ML, I), Nat.add(I, ML), Arr.C4.Nat.add_comm(ML, I)), hX)
  +hY0 = L.pos.r(d, C1, I, ML, hlt, hX)
  +hY = Equal.trans(Bool, Nat.is_lt(1n+Pk.q4(Nat.add(ML, C1)), P), Nat.is_lt(1n+Pk.q4(Nat.add(C1, ML)), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), P), Nat.add(ML, C1), Nat.add(C1, ML), Arr.C4.Nat.add_comm(ML, C1)), hY0)
  +q = L.qb(Nat.add(I, ML), P, hX)
  +hbI = Nt.le.lt(Nat.add(I, 4n), 4n+Nat.add(I, ML), B, le.i4(I, ML), q)
  +hbC = Nt.le.lt(Nat.add(1n+C1, 3n), 4n+Nat.add(I, ML), B, le.c4(C1, I, ML, hlt), q)
  +more = U32.is_gt(maxlen, 4)
  +hi = INV0(more, maxlen, {==}, d, t, i, c, I, C1, hI, hc, e4, hm, h2, hbI, hbC)
  +gd = L.MWS(64n, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen, h2, hXc, hY, hi)
  Vupd.fin(d, t, i, c, maxlen, I, C1, more, hI, ec1, hlt, hw, gd)

# The walk's invariant
# --------------------

# every entry of a table is at most I (entries are positions + 1 below I + 1)
def tle(+I: Nat, t: Arr.D.BT) -> Bool:
  match t:
    case Arr.BTL{x}:
      Nat.is_lt(U32.to_nat(x), 1n+I)
    case Arr.BTN{l, r}:
      Bool.and(tle(I, l), tle(I, r))

def at.le.pick(c: Bool, +I: Nat, +x: U32, +y: U32, hx: {Nat.is_lt(U32.to_nat(x), 1n+I) == True{} : Bool}, hy: {Nat.is_lt(U32.to_nat(y), 1n+I) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Bool.pick(U32, c, x, y)), 1n+I) == True{} : Bool}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

def at.le(d: Nat, +I: Nat, t: Arr.D.BT, +k: Nat, +h: {tle(I, t) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(d, t, k)), 1n+I) == True{} : Bool}:
  match d t:
    case 0n Arr.BTL{x}:
      h
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(tle(I, l), tle(I, r), h)
      +hr = Arr.BP.and.r(tle(I, l), tle(I, r), h)
      at.le.pick(Nat.is_lt(k, Arr.AR.P2(e)), I, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e))), at.le(e, I, l, k, hl), at.le(e, I, r, Nat.sub(k, Arr.AR.P2(e)), hr))
    case 0n Arr.BTN{l, r}:
      {==}
    case 1n+e Arr.BTL{x}:
      {==}

# the kept match: none better than b0 yet, or a valid one longer than b0
def keep(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +b0: U32, +bl: U32, +bd: U32) -> Bool:
  Bool.or(U32.is_eq(bl, b0), Bool.and(U32.is_gt(bl, b0), valid(d, t, I, ML, bl, bd)))

# a live candidate: nonzero, at most I, and within the window
def cok(+I: Nat, +i: U32, +c: U32) -> Bool:
  Bool.and(U32.is_ne(c, 0), Bool.and(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I)))

def cinv(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +b0: U32, +i: U32, r: ChR) -> Bool:
  match r:
    case ChR{bl, bd, tail, cand, more}:
      Bool.and(keep(d, t, I, ML, b0, bl, bd), Bool.pick(Bool, more, cok(I, i, cand), True{}))

def pk(A: Bool, B: Bool, X: Bool, Y: Bool, +Z: Bool, +hz: {Z == True{} : Bool}) -> {Bool.pick(Bool, Bool.and(Bool.and(Bool.and(A, B), X), Y), Bool.and(A, Bool.and(B, Z)), True{}) == True{} : Bool}:
  match A B X Y:
    case False{} B X Y:
      {==}
    case True{} False{} X Y:
      {==}
    case True{} True{} False{} Y:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      hz

# a skip keeps the match and takes the next candidate from prev
def MSK(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +b0: U32, +tp: Arr.D.BT, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +nice: U32, +left: U32, +hk: {keep(d, t, I, ML, b0, bl, bd) == True{} : Bool}, +ht: {tle(I, tp) == True{} : Bool}) -> {cinv(d, t, I, ML, b0, i, mskip(tp, bl, bd, tail, c, i, nice, left)) == True{} : Bool}:
  +nx = Arr.AR.A.at(15n, tp, U32.to_nat(((c - 1) .&. 32767 : U32)))
  Arr.BP.and.mk(keep(d, t, I, ML, b0, bl, bd), Bool.pick(Bool, U32.is_ne(nx, 0) && U32.is_le((i - (nx - 1) : U32), 32768) && U32.is_lt(bl, nice) && U32.is_gt(left, 1), cok(I, i, nx), True{}), hk,
    pk(U32.is_ne(nx, 0), U32.is_le((i - (nx - 1) : U32), 32768), U32.is_lt(bl, nice), U32.is_gt(left, 1), Nat.is_lt(U32.to_nat(nx), 1n+I), at.le(15n, I, tp, U32.to_nat(((c - 1) .&. 32767 : U32)), ht)))

def or.r(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def gt.of.lt(x: Nat, y: Nat, h: {Nat.is_lt(y, x) == True{} : Bool}) -> {Nat.is_gt(x, y) == True{} : Bool}:
  match x y:
    case 0n y:
      clash.ft({Nat.is_gt(0n, y) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Arr.V.Lt.no0(y)), h))
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      gt.of.lt(a, b, h)

def ugt.nat(+x: U32, +y: U32, +h: {U32.is_gt(x, y) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(y), U32.to_nat(x)) == True{} : Bool}:
  L.gt.lt(U32.to_nat(x), U32.to_nat(y), Equal.trans(Bool, Nat.is_gt(U32.to_nat(x), U32.to_nat(y)), U32.is_gt(x, y), True{}, L.u.gt(x, y), h))

def ugt.of(+x: U32, +y: U32, +h: {Nat.is_lt(U32.to_nat(y), U32.to_nat(x)) == True{} : Bool}) -> {U32.is_gt(x, y) == True{} : Bool}:
  Equal.trans(Bool, U32.is_gt(x, y), Nat.is_gt(U32.to_nat(x), U32.to_nat(y)), True{}, Equal.sym(Bool, Nat.is_gt(U32.to_nat(x), U32.to_nat(y)), U32.is_gt(x, y), L.u.gt(x, y)), gt.of.lt(U32.to_nat(x), U32.to_nat(y), h))

# longer than the kept match: longer than b0
def gtb.e(e: Bool, +l: U32, +bl: U32, +b0: U32, +ee: {U32.is_eq(bl, b0) == e : Bool}, +X: Bool, +hg: {U32.is_gt(l, bl) == True{} : Bool}, +hk: {Bool.or(e, Bool.and(U32.is_gt(bl, b0), X)) == True{} : Bool}) -> {U32.is_gt(l, b0) == True{} : Bool}:
  match e:
    case True{}:
      Equal.trans(Bool, U32.is_gt(l, b0), U32.is_gt(l, bl), True{}, Equal.cong(U32, Bool, z => U32.is_gt(l, z), b0, bl, Equal.sym(U32, bl, b0, L.ueq(bl, b0, ee))), hg)
    case False{}:
      +g2 = Arr.BP.and.l(U32.is_gt(bl, b0), X, hk)
      ugt.of(l, b0, L.lt.trans(U32.to_nat(b0), U32.to_nat(bl), U32.to_nat(l), ugt.nat(bl, b0, g2), ugt.nat(l, bl, hg)))

# a nonzero U32 is 1 + its predecessor
def nzs.n(x: Nat, h: {Bool.not(Cmp.is_eq(Nat.cmp(x, 0n))) == True{} : Bool}) -> {x == 1n+Nat.sub(x, 1n) : Nat}:
  match x:
    case 0n:
      clash.ft({0n == 1n+Nat.sub(0n, 1n) : Nat}, h)
    case 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, y, Nat.sub(y, 0n), Equal.sym(Nat, Nat.sub(y, 0n), y, sub0(y)))

def nzs(+c: U32, +h: {U32.is_ne(c, 0) == True{} : Bool}) -> {U32.to_nat(c) == 1n+Nat.sub(U32.to_nat(c), 1n) : Nat}:
  nzs.n(U32.to_nat(c), Equal.trans(Bool, Bool.not(Cmp.is_eq(Nat.cmp(U32.to_nat(c), 0n))), U32.is_ne(c, 0), True{},
    Equal.cong(Cmp, Bool, z => Bool.not(Cmp.is_eq(z)), Nat.cmp(U32.to_nat(c), U32.to_nat(0)), U32.cmp(c, 0), Arr.BP.U.cmp(c, 0)), h))

# the update: a longer valid match replaces the kept one
def SU(+d: Nat, +t: Arr.D.BT, +I: Nat, +b0: U32, +tp: Arr.D.BT, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, better: Bool, +l: U32, +eb: {U32.is_gt(l, bl) == better : Bool}, +hI: {U32.to_nat(i) == I : Nat}, +hk: {keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd) == True{} : Bool}, +hc: {cok(I, i, c) == True{} : Bool}, +ht: {tle(I, tp) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}, +vl: {valid(d, t, I, U32.to_nat(maxlen), l, (i - (c - 1) : U32)) == True{} : Bool}) -> {cinv(d, t, I, U32.to_nat(maxlen), b0, i, mupd(d, t, tp, l, bl, bd, tail, c, (i - (c - 1) : U32), i, nice, left, better)) == True{} : Bool}:
  match better:
    case False{}:
      MSK(d, t, I, U32.to_nat(maxlen), b0, tp, bl, bd, tail, c, i, nice, left, hk, ht)
    case True{}:
      +g = gtb.e(U32.is_eq(bl, b0), l, bl, b0, {==}, valid(d, t, I, U32.to_nat(maxlen), bl, bd), eb, hk)
      +k2 = or.r(U32.is_eq(l, b0), Bool.and(U32.is_gt(l, b0), valid(d, t, I, U32.to_nat(maxlen), l, (i - (c - 1) : U32))), Arr.BP.and.mk(U32.is_gt(l, b0), valid(d, t, I, U32.to_nat(maxlen), l, (i - (c - 1) : U32)), g, vl))
      MSK(d, t, I, U32.to_nat(maxlen), b0, tp, l, (i - (c - 1) : U32), L.V4(d, t, U32.to_nat((i + l - 3 : U32))), c, i, nice, left, k2, ht)

def SE(+d: Nat, +t: Arr.D.BT, +I: Nat, +b0: U32, +tp: Arr.D.BT, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, ok: Bool, +eok: {U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first) == ok : Bool}, +hI: {U32.to_nat(i) == I : Nat}, +hk: {keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd) == True{} : Bool}, +hc: {cok(I, i, c) == True{} : Bool}, +ht: {tle(I, tp) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {cinv(d, t, I, U32.to_nat(maxlen), b0, i, mext(d, t, tp, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left, ok)) == True{} : Bool}:
  match ok:
    case False{}:
      MSK(d, t, I, U32.to_nat(maxlen), b0, tp, bl, bd, tail, c, i, nice, left, hk, ht)
    case True{}:
      +ne = Arr.BP.and.l(U32.is_ne(c, 0), Bool.and(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I)), hc)
      +r2 = Arr.BP.and.r(U32.is_ne(c, 0), Bool.and(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I)), hc)
      +hw = Arr.BP.and.l(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I), r2)
      +hcl = Arr.BP.and.r(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I), r2)
      +C1 = Nat.sub(U32.to_nat(c), 1n)
      +hc1 = nzs(c, ne)
      +hlt = Equal.trans(Bool, Nat.is_lt(1n+C1, 1n+I), Nat.is_lt(U32.to_nat(c), 1n+I), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+I), 1n+C1, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), 1n+C1, hc1)), hcl)
      +vl = Vupd(d, t, i, c, first, maxlen, I, C1, hI, hc1, hlt, hf, eok, hw, hm, h2, hX)
      SU(d, t, I, b0, tp, first, bl, bd, tail, c, i, maxlen, nice, left, U32.is_gt(L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen), bl), L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen), {==}, hI, hk, hc, ht, hf, hm, h2, hX, vl)

def SQ(+d: Nat, +t: Arr.D.BT, +I: Nat, +b0: U32, +tp: Arr.D.BT, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, same: Bool, +hI: {U32.to_nat(i) == I : Nat}, +hk: {keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd) == True{} : Bool}, +hc: {cok(I, i, c) == True{} : Bool}, +ht: {tle(I, tp) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {cinv(d, t, I, U32.to_nat(maxlen), b0, i, mtq(d, t, tp, first, bl, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left, same)) == True{} : Bool}:
  match same:
    case False{}:
      MSK(d, t, I, U32.to_nat(maxlen), b0, tp, bl, bd, tail, c, i, nice, left, hk, ht)
    case True{}:
      SE(d, t, I, b0, tp, first, bl, bd, tail, c, i, maxlen, nice, left, U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first), {==}, hI, hk, hc, ht, hf, hm, h2, hX)

# one step of the walk keeps the invariant
def SS(+d: Nat, +t: Arr.D.BT, +I: Nat, +b0: U32, +tp: Arr.D.BT, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, +hI: {U32.to_nat(i) == I : Nat}, +hk: {keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd) == True{} : Bool}, +hc: {cok(I, i, c) == True{} : Bool}, +ht: {tle(I, tp) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {cinv(d, t, I, U32.to_nat(maxlen), b0, i, mstep(d, t, tp, first, bl, bd, tail, c, i, maxlen, nice, left)) == True{} : Bool}:
  +J = (c - 1 + D.pick(U32.is_lt(bl, 3), 3, bl) - 3 : U32)
  SQ(d, t, I, b0, tp, first, bl, bd, tail, c, i, maxlen, nice, left, U32.is_eq(L.V4(d, t, U32.to_nat(J)), tail), hI, hk, hc, ht, hf, hm, h2, hX)

# Soundness of the walk: the kept match stays b0 or a valid longer one
def SND(fuel: Nat, +d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, +r: ChR, +i: U32, +maxlen: U32, +nice: U32, +left: U32, +I: Nat, +b0: U32,
    +hI: {U32.to_nat(i) == I : Nat}, +ht: {tle(I, tp) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool},
    +hr: {cinv(d, t, I, U32.to_nat(maxlen), b0, i, r) == True{} : Bool}) -> {cinv(d, t, I, U32.to_nat(maxlen), b0, i, mloop(fuel, d, t, tp, first, r, i, maxlen, nice, left)) == True{} : Bool}:
  match fuel r:
    case 0n r:
      hr
    case 1n+(+p) ChR{+bl, +bd, +tail, +cand, more}:
      match more:
        case False{}:
          Arr.BP.and.mk(keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd), True{}, Arr.BP.and.l(keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd), True{}, hr), {==})
        case True{}:
          +hk = Arr.BP.and.l(keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd), cok(I, i, cand), hr)
          +hc = Arr.BP.and.r(keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd), cok(I, i, cand), hr)
          +s1 = SS(d, t, I, b0, tp, first, bl, bd, tail, cand, i, maxlen, nice, left, hI, hk, hc, ht, hf, hm, h2, hX)
          SND(p, d, t, tp, first, mstep(d, t, tp, first, bl, bd, tail, cand, i, maxlen, nice, left), i, maxlen, nice, (left - 1 : U32), I, b0, hI, ht, hf, hm, h2, hX, s1)

# The 3-byte hit
# --------------

# the low three bytes of the xor of two words, bytewise
def x3.core(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) -> {U32.and(16777215, U32.xor(By.b4(a0, a1, a2, a3), By.b4(b0, b1, b2, b3))) == By.b4(Word.xor(8n, a0, b0), Word.xor(8n, a1, b1), Word.xor(8n, a2, b2), Word.zero(8n)) : U32}:
  match a0 a1 a2 a3 b0 b1 b2 b3:
    case WCon{a00, WCon{a01, WCon{a02, WCon{a03, WCon{a04, WCon{a05, WCon{a06, WCon{a07, WNil{}}}}}}}}} WCon{a10, WCon{a11, WCon{a12, WCon{a13, WCon{a14, WCon{a15, WCon{a16, WCon{a17, WNil{}}}}}}}}} WCon{a20, WCon{a21, WCon{a22, WCon{a23, WCon{a24, WCon{a25, WCon{a26, WCon{a27, WNil{}}}}}}}}} WCon{a30, WCon{a31, WCon{a32, WCon{a33, WCon{a34, WCon{a35, WCon{a36, WCon{a37, WNil{}}}}}}}}} WCon{b00, WCon{b01, WCon{b02, WCon{b03, WCon{b04, WCon{b05, WCon{b06, WCon{b07, WNil{}}}}}}}}} WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WNil{}}}}}}}}} WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WNil{}}}}}}}}} WCon{b30, WCon{b31, WCon{b32, WCon{b33, WCon{b34, WCon{b35, WCon{b36, WCon{b37, WNil{}}}}}}}}}:
      {==}

def z8(x: Word(8n), h: {x == Word.zero(8n) : Word(8n)}) -> {L.iszero(8n, x) == True{} : Bool}:
  %Equal.sym(Word(8n), x, Word.zero(8n), h) : {L.iszero(8n, _) == True{} : Bool}
  {==}

# xor-and-mask zero: the three low bytes agree
# weq is symmetric
def xsym.w(n: Nat, x: Word(n), y: Word(n), h: {L.iszero(n, Word.xor(n, y, x)) == True{} : Bool}) -> {L.iszero(n, Word.xor(n, x, y)) == True{} : Bool}:
  match n x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +r}:
      xsym.w(p, s, r, h)
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +r}:
      h
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +r}:
      h
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +r}:
      xsym.w(p, s, r, h)

def xsym(+x: Word(8n), +y: Word(8n), h: {L.iszero(8n, Word.xor(8n, y, x)) == True{} : Bool}) -> {L.weq(x, y) == True{} : Bool}:
  xsym.w(8n, x, y, h)

def x3.eq(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat, h: {U32.is_eq(U32.and(U32.xor(L.V4(d, t, b), L.V4(d, t, a)), 16777215), 0) == True{} : Bool}) -> {L.eqrun(3n, d, t, a, b) == True{} : Bool}:
  +B0 = Lb.Bt(d, t, b)
  +B1 = Lb.Bt(d, t, 1n+b)
  +B2 = Lb.Bt(d, t, 2n+b)
  +B3 = Lb.Bt(d, t, 3n+b)
  +A0 = Lb.Bt(d, t, a)
  +A1 = Lb.Bt(d, t, 1n+a)
  +A2 = Lb.Bt(d, t, 2n+a)
  +A3 = Lb.Bt(d, t, 3n+a)
  +e = Equal.trans(U32, By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n)), U32.and(U32.xor(L.V4(d, t, b), L.V4(d, t, a)), 16777215), 0, Equal.sym(U32, U32.and(U32.xor(L.V4(d, t, b), L.V4(d, t, a)), 16777215), By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n)), Equal.trans(U32, U32.and(U32.xor(L.V4(d, t, b), L.V4(d, t, a)), 16777215), U32.and(16777215, U32.xor(L.V4(d, t, b), L.V4(d, t, a))), By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n)), By.and_comm(U32.xor(L.V4(d, t, b), L.V4(d, t, a)), 16777215), x3.core(B0, B1, B2, B3, A0, A1, A2, A3))), L.ueq0(U32.and(U32.xor(L.V4(d, t, b), L.V4(d, t, a)), 16777215), h))
  +k0 = Equal.trans(Word(8n), Word.xor(8n, B0, A0), By.byte0(By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Word.xor(8n, B0, A0), By.byte0_b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Equal.cong(U32, Word(8n), w => By.byte0(w), By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n)), 0, e))
  +k1 = Equal.trans(Word(8n), Word.xor(8n, B1, A1), By.byte1(By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte1(By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Word.xor(8n, B1, A1), By.byte1_b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Equal.cong(U32, Word(8n), w => By.byte1(w), By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n)), 0, e))
  +k2 = Equal.trans(Word(8n), Word.xor(8n, B2, A2), By.byte2(By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte2(By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Word.xor(8n, B2, A2), By.byte2_b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n))), Equal.cong(U32, Word(8n), w => By.byte2(w), By.b4(Word.xor(8n, B0, A0), Word.xor(8n, B1, A1), Word.xor(8n, B2, A2), Word.zero(8n)), 0, e))
  Arr.BP.and.mk(L.weq(A0, B0), Bool.and(L.weq(A1, B1), Bool.and(L.weq(A2, B2), True{})), xsym(A0, B0, z8(Word.xor(8n, B0, A0), k0)),
    Arr.BP.and.mk(L.weq(A1, B1), Bool.and(L.weq(A2, B2), True{}), xsym(A1, B1, z8(Word.xor(8n, B1, A1), k1)),
      Arr.BP.and.mk(L.weq(A2, B2), True{}, xsym(A2, B2, z8(Word.xor(8n, B2, A2), k2)), {==})))
