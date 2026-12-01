# L6, the lazy step: ld_step on mirrored state follows a model; the
# lookahead chain (lc_loop) emits the earlier match starts as literals
# while a later match is better, then the match. See PROOF-PLAN.md (LZ77
# layer).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzg.bend as G
import ./lzr.bend as R
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./link.bend as Lk
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# Model of the lookahead chain
# ----------------------------

type MC is Data:
  MC{tb: T.MT, s: S.TS, i: U32, bl: U32, bd: U32, left: U32, fin: Bool}

def lcr(+t: Arr.D.BT, +Dk: Nat, r: MC) -> D.Lc:
  match r:
    case MC{tb, s, i, bl, bd, left, fin}:
      D.Lc{T.mtr(t, tb), S.tsr(Dk, s), i, bl, bd, left, fin}

def slit(s: S.TS, +b: U32) -> S.TS:
  match s:
    case S.TS{ks, ob, mk}:
      S.TS{Con{P.TML{b}, ks}, ob, mk}

def snt(s: S.TS) -> U32:
  match s:
    case S.TS{ks, ob, mk}:
      S.mnt(ks)

# the walk at i after inserting i (chain cap, b0)
def wR(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +nice: U32, +chain: U32, +b0: U32) -> C.ChR:
  +M = T.mix(d, t, th, tp, i)
  +F = L.V4(d, t, U32.to_nat(i))
  C.mloop(U32.to_nat(chain), d, t, T.mtp(M), F, G.mstart(d, t, F, L.V4(d, t, U32.to_nat(G.mj2(i, P.mc3(M)))), P.mc3(M), P.mc4(M), i, chain, nice, b0), i, G.mml(i, n), nice, chain)

# lc_cmp's test
def lbet(+nt: U32, +left: U32, +bl: U32, +bd: U32, +l: U32, +d: U32) -> Bool:
  U32.is_gt(left, 1) && U32.is_lt(nt, 32760) && U32.is_ge(l, bl) && U32.is_gt((4 * (l - bl) + U32.from_nat(U32.log2(bd)) : U32), (2 + U32.from_nat(U32.log2(d)) : U32))

# lc_better
def lbt(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +nl: U32, +nd: U32, +left: U32, better: Bool) -> MC:
  match better:
    case True{}:
      MC{T.MT{th, tp}, slit(s, Pk.M.byte(d, t, U32.to_nat((i - 2 : U32)))), i, nl, nd, (left - 1 : U32), False{}}
    case False{}:
      MC{T.iloop(U32.to_nat((bl - 2 : U32)), d, t, th, tp, i, n), s, (i + bl - 2 : U32), bl, bd, left, True{}}

# lc_cmp on the walk's result
def lcm(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, r: C.ChR) -> MC:
  match r:
    case C.ChR{+nl, +nd, +tail, +cand, +more}:
      lbt(d, t, th, tp, s, i, n, bl, bd, nl, nd, left, lbet(snt(s), left, bl, bd, nl, nd))

# lc_next after ins_at at i
def lnx(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, ok: Bool) -> MC:
  match ok:
    case True{}:
      +M = T.mix(d, t, th, tp, i)
      lcm(d, t, T.mth(M), T.mtp(M), s, (i + 1 : U32), n, bl, bd, left, wR(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32)))
    case False{}:
      lcm(d, t, th, tp, s, (i + 1 : U32), n, bl, bd, left, C.ChR{(bl - 1 : U32), 0, 0, 0, False{}})

# lc_nice
def lnice(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, take: Bool) -> MC:
  match take:
    case True{}:
      MC{T.iloop(U32.to_nat((bl - 1 : U32)), d, t, th, tp, i, n), s, (i + bl - 1 : U32), bl, bd, left, True{}}
    case False{}:
      lnx(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, U32.is_lt((i + 3 : U32), n))

# lc_step
def lstep(+d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, r: MC) -> MC:
  match r:
    case MC{tb, +s, +i, +bl, +bd, +left, fin}:
      match tb:
        case T.MT{+th, +tp}:
          lnice(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, U32.is_ge(bl, nice))

# lc_loop
def mlc(fuel: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, r: MC) -> MC:
  match fuel:
    case 0n:
      r
    case 1n+p:
      match r:
        case MC{tb, s, i, bl, bd, left, fin}:
          match fin:
            case True{}:
              MC{tb, s, i, bl, bd, left, True{}}
            case False{}:
              mlc(p, d, t, n, ch, nice, lstep(d, t, n, ch, nice, MC{tb, s, i, bl, bd, left, False{}}))

# Reads in bounds
# ---------------

# both token words inside the store
def tkb(+Dk: Nat, +nt: U32) -> Bool:
  Bool.and(Nat.is_lt(U32.to_nat((nt << 1n : U32)), Arr.AR.P2(Dk)), Nat.is_lt(U32.to_nat(((nt << 1n) + 1 : U32)), Arr.AR.P2(Dk)))

# the walk's reads (RG's hypotheses)
def wch(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +nice: U32, +chain: U32, +b0: U32) -> Bool:
  +M = T.mix(d, t, th, tp, i)
  +F = L.V4(d, t, U32.to_nat(i))
  +c3 = P.mc3(M)
  +v = L.V4(d, t, U32.to_nat(G.mj2(i, c3)))
  Bool.and(C.wb(d, i), Bool.and(C.wb(d, G.mj2(i, c3)), Bool.and(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chain), d, t, T.mtp(M), F, G.mstart(d, t, F, v, c3, P.mc4(M), i, chain, nice, b0), i, G.mml(i, n), nice, chain))))

def bbt(+d: Nat, +Dk: Nat, +s: S.TS, +i: U32, +n: U32, +bl: U32, better: Bool) -> Bool:
  match better:
    case True{}:
      Bool.and(Nat.is_lt(U32.to_nat(U32.shrn((i - 2 : U32), 2n)), Arr.AR.P2(d)), tkb(Dk, snt(s)))
    case False{}:
      T.ib(U32.to_nat((bl - 2 : U32)), d, i, n)

def bcm(+d: Nat, +Dk: Nat, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, r: C.ChR) -> Bool:
  match r:
    case C.ChR{+nl, +nd, +tail, +cand, +more}:
      bbt(d, Dk, s, i, n, bl, lbet(snt(s), left, bl, bd, nl, nd))

def bnx(+d: Nat, +Dk: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, ok: Bool) -> Bool:
  match ok:
    case True{}:
      Bool.and(wch(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32)), bcm(d, Dk, s, (i + 1 : U32), n, bl, bd, left, wR(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32))))
    case False{}:
      bcm(d, Dk, s, (i + 1 : U32), n, bl, bd, left, C.ChR{(bl - 1 : U32), 0, 0, 0, False{}})

def bnice(+d: Nat, +Dk: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, take: Bool) -> Bool:
  match take:
    case True{}:
      T.ib(U32.to_nat((bl - 1 : U32)), d, i, n)
    case False{}:
      bnx(d, Dk, t, th, tp, s, i, n, bl, bd, left, ch, nice, U32.is_lt((i + 3 : U32), n))

def bst(+d: Nat, +Dk: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, r: MC) -> Bool:
  match r:
    case MC{tb, +s, +i, +bl, +bd, +left, fin}:
      match tb:
        case T.MT{+th, +tp}:
          bnice(d, Dk, t, th, tp, s, i, n, bl, bd, left, ch, nice, U32.is_ge(bl, nice))

def blc(fuel: Nat, +d: Nat, +Dk: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, r: MC) -> Bool:
  match fuel:
    case 0n:
      True{}
    case 1n+p:
      match r:
        case MC{+tb, +s, +i, +bl, +bd, +left, fin}:
          match fin:
            case True{}:
              True{}
            case False{}:
              Bool.and(bst(d, Dk, t, n, ch, nice, MC{tb, s, i, bl, bd, left, False{}}), blc(p, d, Dk, t, n, ch, nice, lstep(d, t, n, ch, nice, MC{tb, s, i, bl, bd, left, False{}})))

# Refinement of the lookahead chain
# ---------------------------------

def by9(+d: Nat, +t: Arr.D.BT, +k: Nat) -> {Nat.is_lt(U32.to_nat(Pk.M.byte(d, t, k)), Arr.AR.P2(9n)) == True{} : Bool}:
  L.lt.trans(U32.to_nat(Pk.M.byte(d, t, k)), Arr.AR.P2(8n), Arr.AR.P2(9n), S.BY8(d, t, k), {==})

def RBT(better: Bool, +d: Nat, +Dk: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool},
    +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool},
    +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +n: U32, +bl: U32, +bd: U32, +nl: U32, +nd: U32, +left: U32,
    +hb: {bbt(d, Dk, S.TS{ks, ob, mk}, i, n, bl, better) == True{} : Bool})
    -> {D.lc_better(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, nl, nd, left, better) == lcr(t, Dk, lbt(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, nl, nd, left, better)) : D.Lc}:
  match better:
    case True{}:
      +B = Pk.M.byte(d, t, U32.to_nat((i - 2 : U32)))
      +NT = S.mnt(ks)
      +hi = Arr.BP.and.l(Nat.is_lt(U32.to_nat(U32.shrn((i - 2 : U32), 2n)), Arr.AR.P2(d)), tkb(Dk, NT), hb)
      +hk = Arr.BP.and.r(Nat.is_lt(U32.to_nat(U32.shrn((i - 2 : U32), 2n)), Arr.AR.P2(d)), tkb(Dk, NT), hb)
      +h0 = Arr.BP.and.l(Nat.is_lt(U32.to_nat((NT << 1n : U32)), Arr.AR.P2(Dk)), Nat.is_lt(U32.to_nat(((NT << 1n) + 1 : U32)), Arr.AR.P2(Dk)), hk)
      +h1 = Arr.BP.and.r(Nat.is_lt(U32.to_nat((NT << 1n : U32)), Arr.AR.P2(Dk)), Nat.is_lt(U32.to_nat(((NT << 1n) + 1 : U32)), Arr.AR.P2(Dk)), hk)
      Equal.trans(D.Lc, D.lc_lit(Words.byte_at(Arr.AR.toArr(t), (i - 2 : U32)), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, ob, mk}), i, nl, nd, left), D.lc_imp(D.ts_lit(S.tsr(Dk, S.TS{ks, ob, mk}), B), D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i, nl, nd, left), lcr(t, Dk, lbt(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, nl, nd, left, True{})),
        Equal.cong(Array<U32> & U32, D.Lc, r => D.lc_lit(r, Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, ob, mk}), i, nl, nd, left), Words.byte_at(Arr.AR.toArr(t), (i - 2 : U32)), (Arr.AR.toArr(t), B), Lk.byte_at.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (i - 2 : U32), hi)),
        Equal.cong(D.Ts & Bool, D.Lc, r => D.lc_imp(r, D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i, nl, nd, left), D.ts_lit(S.tsr(Dk, S.TS{ks, ob, mk}), B), (S.tsr(Dk, S.TS{Con{P.TML{B}, ks}, ob, mk}), U32.is_eq(((NT + 1) .&. mk : U32), 0)),
          S.LIT(Dk, hDk, ks, ob, mk, B, by9(d, t, U32.to_nat((i - 2 : U32))), h0, h1)))
    case False{}:
      Equal.cong(D.In, D.Lc, x => D.Lc{x, S.tsr(Dk, S.TS{ks, ob, mk}), (i + bl - 2 : U32), bl, bd, left, True{}}, D.ins_loop(U32.to_nat((bl - 2 : U32)), D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i, n), T.mtr(t, T.iloop(U32.to_nat((bl - 2 : U32)), d, t, th, tp, i, n)),
        T.IL(U32.to_nat((bl - 2 : U32)), d, t, h, hd, th, hth, tp, htp, i, n, hb))

def RCM(r: C.ChR, +d: Nat, +Dk: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool},
    +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool},
    +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +first: U32, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32,
    +hb: {bcm(d, Dk, S.TS{ks, ob, mk}, i, n, bl, bd, left, r) == True{} : Bool})
    -> {D.lc_cmp(C.chr(t, tp, first, r), Arr.AR.toArr(th), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), i, n, bl, bd, left) == lcr(t, Dk, lcm(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, r)) : D.Lc}:
  match r:
    case C.ChR{+nl, +nd, +tail, +cand, +more}:
      RBT(lbet(S.mnt(ks), left, bl, bd, nl, nd), d, Dk, t, h, hd, hDk, th, hth, tp, htp, ks, ob, mk, i, n, bl, bd, nl, nd, left, hb)

def RNX(ok: Bool, +d: Nat, +Dk: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool},
    +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool},
    +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32,
    +eok: {U32.is_lt((i + 3 : U32), n) == ok : Bool},
    +hb: {bnx(d, Dk, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, ok) == True{} : Bool})
    -> {D.lc_next(D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice) == lcr(t, Dk, lnx(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, ok)) : D.Lc}:
  match ok:
    case True{}:
      +M = T.mix(d, t, th, tp, i)
      +th1 = T.mth(M)
      +tp1 = T.mtp(M)
      +c4 = P.mc4(M)
      +c3 = P.mc3(M)
      +F = L.V4(d, t, U32.to_nat(i))
      +v = L.V4(d, t, U32.to_nat(G.mj2(i, c3)))
      +b0 = (bl - 1 : U32)
      +chn = (ch >> 1n : U32)
      +WR = wR(d, t, th, tp, i, n, nice, chn, b0)
      +hw = Arr.BP.and.l(wch(d, t, th, tp, i, n, nice, chn, b0), bcm(d, Dk, S.TS{ks, ob, mk}, (i + 1 : U32), n, bl, bd, left, WR), hb)
      +hc = Arr.BP.and.r(wch(d, t, th, tp, i, n, nice, chn, b0), bcm(d, Dk, S.TS{ks, ob, mk}, (i + 1 : U32), n, bl, bd, left, WR), hb)
      +w1 = Arr.BP.and.l(C.wb(d, i), Bool.and(C.wb(d, G.mj2(i, c3)), Bool.and(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chn), d, t, tp1, F, G.mstart(d, t, F, v, c3, c4, i, chn, nice, b0), i, G.mml(i, n), nice, chn))), hw)
      +r1 = Arr.BP.and.r(C.wb(d, i), Bool.and(C.wb(d, G.mj2(i, c3)), Bool.and(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chn), d, t, tp1, F, G.mstart(d, t, F, v, c3, c4, i, chn, nice, b0), i, G.mml(i, n), nice, chn))), hw)
      +w2 = Arr.BP.and.l(C.wb(d, G.mj2(i, c3)), Bool.and(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chn), d, t, tp1, F, G.mstart(d, t, F, v, c3, c4, i, chn, nice, b0), i, G.mml(i, n), nice, chn)), r1)
      +r2 = Arr.BP.and.r(C.wb(d, G.mj2(i, c3)), Bool.and(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chn), d, t, tp1, F, G.mstart(d, t, F, v, c3, c4, i, chn, nice, b0), i, G.mml(i, n), nice, chn)), r1)
      +w3 = Arr.BP.and.l(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chn), d, t, tp1, F, G.mstart(d, t, F, v, c3, c4, i, chn, nice, b0), i, G.mml(i, n), nice, chn), r2)
      +wl = Arr.BP.and.r(C.wb(d, G.mj3(b0, c3, i, F, v)), C.bloop(U32.to_nat(chn), d, t, tp1, F, G.mstart(d, t, F, v, c3, c4, i, chn, nice, b0), i, G.mml(i, n), nice, chn), r2)
      +pf = T.INSf(True{}, d, t, th, tp, i, hth, htp)
      +hth1 = Arr.BP.and.l(Arr.AR.perf(17n, th1), Arr.AR.perf(15n, tp1), pf)
      +htp1 = Arr.BP.and.r(Arr.AR.perf(17n, th1), Arr.AR.perf(15n, tp1), pf)
      +hbin = Equal.trans(Bool, T.bin(d, i, U32.is_lt((i + 3 : U32), n)), T.bin(d, i, True{}), True{}, Equal.cong(Bool, Bool, z => T.bin(d, i, z), U32.is_lt((i + 3 : U32), n), True{}, eok), w1)
      +e1 = Equal.trans(D.Ix, D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), T.ixr(t, T.mins(d, t, th, tp, i, U32.is_lt((i + 3 : U32), n))), T.ixr(t, M),
        T.IA(d, t, h, hd, th, hth, tp, htp, i, n, hbin),
        Equal.cong(Bool, D.Ix, z => T.ixr(t, T.mins(d, t, th, tp, i, z)), U32.is_lt((i + 3 : U32), n), True{}, eok))
      +e2 = Equal.trans(D.Ch, D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, b0, U32.is_lt((i + 3 : U32), n)), D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, b0, True{}), C.chr(t, tp1, F, WR),
        Equal.cong(Bool, D.Ch, z => D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, b0, z), U32.is_lt((i + 3 : U32), n), True{}, eok),
        G.RG(d, t, h, hd, tp1, htp1, i, n, c4, c3, chn, nice, b0, w1, w2, w3, wl))
      Equal.trans(D.Lc, D.lc_next(D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice), D.lc_next(T.ixr(t, M), S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice), lcr(t, Dk, lnx(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, True{})),
        Equal.cong(D.Ix, D.Lc, x => D.lc_next(x, S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice), D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), T.ixr(t, M), e1),
        Equal.trans(D.Lc, D.lc_cmp(D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, b0, U32.is_lt((i + 3 : U32), n)), Arr.AR.toArr(th1), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), (i + 1 : U32), n, bl, bd, left), D.lc_cmp(C.chr(t, tp1, F, WR), Arr.AR.toArr(th1), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), (i + 1 : U32), n, bl, bd, left), lcr(t, Dk, lnx(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, True{})),
          Equal.cong(D.Ch, D.Lc, c => D.lc_cmp(c, Arr.AR.toArr(th1), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), (i + 1 : U32), n, bl, bd, left), D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, b0, U32.is_lt((i + 3 : U32), n)), C.chr(t, tp1, F, WR), e2),
          RCM(WR, d, Dk, t, h, hd, hDk, th1, hth1, tp1, htp1, ks, ob, mk, F, (i + 1 : U32), n, bl, bd, left, hc)))
    case False{}:
      +b0 = (bl - 1 : U32)
      +chn = (ch >> 1n : U32)
      +hbin = Equal.trans(Bool, T.bin(d, i, U32.is_lt((i + 3 : U32), n)), T.bin(d, i, False{}), True{}, Equal.cong(Bool, Bool, z => T.bin(d, i, z), U32.is_lt((i + 3 : U32), n), False{}, eok), {==})
      +e1 = Equal.trans(D.Ix, D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), T.ixr(t, T.mins(d, t, th, tp, i, U32.is_lt((i + 3 : U32), n))), T.ixr(t, T.MI{th, tp, 0, 0}),
        T.IA(d, t, h, hd, th, hth, tp, htp, i, n, hbin),
        Equal.cong(Bool, D.Ix, z => T.ixr(t, T.mins(d, t, th, tp, i, z)), U32.is_lt((i + 3 : U32), n), False{}, eok))
      +e2 = Equal.cong(Bool, D.Ch, z => D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, 0, 0, chn, nice, b0, z), U32.is_lt((i + 3 : U32), n), False{}, eok)
      Equal.trans(D.Lc, D.lc_next(D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice), D.lc_next(T.ixr(t, T.MI{th, tp, 0, 0}), S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice), lcr(t, Dk, lnx(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, False{})),
        Equal.cong(D.Ix, D.Lc, x => D.lc_next(x, S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice), D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), T.ixr(t, T.MI{th, tp, 0, 0}), e1),
        Equal.trans(D.Lc, D.lc_cmp(D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, 0, 0, chn, nice, b0, U32.is_lt((i + 3 : U32), n)), Arr.AR.toArr(th), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), (i + 1 : U32), n, bl, bd, left), D.lc_cmp(C.chr(t, tp, 0, C.ChR{b0, 0, 0, 0, False{}}), Arr.AR.toArr(th), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), (i + 1 : U32), n, bl, bd, left), lcr(t, Dk, lnx(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, False{})),
          Equal.cong(D.Ch, D.Lc, c => D.lc_cmp(c, Arr.AR.toArr(th), D.ts_nt(S.tsr(Dk, S.TS{ks, ob, mk})), (i + 1 : U32), n, bl, bd, left), D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, 0, 0, chn, nice, b0, U32.is_lt((i + 3 : U32), n)), C.chr(t, tp, 0, C.ChR{b0, 0, 0, 0, False{}}), e2),
          RCM(C.ChR{b0, 0, 0, 0, False{}}, d, Dk, t, h, hd, hDk, th, hth, tp, htp, ks, ob, mk, 0, (i + 1 : U32), n, bl, bd, left, hb)))

def RNI(take: Bool, +d: Nat, +Dk: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool},
    +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool},
    +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32,
    +hb: {bnice(d, Dk, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, take) == True{} : Bool})
    -> {D.lc_nice(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, S.tsr(Dk, S.TS{ks, ob, mk}), i, n, bl, bd, left, ch, nice, take) == lcr(t, Dk, lnice(d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, take)) : D.Lc}:
  match take:
    case True{}:
      Equal.cong(D.In, D.Lc, x => D.Lc{x, S.tsr(Dk, S.TS{ks, ob, mk}), (i + bl - 1 : U32), bl, bd, left, True{}}, D.ins_loop(U32.to_nat((bl - 1 : U32)), D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i, n), T.mtr(t, T.iloop(U32.to_nat((bl - 1 : U32)), d, t, th, tp, i, n)),
        T.IL(U32.to_nat((bl - 1 : U32)), d, t, h, hd, th, hth, tp, htp, i, n, hb))
    case False{}:
      RNX(U32.is_lt((i + 3 : U32), n), d, Dk, t, h, hd, hDk, th, hth, tp, htp, ks, ob, mk, i, n, bl, bd, left, ch, nice, {==}, hb)

# the step's tables stay perfect
def cperf(r: MC) -> Bool:
  match r:
    case MC{tb, s, i, bl, bd, left, fin}:
      P.mperf(tb)

def LBP(better: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +nl: U32, +nd: U32, +left: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {cperf(lbt(d, t, th, tp, s, i, n, bl, bd, nl, nd, left, better)) == True{} : Bool}:
  match better:
    case True{}:
      Arr.BP.and.mk(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hth, htp)
    case False{}:
      P.ILP(U32.to_nat((bl - 2 : U32)), d, t, th, tp, i, n, hth, htp)

def LCP(r: C.ChR, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {cperf(lcm(d, t, th, tp, s, i, n, bl, bd, left, r)) == True{} : Bool}:
  match r:
    case C.ChR{+nl, +nd, +tail, +cand, +more}:
      LBP(lbet(snt(s), left, bl, bd, nl, nd), d, t, th, tp, s, i, n, bl, bd, nl, nd, left, hth, htp)

def LNP(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {cperf(lnx(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, ok)) == True{} : Bool}:
  match ok:
    case True{}:
      +M = T.mix(d, t, th, tp, i)
      +pf = T.INSf(True{}, d, t, th, tp, i, hth, htp)
      LCP(wR(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32)), d, t, T.mth(M), T.mtp(M), s, (i + 1 : U32), n, bl, bd, left, Arr.BP.and.l(Arr.AR.perf(17n, T.mth(M)), Arr.AR.perf(15n, T.mtp(M)), pf), Arr.BP.and.r(Arr.AR.perf(17n, T.mth(M)), Arr.AR.perf(15n, T.mtp(M)), pf))
    case False{}:
      LCP(C.ChR{(bl - 1 : U32), 0, 0, 0, False{}}, d, t, th, tp, s, (i + 1 : U32), n, bl, bd, left, hth, htp)

def LIP(take: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {cperf(lnice(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, take)) == True{} : Bool}:
  match take:
    case True{}:
      P.ILP(U32.to_nat((bl - 1 : U32)), d, t, th, tp, i, n, hth, htp)
    case False{}:
      LNP(U32.is_lt((i + 3 : U32), n), d, t, th, tp, s, i, n, bl, bd, left, ch, nice, hth, htp)

# lc_loop on mirrored state follows mlc
def RLC(fuel: Nat, +d: Nat, +Dk: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool},
    +n: U32, +ch: U32, +nice: U32, r: MC, +hp: {cperf(r) == True{} : Bool}, +hb: {blc(fuel, d, Dk, t, n, ch, nice, r) == True{} : Bool})
    -> {D.lc_loop(fuel, lcr(t, Dk, r), n, ch, nice) == lcr(t, Dk, mlc(fuel, d, t, n, ch, nice, r)) : D.Lc}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+p):
      match r:
        case MC{tb, s, +i, +bl, +bd, +left, fin}:
          match tb:
            case T.MT{+th, +tp}:
              match s:
                case S.TS{+ks, +ob, +mk}:
                  match fin:
                    case True{}:
                      {==}
                    case False{}:
                      +R1 = lstep(d, t, n, ch, nice, MC{T.MT{th, tp}, S.TS{ks, ob, mk}, i, bl, bd, left, False{}})
                      +hth = Arr.BP.and.l(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hp)
                      +htp = Arr.BP.and.r(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hp)
                      +h1 = Arr.BP.and.l(bst(d, Dk, t, n, ch, nice, MC{T.MT{th, tp}, S.TS{ks, ob, mk}, i, bl, bd, left, False{}}), blc(p, d, Dk, t, n, ch, nice, R1), hb)
                      +h2 = Arr.BP.and.r(bst(d, Dk, t, n, ch, nice, MC{T.MT{th, tp}, S.TS{ks, ob, mk}, i, bl, bd, left, False{}}), blc(p, d, Dk, t, n, ch, nice, R1), hb)
                      +e = RNI(U32.is_ge(bl, nice), d, Dk, t, h, hd, hDk, th, hth, tp, htp, ks, ob, mk, i, n, bl, bd, left, ch, nice, h1)
                      Equal.trans(D.Lc, D.lc_loop(p, D.lc_step(lcr(t, Dk, MC{T.MT{th, tp}, S.TS{ks, ob, mk}, i, bl, bd, left, False{}}), n, ch, nice), n, ch, nice), D.lc_loop(p, lcr(t, Dk, R1), n, ch, nice), lcr(t, Dk, mlc(p, d, t, n, ch, nice, R1)),
                        Equal.cong(D.Lc, D.Lc, x => D.lc_loop(p, x, n, ch, nice), D.lc_step(lcr(t, Dk, MC{T.MT{th, tp}, S.TS{ks, ob, mk}, i, bl, bd, left, False{}}), n, ch, nice), lcr(t, Dk, R1), e),
                        RLC(p, d, Dk, t, h, hd, hDk, n, ch, nice, R1, LIP(U32.is_ge(bl, nice), d, t, th, tp, S.TS{ks, ob, mk}, i, n, bl, bd, left, ch, nice, hth, htp), h2))
