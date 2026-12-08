# L7, encoder chunks, part 2: a round of bk_loop on the model. The pass
# keeps done == (i >= n); after the pass, bk_seg either continues the
# block (the split check says no: the store keeps its tokens, ob' from
# K.msplit, stop cleared) or emits it through df_1 (a hypothesis here:
# df_1 hands back the input array) and starts a fresh store at i. See
# PROOF-PLAN.md (Encoder chunks).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./lzf.bend as F
import ./lzz.bend as Y
import ./lzo.bend as O
import ./enck.bend as K
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# done tracks the end
# -------------------

def dok(c: Bool, +x: Bool) -> Bool:
  match c:
    case True{}:
      x
    case False{}:
      Bool.not(x)

def dok.r(c: Bool) -> {dok(c, c) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the done flag is i >= n
def zdn(z: Z.MZ, +n: U32) -> Bool:
  match z:
    case Z.MZ{tb, s, +i, ml, rc, bg, done, stop}:
      dok(done, U32.is_ge(i, n))

def DNE(+n: U32, +ml: U32, +rc: U32, +bg: U32, r: Z.MC) -> {zdn(Z.memit(n, ml, rc, bg, r), n) == True{} : Bool}:
  match r:
    case Z.MC{tb, s, +i, bl, bd, left, fin}:
      dok.r(U32.is_ge(i, n))

def DNP(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +bl: U32, +bd: U32, lit: Bool)
    -> {zdn(Z.mpick(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, bl, bd, lit), n) == True{} : Bool}:
  match lit:
    case True{}:
      dok.r(U32.is_ge((i + 1 : U32), n))
    case False{}:
      DNE(n, ml, rc, bg, Z.mlc(1025n, d, t, n, ch, nice, Z.MC{T.MT{th, tp}, s, (i + 1 : U32), bl, bd, 1024, False{}}))

def DNF(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, r: C.ChR)
    -> {zdn(Z.mfound(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, r), n) == True{} : Bool}:
  match r:
    case C.ChR{+bl, +bd, tail, cand, more}:
      DNP(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, bl, bd, U32.is_lt(bl, ml) || (U32.is_eq(bl, 3) && U32.is_gt(bd, 8192)))

def DNS(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, ok: Bool)
    -> {zdn(Z.msearch(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, ok), n) == True{} : Bool}:
  match ok:
    case True{}:
      +M = T.mix(d, t, th, tp, i)
      DNF(d, t, T.mth(M), T.mtp(M), s, i, n, ml, rc, bg, ch, nice, Z.wR(d, t, th, tp, i, n, nice, ch, (ml - 1 : U32)))
    case False{}:
      DNF(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, C.ChR{(ml - 1 : U32), 0, 0, 0, False{}})

def DNR(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, due: Bool)
    -> {zdn(Z.mrc(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, due), n) == True{} : Bool}:
  match due:
    case False{}:
      DNS(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, U32.is_lt((i + 3 : U32), n))
    case True{}:
      DNS(d, t, th, tp, s, i, n, Z.sml(s, ch), (rc + D.pick(U32.is_lt((n - rc : U32), (i - bg : U32)), (n - rc : U32), (i - bg : U32)) : U32), bg, ch, nice, U32.is_lt((i + 3 : U32), n))

def DNFr(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, fresh: Bool)
    -> {zdn(Z.mfresh(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, fresh), n) == True{} : Bool}:
  match fresh:
    case True{}:
      DNR(d, t, th, tp, s, i, n, S.mscan(d, t, i, n, ch, U32.is_ge((n - i : U32), 512)), (i + D.pick(U32.is_lt((n - i : U32), 10000), (n - i : U32), 10000) : U32), i, ch, nice, False{})
    case False{}:
      DNR(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, U32.is_ge(i, rc))

# a lazy step ends with done == (i >= n)
def DNL(+d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, z: Z.MZ) -> {zdn(Z.lzst(d, t, n, ch, nice, z), n) == True{} : Bool}:
  match z:
    case Z.MZ{tb, +s, +i, +ml, +rc, +bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          DNFr(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, U32.is_eq(ml, 0))

def DNO(+n: U32, s: S.TS, r: P.FT) -> {zdn(F.gout(n, s, r), n) == True{} : Bool}:
  match s:
    case S.TS{ks, ob, mk}:
      match r:
        case P.FT{k, tb, +j}:
          match k:
            case P.TML{b}:
              dok.r(U32.is_ge(j, n))
            case P.TMC{l, dd}:
              dok.r(U32.is_ge(j, n))

# a greedy step likewise
def DNG(+d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +chn: U32, z: Z.MZ) -> {zdn(F.gst(d, t, n, lazy, nice, chn, z), n) == True{} : Bool}:
  match z:
    case Z.MZ{tb, s, +i, ml, rc, bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          DNO(n, s, P.fstep(d, t, th, tp, i, n, lazy, nice, chn))

# and the passes keep it
def DNZ(fuel: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, z: Z.MZ, +h: {zdn(z, n) == True{} : Bool}) -> {zdn(O.zloop(fuel, d, t, n, ch, nice, z), n) == True{} : Bool}:
  match fuel:
    case 0n:
      h
    case 1n+(+p):
      match z:
        case Z.MZ{+tb, +s, +i, +ml, +rc, +bg, +done, stop}:
          match stop:
            case True{}:
              h
            case False{}:
              +z2 = Z.lzst(d, t, n, ch, nice, Z.MZ{tb, s, i, ml, rc, bg, done, False{}})
              DNZ(p, d, t, n, ch, nice, z2, DNL(d, t, n, ch, nice, Z.MZ{tb, s, i, ml, rc, bg, done, False{}}))

def DNGL(fuel: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +chn: U32, z: Z.MZ, +h: {zdn(z, n) == True{} : Bool}) -> {zdn(O.gloop(fuel, d, t, n, lazy, nice, chn, z), n) == True{} : Bool}:
  match fuel:
    case 0n:
      h
    case 1n+(+p):
      match z:
        case Z.MZ{+tb, +s, +i, +ml, +rc, +bg, +done, stop}:
          match stop:
            case True{}:
              h
            case False{}:
              +z2 = F.gst(d, t, n, lazy, nice, chn, Z.MZ{tb, s, i, ml, rc, bg, done, False{}})
              DNGL(p, d, t, n, lazy, nice, chn, z2, DNG(d, t, n, lazy, nice, chn, Z.MZ{tb, s, i, ml, rc, bg, done, False{}}))

# The round after the pass (bk_seg)
# ---------------------------------

# the store after the check (unchanged at the input's end)
def zs(z: Z.MZ, +n: U32) -> S.TS:
  match z:
    case Z.MZ{tb, s, +i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{+ks, +ob, +mk}:
          match done:
            case True{}:
              S.TS{ks, ob, mk}
            case False{}:
              S.TS{ks, K.spob(K.msplit(ks, ob, mk, (n - i : U32))), mk}

# whether the block goes out
def semit(z: Z.MZ, +n: U32) -> Bool:
  match z:
    case Z.MZ{tb, s, +i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{+ks, +ob, +mk}:
          match done:
            case True{}:
              True{}
            case False{}:
              K.spst(K.msplit(ks, ob, mk, (n - i : U32)))

# the block goes on: the checked store, stop cleared
def zcont(z: Z.MZ, +n: U32) -> Z.MZ:
  match z:
    case Z.MZ{+tb, +s, +i, +ml, +rc, +bg, +done, stop}:
      Z.MZ{tb, zs(Z.MZ{tb, s, i, ml, rc, bg, done, stop}, n), i, ml, rc, bg, done, False{}}

# a new block at i
def znew(z: Z.MZ, +mk: U32) -> Z.MZ:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, +done, stop}:
      Z.MZ{tb, S.TS{[], Pk.Zt(4n), mk}, i, 0, 0, 0, done, done}

def zdone(z: Z.MZ) -> Bool:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      done

def zks(z: Z.MZ) -> List<&2, P.TkM>:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{ks, ob, mk}:
          ks

# the store's totals are perfect
def zobp(z: Z.MZ) -> Bool:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{ks, ob, mk}:
          Arr.AR.perf(4n, ob)

def BC(r: K.SP, +Dk: Nat, +ks: List<&2, P.TkM>, +mk2: U32, -w: Array<U32>, -hd: Array<U32>, -prev: Array<U32>, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +done: Bool, -bw: D.Bw, +last: Bool, +mk: U32)
    -> {D.bk_cont(K.spr(Dk, ks, mk2, r), w, hd, prev, i, n, ml, rc, bg, done, bw, last, mk) == D.bk_pick(D.Lz{w, hd, prev, S.tsr(Dk, S.TS{ks, K.spob(r), mk2}), i, n, ml, rc, bg, done, False{}}, bw, last, mk, K.spst(r)) : D.Bk}:
  match r:
    case K.SP{ob, stop}:
      {==}

# the block goes on
def SEGC(z: Z.MZ, +t: Arr.D.BT, +Dk: Nat, +n: U32, +last: Bool, +mk: U32, -bw: D.Bw, +hob: {zobp(z) == True{} : Bool}, +hc: {semit(z, n) == False{} : Bool})
    -> {D.bk_seg(Z.lzr(t, Dk, n, z), bw, last, mk) == D.Bk{Z.lzr(t, Dk, n, zcont(z, n)), bw, False{}} : D.Bk}:
  match z:
    case Z.MZ{tb, s, +i, +ml, +rc, +bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          match s:
            case S.TS{+ks, +ob, +mk2}:
              match done:
                case True{}:
                  Nt.clash.ft({D.bk_seg(Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, True{}, stop}), bw, last, mk) == D.Bk{Z.lzr(t, Dk, n, zcont(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, True{}, stop}, n)), bw, False{}} : D.Bk}, Equal.sym(Bool, True{}, False{}, hc))
                case False{}:
                  +R = K.msplit(ks, ob, mk2, (n - i : U32))
                  Equal.trans(D.Bk, D.bk_cont(D.ts_split(S.tsr(Dk, S.TS{ks, ob, mk2}), (n - i : U32)), Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.bk_cont(K.spr(Dk, ks, mk2, R), Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.Bk{Z.lzr(t, Dk, n, zcont(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, False{}, stop}, n)), bw, False{}},
                    Equal.cong(D.Ts & Bool, D.Bk, x => D.bk_cont(x, Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.ts_split(S.tsr(Dk, S.TS{ks, ob, mk2}), (n - i : U32)), K.spr(Dk, ks, mk2, R), K.SPL(Dk, ks, ob, hob, mk2, (n - i : U32))),
                    Equal.trans(D.Bk, D.bk_cont(K.spr(Dk, ks, mk2, R), Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.bk_pick(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), i, n, ml, rc, bg, False{}, False{}}, bw, last, mk, K.spst(R)), D.Bk{Z.lzr(t, Dk, n, zcont(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, False{}, stop}, n)), bw, False{}},
                      BC(R, Dk, ks, mk2, Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk),
                      Equal.cong(Bool, D.Bk, e => D.bk_pick(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), i, n, ml, rc, bg, False{}, False{}}, bw, last, mk, e), K.spst(R), False{}, hc)))

# the block goes out: df_1 (hdf) gives back the input and a writer bw2
def SEGE(z: Z.MZ, +t: Arr.D.BT, +Dk: Nat, +n: U32, +last: Bool, +mk: U32, +eDk: {U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)) == Dk : Nat}, -bw: D.Bw, -bw2: D.Bw, +hob: {zobp(z) == True{} : Bool}, +he: {semit(z, n) == True{} : Bool},
    +hdf: {D.df_1(S.tsr(Dk, zs(z, n)), bw, Arr.AR.toArr(t), Y.zi(z), Bool.and(zdone(z), last)) == (Arr.AR.toArr(t), bw2) : Array<U32> & D.Bw})
    -> {D.bk_seg(Z.lzr(t, Dk, n, z), bw, last, mk) == D.Bk{Z.lzr(t, Dk, n, znew(z, mk)), bw2, zdone(z)} : D.Bk}:
  match z:
    case Z.MZ{tb, s, +i, +ml, +rc, +bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          match s:
            case S.TS{+ks, +ob, +mk2}:
              match done:
                case True{}:
                  Equal.trans(D.Bk, D.bk_next(D.df_1(S.tsr(Dk, S.TS{ks, ob, mk2}), bw, Arr.AR.toArr(t), i, Bool.and(True{}, last)), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, True{}, mk), D.bk_next((Arr.AR.toArr(t), bw2), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, True{}, mk), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), mk}, i, 0, 0, 0, True{}, True{}}), bw2, True{}},
                    Equal.cong(Array<U32> & D.Bw, D.Bk, x => D.bk_next(x, Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, True{}, mk), D.df_1(S.tsr(Dk, S.TS{ks, ob, mk2}), bw, Arr.AR.toArr(t), i, Bool.and(True{}, last)), (Arr.AR.toArr(t), bw2), hdf),
                    Equal.cong(D.Ts, D.Bk, x => D.Bk{D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), x, i, n, 0, 0, 0, True{}, True{}}, bw2, True{}}, D.ts_new(mk), S.tsr(Dk, S.TS{[], Pk.Zt(4n), mk}), S.NEW(Dk, mk, eDk)))
                case False{}:
                  +R = K.msplit(ks, ob, mk2, (n - i : U32))
                  Equal.trans(D.Bk, D.bk_cont(D.ts_split(S.tsr(Dk, S.TS{ks, ob, mk2}), (n - i : U32)), Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.bk_cont(K.spr(Dk, ks, mk2, R), Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), mk}, i, 0, 0, 0, False{}, False{}}), bw2, False{}},
                    Equal.cong(D.Ts & Bool, D.Bk, x => D.bk_cont(x, Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.ts_split(S.tsr(Dk, S.TS{ks, ob, mk2}), (n - i : U32)), K.spr(Dk, ks, mk2, R), K.SPL(Dk, ks, ob, hob, mk2, (n - i : U32))),
                    Equal.trans(D.Bk, D.bk_cont(K.spr(Dk, ks, mk2, R), Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk), D.bk_pick(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), i, n, ml, rc, bg, False{}, False{}}, bw, last, mk, K.spst(R)), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), mk}, i, 0, 0, 0, False{}, False{}}), bw2, False{}},
                      BC(R, Dk, ks, mk2, Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, ml, rc, bg, False{}, bw, last, mk),
                      Equal.trans(D.Bk, D.bk_pick(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), i, n, ml, rc, bg, False{}, False{}}, bw, last, mk, K.spst(R)), D.bk_pick(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), i, n, ml, rc, bg, False{}, False{}}, bw, last, mk, True{}), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), mk}, i, 0, 0, 0, False{}, False{}}), bw2, False{}},
                        Equal.cong(Bool, D.Bk, e => D.bk_pick(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), i, n, ml, rc, bg, False{}, False{}}, bw, last, mk, e), K.spst(R), True{}, he),
                        Equal.trans(D.Bk, D.bk_next(D.df_1(S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), bw, Arr.AR.toArr(t), i, Bool.and(False{}, last)), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, False{}, mk), D.bk_next((Arr.AR.toArr(t), bw2), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, False{}, mk), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), mk}, i, 0, 0, 0, False{}, False{}}), bw2, False{}},
                          Equal.cong(Array<U32> & D.Bw, D.Bk, x => D.bk_next(x, Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n, False{}, mk), D.df_1(S.tsr(Dk, S.TS{ks, K.spob(R), mk2}), bw, Arr.AR.toArr(t), i, Bool.and(False{}, last)), (Arr.AR.toArr(t), bw2), hdf),
                          Equal.cong(D.Ts, D.Bk, x => D.Bk{D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), x, i, n, 0, 0, 0, False{}, False{}}, bw2, False{}}, D.ts_new(mk), S.tsr(Dk, S.TS{[], Pk.Zt(4n), mk}), S.NEW(Dk, mk, eDk))))))

# The invariant across a round
# ----------------------------

def notT(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ltN(+a: U32, +b: U32, +N: Nat, +hN: {U32.to_nat(b) == N : Nat}, +h: {U32.is_ge(a, b) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), N) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), N), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(a), x), N, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), N, hN)),
    Y.uge.f(a, b, h))

# a check that lets the block go on saw fewer than 32760 tokens
def SPC(cap: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +left: U32, +h: {K.spst(K.mcap(cap, ks, ob, left)) == False{} : Bool}) -> {cap == False{} : Bool}:
  match cap:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      {==}

def SPG(split: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +left: U32, +h: {K.spst(K.mgo(split, ks, ob, left)) == False{} : Bool}) -> {U32.is_ge(S.mnt(ks), 32760) == False{} : Bool}:
  match split:
    case True{}:
      SPC(U32.is_ge(S.mnt(ks), 32760), ks, ob, left, h)
    case False{}:
      Nt.clash.ft({U32.is_ge(S.mnt(ks), 32760) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def SPS(+ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +left: U32, +h: {K.spst(K.msplit(ks, ob, mk, left)) == False{} : Bool}) -> {U32.is_ge(S.mnt(ks), 32760) == False{} : Bool}:
  SPG(U32.is_eq(mk, 4294967295), ks, ob, left, h)

# swap the fifth and eighth conjuncts of zinv's shape
def J58(+a: Bool, +b: Bool, +c: Bool, +d2: Bool, +e: Bool, +f: Bool, +g: Bool, +h: Bool, +e2: Bool, +h2: Bool,
    +H: {Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))))))) == True{} : Bool},
    +he2: {e2 == True{} : Bool}, +hh2: {h2 == True{} : Bool})
    -> {Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e2, Bool.and(f, Bool.and(g, h2))))))) == True{} : Bool}:
  +H1 = Arr.BP.and.r(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))))), H)
  +H2 = Arr.BP.and.r(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))))), H1)
  +H3 = Arr.BP.and.r(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))), H2)
  +H4 = Arr.BP.and.r(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))), H3)
  +H5 = Arr.BP.and.r(e, Bool.and(f, Bool.and(g, h)), H4)
  +H6 = Arr.BP.and.r(f, Bool.and(g, h), H5)
  Arr.BP.and.mk(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e2, Bool.and(f, Bool.and(g, h2)))))), Arr.BP.and.l(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))))), H),
    Arr.BP.and.mk(b, Bool.and(c, Bool.and(d2, Bool.and(e2, Bool.and(f, Bool.and(g, h2))))), Arr.BP.and.l(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))))), H1),
      Arr.BP.and.mk(c, Bool.and(d2, Bool.and(e2, Bool.and(f, Bool.and(g, h2)))), Arr.BP.and.l(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))), H2),
        Arr.BP.and.mk(d2, Bool.and(e2, Bool.and(f, Bool.and(g, h2))), Arr.BP.and.l(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))), H3),
          Arr.BP.and.mk(e2, Bool.and(f, Bool.and(g, h2)), he2,
            Arr.BP.and.mk(f, Bool.and(g, h2), Arr.BP.and.l(f, Bool.and(g, h), H5),
              Arr.BP.and.mk(g, h2, Arr.BP.and.l(g, h, H6), hh2)))))))

# Exported: a block that goes on keeps zinv (lazy: K = 32760)
def CINV(z: Z.MZ, +d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +K: Nat, +n: U32, +hN: {U32.to_nat(n) == N : Nat}, +heK: {U32.to_nat(32760) == K : Nat},
    +hz: {Y.zinv(d, t, B, N, K, z) == True{} : Bool}, +hdn: {zdn(z, n) == True{} : Bool}, +hc: {semit(z, n) == False{} : Bool})
    -> {Y.zinv(d, t, B, N, K, zcont(z, n)) == True{} : Bool}:
  match z:
    case Z.MZ{+tb, s, +i, +ml, +rc, +bg, done, +stop}:
      match s:
        case S.TS{+ks, +ob, +mk}:
          match done:
            case True{}:
              Nt.clash.ft({Y.zinv(d, t, B, N, K, zcont(Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, True{}, stop}, n)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hc))
            case False{}:
              +I = U32.to_nat(i)
              +a = Nat.is_eq(I, S.kend(B, ks))
              +b = S.kv(d, t, B, ks)
              +c = T.tle2(I, tb)
              +d2 = P.mperf(tb)
              +e = Arr.AR.perf(4n, ob)
              +f = Nat.is_lt(I, 1n+N)
              +g = Y.mlok(ml)
              +h = Bool.or(stop, Bool.and(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(S.mnt(ks)), K)))
              +H4 = Arr.BP.and.r(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))), Arr.BP.and.r(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))), Arr.BP.and.r(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))))), Arr.BP.and.r(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))))), hz))))
              +hob = Arr.BP.and.l(e, Bool.and(f, Bool.and(g, h)), H4)
              +hIN = ltN(i, n, N, hN, notT(U32.is_ge(i, n), hdn))
              +hMK = ltN(S.mnt(ks), 32760, K, heK, SPS(ks, ob, mk, (n - i : U32), hc))
              J58(a, b, c, d2, e, f, g, h, Arr.AR.perf(4n, K.spob(K.msplit(ks, ob, mk, (n - i : U32)))), Bool.and(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(S.mnt(ks)), K)), hz,
                K.SPP(ks, ob, hob, mk, (n - i : U32)),
                Arr.BP.and.mk(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(S.mnt(ks)), K), hIN, hMK))

def NH8(done: Bool, +i: U32, +n: U32, +N: Nat, +K: Nat, +hN: {U32.to_nat(n) == N : Nat}, +hK0: {Nat.is_lt(U32.to_nat(0), K) == True{} : Bool}, +hdn: {dok(done, U32.is_ge(i, n)) == True{} : Bool})
    -> {Bool.or(done, Bool.and(Nat.is_lt(U32.to_nat(i), N), Nat.is_lt(U32.to_nat(0), K))) == True{} : Bool}:
  match done:
    case True{}:
      {==}
    case False{}:
      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(i), N), Nat.is_lt(U32.to_nat(0), K), ltN(i, n, N, hN, notT(U32.is_ge(i, n), hdn)), hK0)

# Exported: a new block at i starts with zinv from B := i
def NINV(z: Z.MZ, +d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +K: Nat, +n: U32, +mk: U32, +hN: {U32.to_nat(n) == N : Nat}, +hK0: {Nat.is_lt(U32.to_nat(0), K) == True{} : Bool},
    +hz: {Y.zinv(d, t, B, N, K, z) == True{} : Bool}, +hdn: {zdn(z, n) == True{} : Bool})
    -> {Y.zinv(d, t, U32.to_nat(Y.zi(z)), N, K, znew(z, mk)) == True{} : Bool}:
  match z:
    case Z.MZ{+tb, s, +i, +ml, +rc, +bg, +done, +stop}:
      match s:
        case S.TS{+ks, +ob, +mk2}:
          +I = U32.to_nat(i)
          +a = Nat.is_eq(I, S.kend(B, ks))
          +b = S.kv(d, t, B, ks)
          +c = T.tle2(I, tb)
          +d2 = P.mperf(tb)
          +e = Arr.AR.perf(4n, ob)
          +f = Nat.is_lt(I, 1n+N)
          +g = Y.mlok(ml)
          +h = Bool.or(stop, Bool.and(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(S.mnt(ks)), K)))
          +H2 = Arr.BP.and.r(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))))), Arr.BP.and.r(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))))), hz))
          +hc = Arr.BP.and.l(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))), H2)
          +H3 = Arr.BP.and.r(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))), H2)
          +hd = Arr.BP.and.l(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))), H3)
          +H5 = Arr.BP.and.r(e, Bool.and(f, Bool.and(g, h)), Arr.BP.and.r(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))), H3))
          +hf = Arr.BP.and.l(f, Bool.and(g, h), H5)
          +h8 = Bool.or(done, Bool.and(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(0), K)))
          Arr.BP.and.mk(Nat.is_eq(I, I), Bool.and(True{}, Bool.and(c, Bool.and(d2, Bool.and(Arr.AR.perf(4n, Pk.Zt(4n)), Bool.and(f, Bool.and(Y.mlok(0), h8)))))), P.eqn.refl(I),
            Arr.BP.and.mk(True{}, Bool.and(c, Bool.and(d2, Bool.and(Arr.AR.perf(4n, Pk.Zt(4n)), Bool.and(f, Bool.and(Y.mlok(0), h8))))), {==},
              Arr.BP.and.mk(c, Bool.and(d2, Bool.and(Arr.AR.perf(4n, Pk.Zt(4n)), Bool.and(f, Bool.and(Y.mlok(0), h8)))), hc,
                Arr.BP.and.mk(d2, Bool.and(Arr.AR.perf(4n, Pk.Zt(4n)), Bool.and(f, Bool.and(Y.mlok(0), h8))), hd,
                  Arr.BP.and.mk(Arr.AR.perf(4n, Pk.Zt(4n)), Bool.and(f, Bool.and(Y.mlok(0), h8)), Pk.Zt.perf(4n),
                    Arr.BP.and.mk(f, Bool.and(Y.mlok(0), h8), hf,
                      Arr.BP.and.mk(Y.mlok(0), h8, {==}, NH8(done, i, n, N, K, hN, hK0, hdn))))))))

