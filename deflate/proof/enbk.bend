# L7, encoder chunks, part 2: a round of bk_loop on the model. The pass
# keeps done == (i >= n); after the pass, bk_seg either continues the
# block (the split check says no: the store keeps its tokens, ob' from
# K.msplit, stop cleared) or emits it through df_1 (a hypothesis here:
# df_1 hands back the input array) and starts a fresh store at i. See
# PROOF-PLAN.md (Encoder chunks).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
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
                  L.clash.ft({D.bk_seg(Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, True{}, stop}), bw, last, mk) == D.Bk{Z.lzr(t, Dk, n, zcont(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, True{}, stop}, n)), bw, False{}} : D.Bk}, Equal.sym(Bool, True{}, False{}, hc))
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
