# DFP invariants, part 1: the token count after a pass. zinv bounds the
# count (mnt < K) only while the pass has not stopped, so a pass's result
# needs its own bound: every step starts below K and adds at most one token
# past it. Greedy (K = 1 + 16383): one token per step, so kl <= K. Lazy (K =
# 32760): lc_loop's literals are each taken only while nt < 32760 (lbet), then
# one match, so kl <= K + 1. Either way kl(ks) < 2 + to_nat(ku). See
# PROOF-PLAN.md (DFP invariants).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzg.bend as G
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./lzf.bend as F
import ./lzz.bend as Y
import ./lzo.bend as O
import ./tables.bend as Tb
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enstart.bend as Es
import ./enfuel.bend as Fu
import ./enfuel2.bend as F2
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# fewer than M tokens in a store / a chain state / a state
def sub(+M: Nat, s: S.TS) -> Bool:
  match s:
    case S.TS{ks, ob, mk}:
      Nat.is_lt(Fu.kl(ks), M)

def cub(+M: Nat, r: Z.MC) -> Bool:
  match r:
    case Z.MC{tb, s, i, bl, bd, left, fin}:
      sub(M, s)

def zub(+M: Nat, z: Z.MZ) -> Bool:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      sub(M, s)

def SUC(s: S.TS, +M: Nat, +hs: {sub(M, s) == True{} : Bool}) -> {sub(1n+M, s) == True{} : Bool}:
  match s:
    case S.TS{+ks, ob, mk}:
      Nt.lt.succ(Fu.kl(ks), M, hs)

def SL1(s: S.TS, +M: Nat, +b: U32, +hs: {sub(M, s) == True{} : Bool}) -> {sub(1n+M, Z.slit(s, b)) == True{} : Bool}:
  match s:
    case S.TS{+ks, ob, mk}:
      hs

def SM1(s: S.TS, +M: Nat, +l: U32, +dd: U32, +hs: {sub(M, s) == True{} : Bool}) -> {sub(1n+M, Z.smat(s, l, dd)) == True{} : Bool}:
  match s:
    case S.TS{+ks, ob, mk}:
      hs

# lbet's second test
def AND4(a: Bool, b: Bool, +c: Bool, +e: Bool, +h: {(a && b && c && e) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case False{} b2:
      Arr.C1.Bool.clash.ft({b2 == True{} : Bool}, h)

def LBN(+nt: U32, +left: U32, +bl: U32, +bd: U32, +l: U32, +dd: U32, +h: {Z.lbet(nt, left, bl, bd, l, dd) == True{} : Bool}) -> {U32.is_lt(nt, 32760) == True{} : Bool}:
  AND4(U32.is_gt(left, 1), U32.is_lt(nt, 32760), U32.is_ge(l, bl), U32.is_gt((4 * (l - bl) + U32.from_nat(U32.log2(bd)) : U32), (2 + U32.from_nat(U32.log2(dd)) : U32)), h)

# a literal taken while nt < 32760 keeps kl <= to_nat(ku)
def LIT1(s: S.TS, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool}, +b: U32,
    +hs: {sub(1n+U32.to_nat(ku), s) == True{} : Bool}, +hl: {U32.is_lt(Z.snt(s), 32760) == True{} : Bool}) -> {sub(1n+U32.to_nat(ku), Z.slit(s, b)) == True{} : Bool}:
  match s:
    case S.TS{+ks, +ob, +mk}:
      +Kn = U32.to_nat(ku)
      +hk = Nt.le.lt(Fu.kl(ks), Kn, Arr.AR.P2(Ek), hs, hKb)
      +em = Fu.MNTK(ks, Ek, hEk, hk)
      +hu = Equal.trans(Bool, U32.is_lt(S.mnt(ks), ku), U32.is_lt(S.mnt(ks), 32760), True{}, Equal.cong(U32, Bool, x => U32.is_lt(S.mnt(ks), x), ku, 32760, Equal.sym(U32, 32760, ku, heK)), hl)
      +hn = Es.ult.t(S.mnt(ks), ku, hu)
      Equal.trans(Bool, Nat.is_lt(Fu.kl(ks), Kn), Nat.is_lt(U32.to_nat(S.mnt(ks)), Kn), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Kn), Fu.kl(ks), U32.to_nat(S.mnt(ks)), Equal.sym(Nat, U32.to_nat(S.mnt(ks)), Fu.kl(ks), em)), hn)

# The lazy chain (lc_loop): kl <= to_nat(ku) throughout
# ------------------------------------------------------

def BTU(better: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +nl: U32, +nd: U32, +left: U32,
    +hb: {Z.lbet(Z.snt(s), left, bl, bd, nl, nd) == better : Bool}, +hs: {sub(1n+U32.to_nat(ku), s) == True{} : Bool})
    -> {cub(1n+U32.to_nat(ku), Z.lbt(d, t, th, tp, s, i, n, bl, bd, nl, nd, left, better)) == True{} : Bool}:
  match better:
    case True{}:
      LIT1(s, ku, heK, Ek, hEk, hKb, Pk.M.byte(d, t, U32.to_nat((i - 2 : U32))), hs, LBN(Z.snt(s), left, bl, bd, nl, nd, hb))
    case False{}:
      hs

def CMU(r: C.ChR, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +hs: {sub(1n+U32.to_nat(ku), s) == True{} : Bool})
    -> {cub(1n+U32.to_nat(ku), Z.lcm(d, t, th, tp, s, i, n, bl, bd, left, r)) == True{} : Bool}:
  match r:
    case C.ChR{+nl, +nd, tail, cand, more}:
      BTU(Z.lbet(Z.snt(s), left, bl, bd, nl, nd), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, bl, bd, nl, nd, left, {==}, hs)

def NXU(ok: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, +hs: {sub(1n+U32.to_nat(ku), s) == True{} : Bool})
    -> {cub(1n+U32.to_nat(ku), Z.lnx(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, ok)) == True{} : Bool}:
  match ok:
    case True{}:
      CMU(Z.wR(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32)), ku, heK, Ek, hEk, hKb, d, t, T.mth(T.mix(d, t, th, tp, i)), T.mtp(T.mix(d, t, th, tp, i)), s, (i + 1 : U32), n, bl, bd, left, hs)
    case False{}:
      CMU(C.ChR{(bl - 1 : U32), 0, 0, 0, False{}}, ku, heK, Ek, hEk, hKb, d, t, th, tp, s, (i + 1 : U32), n, bl, bd, left, hs)

def NIU(take: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, +hs: {sub(1n+U32.to_nat(ku), s) == True{} : Bool})
    -> {cub(1n+U32.to_nat(ku), Z.lnice(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, take)) == True{} : Bool}:
  match take:
    case True{}:
      hs
    case False{}:
      NXU(U32.is_lt((i + 3 : U32), n), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, bl, bd, left, ch, nice, hs)

def STU(r: Z.MC, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +hr: {cub(1n+U32.to_nat(ku), r) == True{} : Bool})
    -> {cub(1n+U32.to_nat(ku), Z.lstep(d, t, n, ch, nice, r)) == True{} : Bool}:
  match r:
    case Z.MC{tb, +s, +i, +bl, +bd, +left, fin}:
      match tb:
        case T.MT{+th, +tp}:
          NIU(U32.is_ge(bl, nice), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, bl, bd, left, ch, nice, hr)

def MLCU(fuel: Nat, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, r: Z.MC, +hr: {cub(1n+U32.to_nat(ku), r) == True{} : Bool})
    -> {cub(1n+U32.to_nat(ku), Z.mlc(fuel, d, t, n, ch, nice, r)) == True{} : Bool}:
  match fuel:
    case 0n:
      hr
    case 1n+(+p):
      match r:
        case Z.MC{+tb, +s, +i, +bl, +bd, +left, fin}:
          match fin:
            case True{}:
              hr
            case False{}:
              MLCU(p, ku, heK, Ek, hEk, hKb, d, t, n, ch, nice, Z.lstep(d, t, n, ch, nice, Z.MC{tb, s, i, bl, bd, left, False{}}), STU(Z.MC{tb, s, i, bl, bd, left, False{}}, ku, heK, Ek, hEk, hKb, d, t, n, ch, nice, hr))

# the match after the chain: one more token
def EMU(r: Z.MC, +M: Nat, +n: U32, +ml: U32, +rc: U32, +bg: U32, +hr: {cub(M, r) == True{} : Bool})
    -> {zub(1n+M, Z.memit(n, ml, rc, bg, r)) == True{} : Bool}:
  match r:
    case Z.MC{tb, +s, i, +bl, +bd, left, fin}:
      SM1(s, M, bl, bd, hr)

# The lazy step: from kl < to_nat(ku), kl < 2 + to_nat(ku) after it
# -------------------------------------------------------------------

def PKU(lit: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +bl: U32, +bd: U32, +hs: {sub(U32.to_nat(ku), s) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), Z.mpick(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, bl, bd, lit)) == True{} : Bool}:
  match lit:
    case True{}:
      SL1(s, 1n+U32.to_nat(ku), Pk.M.byte(d, t, U32.to_nat(i)), SUC(s, U32.to_nat(ku), hs))
    case False{}:
      EMU(Z.mlc(1025n, d, t, n, ch, nice, Z.MC{T.MT{th, tp}, s, (i + 1 : U32), bl, bd, 1024, False{}}), 1n+U32.to_nat(ku), n, ml, rc, bg,
        MLCU(1025n, ku, heK, Ek, hEk, hKb, d, t, n, ch, nice, Z.MC{T.MT{th, tp}, s, (i + 1 : U32), bl, bd, 1024, False{}}, SUC(s, U32.to_nat(ku), hs)))

def FDU(r: C.ChR, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +hs: {sub(U32.to_nat(ku), s) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), Z.mfound(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, r)) == True{} : Bool}:
  match r:
    case C.ChR{+bl, +bd, tail, cand, more}:
      PKU(U32.is_lt(bl, ml) || (U32.is_eq(bl, 3) && U32.is_gt(bd, 8192)), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, bl, bd, hs)

def SRU(ok: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +hs: {sub(U32.to_nat(ku), s) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), Z.msearch(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, ok)) == True{} : Bool}:
  match ok:
    case True{}:
      FDU(Z.wR(d, t, th, tp, i, n, nice, ch, (ml - 1 : U32)), ku, heK, Ek, hEk, hKb, d, t, T.mth(T.mix(d, t, th, tp, i)), T.mtp(T.mix(d, t, th, tp, i)), s, i, n, ml, rc, bg, ch, nice, hs)
    case False{}:
      FDU(C.ChR{(ml - 1 : U32), 0, 0, 0, False{}}, ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, hs)

def RCU(due: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +hs: {sub(U32.to_nat(ku), s) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), Z.mrc(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, due)) == True{} : Bool}:
  match due:
    case False{}:
      SRU(U32.is_lt((i + 3 : U32), n), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, hs)
    case True{}:
      SRU(U32.is_lt((i + 3 : U32), n), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, Z.sml(s, ch), (rc + D.pick(U32.is_lt((n - rc : U32), (i - bg : U32)), (n - rc : U32), (i - bg : U32)) : U32), bg, ch, nice, hs)

def FRU(fresh: Bool, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +hs: {sub(U32.to_nat(ku), s) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), Z.mfresh(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, fresh)) == True{} : Bool}:
  match fresh:
    case True{}:
      RCU(False{}, ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, S.mscan(d, t, i, n, ch, U32.is_ge((n - i : U32), 512)), (i + D.pick(U32.is_lt((n - i : U32), 10000), (n - i : U32), 10000) : U32), i, ch, nice, hs)
    case False{}:
      RCU(U32.is_ge(i, rc), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, hs)

def LZU(z: Z.MZ, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +hs: {sub(U32.to_nat(ku), Fu.zst(z)) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), Z.lzst(d, t, n, ch, nice, z)) == True{} : Bool}:
  match z:
    case Z.MZ{tb, +s, +i, +ml, +rc, +bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          FRU(U32.is_eq(ml, 0), ku, heK, Ek, hEk, hKb, d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, hs)

# The greedy step: one token
# --------------------------

def GUU(s: S.TS, r: P.FT, +n: U32, +M: Nat, +hs: {sub(M, s) == True{} : Bool}) -> {zub(1n+M, F.gout(n, s, r)) == True{} : Bool}:
  match s:
    case S.TS{+ks, +ob, +mk}:
      match r:
        case P.FT{k, +tb, +j}:
          match k:
            case P.TML{+b}:
              hs
            case P.TMC{+l, +dd}:
              hs

def GSU(z: Z.MZ, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +chn: U32, +M: Nat, +hs: {sub(M, Fu.zst(z)) == True{} : Bool})
    -> {zub(1n+M, F.gst(d, t, n, lazy, nice, chn, z)) == True{} : Bool}:
  match z:
    case Z.MZ{tb, s, +i, ml, rc, bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          GUU(s, P.fstep(d, t, th, tp, i, n, lazy, nice, chn), n, M, hs)

# The passes
# ----------

def AR7(+a1: Bool, +a2: Bool, +a3: Bool, +a4: Bool, +a5: Bool, +a6: Bool, +a7: Bool, +x: Bool, +h: {Bool.and(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.and(a7, x))))))) == True{} : Bool}) -> {x == True{} : Bool}:
  +r1 = Arr.BP.and.r(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.and(a7, x)))))), h)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.and(a7, x))))), r1)
  +r3 = Arr.BP.and.r(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, Bool.and(a7, x)))), r2)
  +r4 = Arr.BP.and.r(a4, Bool.and(a5, Bool.and(a6, Bool.and(a7, x))), r3)
  +r5 = Arr.BP.and.r(a5, Bool.and(a6, Bool.and(a7, x)), r4)
  +r6 = Arr.BP.and.r(a6, Bool.and(a7, x), r5)
  Arr.BP.and.r(a7, x, r6)

# zinv of a state that has not stopped: mnt < K
def ZMN(+d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +Kz: Nat, +tb: T.MT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +ml: U32, +rc: U32, +bg: U32, +done: Bool,
    +hz: {Y.zinv(d, t, B, N, Kz, Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(S.mnt(ks)), Kz) == True{} : Bool}:
  +x = AR7(Nat.is_eq(U32.to_nat(i), S.kend(B, ks)), S.kv(d, t, B, ks), T.tle2(U32.to_nat(i), tb), P.mperf(tb), Arr.AR.perf(4n, ob), Nat.is_lt(U32.to_nat(i), 1n+N), Y.mlok(ml), Bool.and(Nat.is_lt(U32.to_nat(i), N), Nat.is_lt(U32.to_nat(S.mnt(ks)), Kz)), hz)
  Arr.BP.and.r(Nat.is_lt(U32.to_nat(i), N), Nat.is_lt(U32.to_nat(S.mnt(ks)), Kz), x)

# ... hence kl < K (the count fits in 2^Db)
def ZKU(+d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +Kz: Nat, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +tb: T.MT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +ml: U32, +rc: U32, +bg: U32, +done: Bool,
    +hz: {Y.zinv(d, t, B, N, Kz, Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}) == True{} : Bool}) -> {Nat.is_lt(Fu.kl(ks), Kz) == True{} : Bool}:
  +em = Fu.MNTK(ks, Db, hDb, F2.ZKP(Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}, d, t, B, N, Kz, Db, hz, hNb))
  Equal.trans(Bool, Nat.is_lt(Fu.kl(ks), Kz), Nat.is_lt(U32.to_nat(S.mnt(ks)), Kz), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Kz), Fu.kl(ks), U32.to_nat(S.mnt(ks)), Equal.sym(Nat, U32.to_nat(S.mnt(ks)), Fu.kl(ks), em)), ZMN(d, t, B, N, Kz, tb, ks, ob, mk, i, ml, rc, bg, done, hz))

# the lazy pass: kl < 2 + to_nat(ku) survives (zinv carried by ZST)
def ZLU(fuel: Nat, +ku: U32, +heK: {32760 == ku : U32}, +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +B: Nat, +N: Nat, +Db: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hE: {Nat.is_lt(E, 31n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool}, +hKD: {Nat.is_lt(1n+Nat.double(U32.to_nat(ku)), Arr.AR.P2(1n+E)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    z: Z.MZ, +hz: {Y.zinv(d, t, B, N, U32.to_nat(ku), z) == True{} : Bool}, +hu: {zub(2n+U32.to_nat(ku), z) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), O.zloop(fuel, d, t, n, ch, nice, z)) == True{} : Bool}:
  match fuel:
    case 0n:
      hu
    case 1n+(+p):
      match z:
        case Z.MZ{tb, s, +i, +ml, +rc, +bg, +done, stop}:
          match tb:
            case T.MT{+th, +tp}:
              match s:
                case S.TS{+ks, +ob, +mk}:
                  match stop:
                    case True{}:
                      hu
                    case False{}:
                      +Kn = U32.to_nat(ku)
                      +st = Y.ZST(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}, d, E, t, n, ch, nice, B, N, Kn, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, Equal.cong(U32, Nat, x => U32.to_nat(x), 32760, ku, heK), hKD, hD, hz, {==})
                      +BL = Z.bld(d, 1n+E, t, n, ch, nice, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})
                      +ZP = Y.zpost(d, t, B, N, Kn, U32.to_nat(i), Z.lzst(d, t, n, ch, nice, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}))
                      +zi = Arr.BP.and.l(Y.zinv(d, t, B, N, Kn, Z.lzst(d, t, n, ch, nice, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})), Nat.is_lt(U32.to_nat(i), U32.to_nat(Y.zi(Z.lzst(d, t, n, ch, nice, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})))), Arr.BP.and.r(BL, ZP, st))
                      +hs0 = ZKU(d, t, B, N, Kn, Db, hDb, hNb, T.MT{th, tp}, ks, ob, mk, i, ml, rc, bg, done, hz)
                      ZLU(p, ku, heK, Ek, hEk, hKb, d, E, t, n, ch, nice, B, N, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, hKD, hD, Z.lzst(d, t, n, ch, nice, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}), zi,
                        LZU(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}, ku, heK, Ek, hEk, hKb, d, t, n, ch, nice, hs0))

# the greedy pass (K = 1 + to_nat(ku))
def GLU(fuel: Nat, +ku: U32, +heK: {16383 == ku : U32},
    +d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +chn: U32, +B: Nat, +N: Nat, +Db: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hE: {Nat.is_lt(E, 31n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool}, +hKD: {Nat.is_lt(1n+Nat.double(U32.to_nat(ku)), Arr.AR.P2(1n+E)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    z: Z.MZ, +hz: {Y.zinv(d, t, B, N, 1n+U32.to_nat(ku), z) == True{} : Bool}, +hmk: {F.zmk(z) == 16383 : U32}, +hu: {zub(2n+U32.to_nat(ku), z) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), O.gloop(fuel, d, t, n, lazy, nice, chn, z)) == True{} : Bool}:
  match fuel:
    case 0n:
      hu
    case 1n+(+p):
      match z:
        case Z.MZ{tb, s, +i, +ml, +rc, +bg, +done, stop}:
          match tb:
            case T.MT{+th, +tp}:
              match s:
                case S.TS{+ks, +ob, +mk}:
                  match stop:
                    case True{}:
                      hu
                    case False{}:
                      +Kg = U32.to_nat(ku)
                      +gv = F.GV(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}, d, E, t, n, lazy, nice, chn, B, N, Kg, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, Equal.cong(U32, Nat, x => U32.to_nat(x), 16383, ku, heK), hKD, hD, hz, {==}, hmk)
                      +GB = F.gbo(d, 1n+E, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})
                      +ZP = Y.zpost(d, t, B, N, 1n+Kg, U32.to_nat(i), F.gst(d, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}))
                      +zi = Arr.BP.and.l(Y.zinv(d, t, B, N, 1n+Kg, F.gst(d, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})), Nat.is_lt(U32.to_nat(i), U32.to_nat(Y.zi(F.gst(d, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})))), Arr.BP.and.r(GB, ZP, gv))
                      +hm = Equal.trans(U32, F.zmk(F.gst(d, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}})), mk, 16383, O.GMK(P.fstep(d, t, th, tp, i, n, lazy, nice, chn), n, ks, ob, mk), hmk)
                      +hs0 = ZKU(d, t, B, N, 1n+Kg, Db, hDb, hNb, T.MT{th, tp}, ks, ob, mk, i, ml, rc, bg, done, hz)
                      GLU(p, ku, heK, d, E, t, n, lazy, nice, chn, B, N, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, hKD, hD, F.gst(d, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}), zi, hm,
                        GSU(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk}, i, ml, rc, bg, done, False{}}, d, t, n, lazy, nice, chn, 1n+Kg, hs0))

# Exported: either speed's pass keeps kl < 2 + to_nat(ku)
def PU(slow: Bool, +ku: U32, +heK: El.KE(slow, ku), +Ek: Nat, +hEk: {Nat.is_lt(Ek, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ek)) == True{} : Bool},
    +L: Nat, +d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +B: Nat, +N: Nat, +Db: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hE: {Nat.is_lt(E, 31n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool}, +hKD: {Nat.is_lt(1n+Nat.double(U32.to_nat(ku)), Arr.AR.P2(1n+E)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +z: Z.MZ, +hz: {Y.zinv(d, t, B, N, El.kK(slow, U32.to_nat(ku)), z) == True{} : Bool}, +hm: {El.mkv(slow, z) == El.mkx(slow) : U32}, +hu: {zub(2n+U32.to_nat(ku), z) == True{} : Bool})
    -> {zub(2n+U32.to_nat(ku), El.mpass(slow, L, d, t, n, lazy, nice, ch, z)) == True{} : Bool}:
  match slow:
    case True{}:
      ZLU(L, ku, heK, Ek, hEk, hKb, d, E, t, n, ch, nice, B, N, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, hKD, hD, z, hz, hu)
    case False{}:
      GLU(L, ku, heK, d, E, t, n, lazy, nice, ch, B, N, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, hKD, hD, z, hz, hm, hu)
