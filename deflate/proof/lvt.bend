# Liveness (S6, source_ends; xgs 20): a block table's fast entries take
# bits. Every entry of rich_build's fast table (hft's FTt: KL, KF or KD,
# any mirrored lengths) is the miss 2^31 or has a code length, its low 4
# bits, of at least 1: hf_at fills only lengths 1 .. root (lv9), each
# entry tk_ent(kd, l, i) = rich << 4 | l (hrich's ent.len). So no fast
# loop step decodes a literal, a length, the end of block or a distance
# from no bits (TGO, ffz's TG with the entry's ok).
import Base
import ./spec.bend as S
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./hft.bend as Ft
import ./hrich.bend as Hr
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../deflate.bend as D

# an entry that is the miss, or takes some bits
def ok(+e: U32) -> Bool:
  Bool.or(U32.is_eq(e, 2147483648), U32.is_ne(U32.and(e, 15), 0))

# a block table's kind (not the code-length code's)
def blk(+kd: D.Tk) -> Bool:
  match kd:
    case D.KP{}:
      False{}
    case D.KL{}:
      True{}
    case D.KF{}:
      True{}
    case D.KD{}:
      True{}

def blk.lit(b: Bool) -> {blk(D.tk_lit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# rich_build's kinds are block kinds
def blk.of(dist: Bool, +nU: U32) -> {blk(D.tk_of(dist, nU)) == True{} : Bool}:
  match dist:
    case True{}:
      {==}
    case False{}:
      blk.lit(U32.is_eq(nU, 288))

# the miss is ok
def OKM(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}) -> {ok(D.tk_miss(kd)) == True{} : Bool}:
  match kd:
    case D.KP{}:
      Arr.C1.Bool.clash.ft({ok(D.tk_miss(D.KP{})) == True{} : Bool}, hb)
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

# a block entry's low 4 bits are its length
def ENL(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, +lU: U32, +iU: U32, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.and(D.tk_ent(kd, lU, iU), 15) == lU : U32}:
  match kd:
    case D.KP{}:
      Arr.C1.Bool.clash.ft({U32.and(D.tk_ent(D.KP{}, lU, iU), 15) == lU : U32}, hb)
    case D.KL{}:
      Hr.ent.len(D.rich(False{}, iU), lU, hl)
    case D.KF{}:
      Hr.ent.len(D.rich(False{}, iU), lU, hl)
    case D.KD{}:
      Hr.ent.len(D.rich(True{}, iU), lU, hl)

# the entry of a length the table takes is ok
def OKV(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, +h: Nat, +lU: U32, +iU: U32, +ev: {U32.to_nat(lU) == h : Nat}, +hv: {Ft.lv9(kd, h) == True{} : Bool}) -> {ok(Ft.fv(kd, lU, iU)) == True{} : Bool}:
  +hand = Equal.trans(Bool, Bool.and(U32.is_ne(lU, 0), U32.is_le(lU, D.tk_root(kd))), Ft.lv9(kd, h), True{}, Ft.LV(kd, lU, h, ev), hv)
  +hne = Arr.BP.and.l(U32.is_ne(lU, 0), U32.is_le(lU, D.tk_root(kd)), hand)
  +hL = Ft.LVlt(kd, h, hv)
  +hl : {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lU), 16n), Nat.is_lt(h, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(lU), h, ev), Arr.BP.lt.trans(h, 1n+Ft.Rt(kd), 16n, hL, Ft.rt16(kd)))
  +e = D.tk_ent(kd, lU, iU)
  Equal.trans(Bool, Bool.or(U32.is_eq(e, 2147483648), U32.is_ne(U32.and(e, 15), 0)), Bool.or(U32.is_eq(e, 2147483648), U32.is_ne(lU, 0)), True{},
    Equal.cong(U32, Bool, z => Bool.or(U32.is_eq(e, 2147483648), U32.is_ne(z, 0)), U32.and(e, 15), lU, ENL(kd, hb, lU, iU, hl)),
    Equal.trans(Bool, Bool.or(U32.is_eq(e, 2147483648), U32.is_ne(lU, 0)), Bool.or(U32.is_eq(e, 2147483648), True{}), True{},
      Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(e, 2147483648), z), U32.is_ne(lU, 0), True{}, hne),
      Ft.orT(U32.is_eq(e, 2147483648))))

# The fill
# --------

# a put of v where hitf says, else F's entry
def HIT(c: Bool, +v: U32, +x: U32, +hv: {ok(v) == True{} : Bool}, +hx: {ok(x) == True{} : Bool}) -> {ok(Bool.pick(U32, c, v, x)) == True{} : Bool}:
  match c:
    case True{}:
      hv
    case False{}:
      hx

# a live length 1 + m: hfast_fill's puts of v over F
def STL(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +m: Nat, +hm: {Nat.is_lt(m, Ft.Rt(kd)) == True{} : Bool}, +v: U32, +hv: {ok(v) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {ok(Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {ok(Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Arr.AR.P2(Nat.sub(Ft.Rt(kd), 1n+m)), F, Ft.frev(NN, 1n+m), 1n+m, 0n, v), idx)) == True{} : Bool}:
  +L : Nat = 1n+m
  +hL : {Nat.is_lt(L, 1n+Ft.Rt(kd)) == True{} : Bool} = hm
  +Q = Arr.AR.P2(Nat.sub(Ft.Rt(kd), L))
  +NX = Arr.AR.A.at(4n, NN, L)
  +r = Ft.frev(NN, L)
  +hr = Equal.trans(Bool, Nat.is_lt(r, W.U(L, 1n)), Nat.is_lt(r, S.p2(L)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), W.U(L, 1n), S.p2(L), Equal.sym(Nat, S.p2(L), Arr.AR.P2(L), B.p2.P2(L))), Ft.REVB(L, NX, Ft.l32(kd, L, hL)))
  +hQ = Equal.trans(Nat, W.U(L, Q), Arr.C4.Nat.up(Nat.add(L, Nat.sub(Ft.Rt(kd), L)), 1n), Arr.AR.P2(Ft.Rt(kd)), Ft.upa(L, Nat.sub(Ft.Rt(kd), L), 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(L, Nat.sub(Ft.Rt(kd), L)), Ft.Rt(kd), Ft.e9(kd, L, hL)))
  +x = Arr.AR.A.at(Ft.Rt(kd), F, idx)
  +fr = Ft.FR(kd, Q, F, hF, r, L, 0n, v, idx, hidx, hr, Q, H.lt.self0(Q), hQ)
  Equal.trans(Bool, ok(Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Q, F, r, L, 0n, v), idx)), ok(Bool.pick(U32, Ft.hitf(Q, r, L, 0n, idx), v, x)), True{},
    Equal.cong(U32, Bool, z => ok(z), Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Q, F, r, L, 0n, v), idx), Bool.pick(U32, Ft.hitf(Q, r, L, 0n, idx), v, x), fr),
    HIT(Ft.hitf(Q, r, L, 0n, idx), v, x, hv, hok))

# one symbol's fill (stF), by whether the table takes its length
def STB(c: Bool, +kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +h: Nat, +lU: U32, +iU: U32, +ev: {U32.to_nat(lU) == h : Nat}, +ec: {Ft.lv9(kd, h) == c : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {ok(Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {ok(Arr.AR.A.at(Ft.Rt(kd), Bool.pick(Arr.D.BT, c, Ft.ffill(kd, Arr.AR.P2(Nat.sub(Ft.Rt(kd), h)), F, Ft.frev(NN, h), h, 0n, Ft.fv(kd, lU, iU)), F), idx)) == True{} : Bool}:
  match c:
    case False{}:
      hok
    case True{}:
      match h:
        case 0n:
          Arr.C1.Bool.clash.ft({ok(Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Arr.AR.P2(Nat.sub(Ft.Rt(kd), 0n)), F, Ft.frev(NN, 0n), 0n, 0n, Ft.fv(kd, lU, iU)), idx)) == True{} : Bool}, ec)
        case 1n+(+m):
          +hm = Equal.trans(Bool, Nat.is_lt(m, Ft.Rt(kd)), Ft.lv9(kd, 1n+m), True{}, Equal.sym(Bool, Ft.lv9(kd, 1n+m), Nat.is_lt(m, Ft.Rt(kd)), Ft.LV1(kd, m)), ec)
          STL(kd, hb, F, hF, NN, m, hm, Ft.fv(kd, lU, iU), OKV(kd, hb, 1n+m, lU, iU, ev, ec), idx, hidx, hok)

def STP(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +h: Nat, +lU: U32, +iU: U32, +ev: {U32.to_nat(lU) == h : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {ok(Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {ok(Arr.AR.A.at(Ft.Rt(kd), Ft.stF(kd, F, NN, h, Ft.fv(kd, lU, iU)), idx)) == True{} : Bool}:
  STB(Ft.lv9(kd, h), kd, hb, F, hF, NN, h, lU, iU, ev, {==}, idx, hidx, hok)

# hf_loop's fills over symbols i, i + 1, ..
def FLO(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, m: Nat, +i: Nat, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +iU: U32, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {ok(Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {ok(Arr.AR.A.at(Ft.Rt(kd), Ft.flF(kd, m, i, l, dl, Lt, NN, F, iU), idx)) == True{} : Bool}:
  match m:
    case 0n:
      hok
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb2))
      +lU = Arr.AR.A.at(dl, Lt, i)
      +h = S.nth(l, i)
      +ev = K.mirr.at(dl, Lt, l, hm, i, hil)
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb2)
      FLO(kd, hb, p, 1n+i, l, dl, Lt, hm, hb3, Ft.stN9(kd, NN, h), Ft.stN9.perf(kd, NN, h, hN), Ft.stF(kd, F, NN, h, Ft.fv(kd, lU, iU)), Ft.stF.perf(kd, F, NN, h, Ft.fv(kd, lU, iU), hF), (iU + 1 : U32), idx, hidx, STP(kd, hb, F, hF, NN, h, lU, iU, ev, idx, hidx, hok))

# Exported: every entry of the fast table (below its 2^root) is ok
def TNB(+kd: D.Tk, +hb: {blk(kd) == True{} : Bool}, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}) -> {ok(Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), idx)) == True{} : Bool}:
  +C = Ft.Ct(Ft.Rt(kd), D.tk_miss(kd))
  +h0 = Equal.trans(Bool, ok(Arr.AR.A.at(Ft.Rt(kd), C, idx)), ok(D.tk_miss(kd)), True{}, Equal.cong(U32, Bool, z => ok(z), Arr.AR.A.at(Ft.Rt(kd), C, idx), D.tk_miss(kd), Ft.Ct.at(Ft.Rt(kd), D.tk_miss(kd), idx)), OKM(kd, hb))
  FLO(kd, hb, S.lenl(l), 0n, l, dl, Lt, hm, H.lt.self0(S.lenl(l)), E.NXT(l), E.nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), C, Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)), 0, idx, hidx, h0)

# Exported: ffz's TG with the entry ok: rich_build's fast table (valid
# lengths, tbv) holds at any index an entry that is the miss or takes bits
def TGO(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}, +dist: Bool, +b: U32) -> Sigma<&2, &2, U32, e => Sigma<&2, &2, {Array.get(U32, Fs.FA(Lt, l, nU, dist), b) == (Fs.FA(Lt, l, nU, dist), e) : Array<U32> & U32}, _ => {ok(e) == True{} : Bool}>>:
  +A6 = Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))
  +A5 = Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), A6)
  +A4 = Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), A5)
  +A3 = Bool.and(K.mirr(dl, Lt, l, 0n), A4)
  +A2 = Bool.and(Arr.AR.perf(dl, Lt), A3)
  +td = Arr.BP.and.l(Nat.is_lt(dl, 32n), A2, ht)
  +t2 = Arr.BP.and.r(Nat.is_lt(dl, 32n), A2, ht)
  +tp = Arr.BP.and.l(Arr.AR.perf(dl, Lt), A3, t2)
  +t3 = Arr.BP.and.r(Arr.AR.perf(dl, Lt), A3, t2)
  +tm = Arr.BP.and.l(K.mirr(dl, Lt, l, 0n), A4, t3)
  +t4 = Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), A4, t3)
  +tdl = Arr.BP.and.l(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), A5, t4)
  +t5 = Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), A5, t4)
  +t6 = Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), A6, t5)
  +tn0 = Arr.BP.and.l(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q), t6)
  +tn = Pk.eq.true(U32.to_nat(nU), S.lenl(l), tn0)
  +kd = D.tk_of(dist, nU)
  +e : {Fs.FA(Lt, l, nU, dist) == Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)) : Array<U32>} = Ft.FT.eq(kd, dl, td, Lt, tp, l, tm, tdl, nU, tn)
  +hp : {Arr.AR.perf(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt)) == True{} : Bool} = Hr.fl.perf(kd, S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ft.Ct(Ft.Rt(kd), D.tk_miss(kd)), 0, Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)))
  +hr : {Nat.is_lt(Ft.Rt(kd), 32n) == True{} : Bool} = Nt.lt.le2(Ft.Rt(kd), 15n, 32n, Ft.rt15(kd), {==})
  +j = U32.and(b, U32.sub(Arr.AR.A.pow(Ft.Rt(kd)), 1))
  +hj = Am.UMlt(b, U32.sub(Arr.AR.A.pow(Ft.Rt(kd)), 1), Ft.Rt(kd), Arr.AR.msub(Ft.Rt(kd), Arr.AR.A.pow(Ft.Rt(kd)), Arr.AR.pow.val(Ft.Rt(kd), hr)))
  (Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), U32.to_nat(j)), (Am.GET(Ft.Rt(kd), Fs.FA(Lt, l, nU, dist), Ft.FTt(kd, l, dl, Lt), e, hp, hr, b), TNB(kd, blk.of(dist, nU), l, dl, Lt, tm, U32.to_nat(j), hj)))
