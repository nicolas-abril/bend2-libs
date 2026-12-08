# DFH from DF1, part 4: OKD's htw, the decoder's token checks against the
# full length lists: every symbol is live (its count is positive), the
# extra bits fit, and every copy reaches back at most as far as the bytes
# before it (LZ77's validity: dist <= position). See PROOF-PLAN.md (DFH).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzp.bend as P
import ./lzs.bend as Z
import ./lzt.bend as T
import ./tables.bend as Tb
import ./stream.bend as St
import ./hufflens.bend as HF
import ./hblock.bend as Hb
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./chunks2.bend as C2
import ./dfk.bend as K
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

def z1(X: Nat, +h: {Nat.is_lt(X, 1n) == True{} : Bool}) -> {Nat.is_eq(X, 0n) == True{} : Bool}:
  match X:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.C1.Bool.clash.ft({Nat.is_eq(1n+p, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Arr.V.Lt.no0(p)), h))

# a byte has no bits above the eighth
def SH8(+b: U32, +h: {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n)) == True{} : Bool}) -> {U32.is_eq(U32.shrn(b, 8n), 0) == True{} : Bool}:
  +x = U32.shrn(b, 8n)
  Equal.trans(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), U32.is_eq(x, 0), Tb.u.eq(x, 0)),
    z1(U32.to_nat(x), T.shrn.lt(8n, b, 0n, h)))

def ultn(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Tb.u.lt(a, b), h)

def lenn.pre(+d: Nat, +t: Arr.D.BT, I: Nat) -> {Pk.lenn(P.pre(d, t, I)) == I : Nat}:
  match I:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(P.pre(d, t, p)), p, lenn.pre(d, t, p))

# A literal
def TKLH(+b: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +l1: List<&2, Nat>, +hk: {U32.is_eq(b, Pk.M.byte(d, t, I)) == True{} : Bool}, +hl: {E.live(l1, b) == True{} : Bool}) -> {Hb.tkL(l1, b) == True{} : Bool}:
  +h8 = K.LB(b, d, t, I, hk)
  Arr.BP.and.mk(U32.is_eq(U32.shrn(b, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b))), SH8(b, h8),
    Arr.BP.and.mk(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b)), h8, hl))

# A copy, with history h holding at least dist bytes
def TKCH(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hk: {Z.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +hl1: {E.live(l1, (257 + Tb.lc(l) : U32)) == True{} : Bool}, +hl2: {E.live(l2, Tb.dc(dd)) == True{} : Bool}, +h: List<&2, U32>, +hh: {Nat.is_lt(Pk.lenn(h), U32.to_nat(dd)) == False{} : Bool})
    -> {Hb.tkC(l1, l2, Tb.lc(l), Tb.lex(l), Tb.dc(dd), Tb.dex(dd), h) == True{} : Bool}:
  +ha = Z.ule.of(3, l, K.kv3(l, dd, d, t, I, hk))
  +hb = Z.ule.of(l, 258, K.kv8(l, dd, d, t, I, hk))
  +h0 = K.kv0(l, dd, d, t, I, hk)
  +hd1 = Z.ule.of(1, dd, h0)
  +hd2 = K.kv1(l, dd, d, t, I, hk)
  +lc = Tb.lc(l)
  +dc = Tb.dc(dd)
  +a1 = Z.ule.nat(lc, 28, Tb.len.c.le(l, ha, hb))
  +a2 = Z.ule.nat(dc, 29, Tb.dist.c.le(dd, hD, hd1, hd2))
  +a3 = E.ex2(Tb.lex(l), D.len_extra(lc), L.lt.trans(U32.to_nat(D.len_extra(lc)), 8n, 32n, ultn(D.len_extra(lc), 8, Tb.len.eb.lt(l, ha, hb)), {==}), Tb.len.ex.lt(l, ha, hb))
  +a4 = E.ex2(Tb.dex(dd), D.dist_extra(dc), L.lt.trans(U32.to_nat(D.dist_extra(dc)), 16n, 32n, ultn(D.dist_extra(dc), 16, Tb.dist.db.lt(dd, hD, hd1, hd2)), {==}), Tb.dist.ex.lt(dd, hD, hd1, hd2))
  +hs = L.lt.trans(Nat.add(U32.to_nat(257), U32.to_nat(lc)), 286n, Arr.C4.Nat.up(32n, 1n), a1, Sk.p2.up(9n, 32n, {==}))
  +es = Arr.BP.U.add(257, lc, hs)
  +a5 = Equal.trans(Bool, Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Hb.live(l1, U32.to_nat((257 + lc : U32))), True{},
    Equal.cong(Nat, Bool, z => Hb.live(l1, z), Nat.add(257n, U32.to_nat(lc)), U32.to_nat((257 + lc : U32)), Equal.sym(Nat, U32.to_nat((257 + lc : U32)), Nat.add(U32.to_nat(257), U32.to_nat(lc)), es)), hl1)
  +eD = Z.TDIST(dd, hD, h0, hd2)
  +a7 = Equal.trans(Bool, Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, Tb.dex(dd)))), Bool.not(Nat.is_lt(Pk.lenn(h), U32.to_nat(dd))), True{},
    Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(Pk.lenn(h), z)), St.tdist(dc, Tb.dex(dd)), U32.to_nat(dd), eD),
    Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(Pk.lenn(h), U32.to_nat(dd)), False{}, hh))
  +B3 = Nat.is_lt(U32.to_nat(Tb.lex(l)), S.p2(U32.to_nat(D.len_extra(lc))))
  +B4 = Nat.is_lt(U32.to_nat(Tb.dex(dd)), S.p2(U32.to_nat(D.dist_extra(dc))))
  +B5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +B6 = Hb.live(l2, U32.to_nat(dc))
  +B7 = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, Tb.dex(dd))))
  Arr.BP.and.mk(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(B3, Bool.and(B4, Bool.and(B5, Bool.and(B6, B7))))), a1,
    Arr.BP.and.mk(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(B3, Bool.and(B4, Bool.and(B5, Bool.and(B6, B7)))), a2,
      Arr.BP.and.mk(B3, Bool.and(B4, Bool.and(B5, Bool.and(B6, B7))), a3,
        Arr.BP.and.mk(B4, Bool.and(B5, Bool.and(B6, B7)), a4,
          Arr.BP.and.mk(B5, Bool.and(B6, B7), a5, Arr.BP.and.mk(B6, B7, hl2, a7))))))

def kv2(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {Z.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(dd), 1n+I) == True{} : Bool}:
  +A0 = Nat.is_lt(0n, U32.to_nat(dd))
  +A1 = U32.is_le(dd, 32768)
  +A2 = Nat.is_lt(U32.to_nat(dd), 1n+I)
  +A3 = Nat.is_lt(U32.to_nat(l), 1n+258n)
  +A4 = L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd)))
  +v1 = Arr.BP.and.r(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), K.kvv(l, dd, d, t, I, hk))
  +v2 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, A4)), v1)
  Arr.BP.and.l(A2, Bool.and(A3, A4), v2)

# one token at position I, then the rest from its end
def TSW1(k: P.TkM, +acc: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +d: Nat, +t: Arr.D.BT, +I: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hk: {Z.kt(d, t, I, k) == True{} : Bool},
    +hok: {E.tkok(l1, l2, Z.tok(k)) == True{} : Bool}, +ha: {Hb.tsw(acc, l1, l2, P.pre(d, t, Z.kadv(k, I))) == True{} : Bool})
    -> {Hb.tsw(Con{Z.tok(k), acc}, l1, l2, P.pre(d, t, I)) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      +hl = Arr.BP.and.r(U32.is_lt(b, 256), E.live(l1, b), hok)
      +eb = L.ueq(b, Pk.M.byte(d, t, I), hk)
      +hr = Equal.trans(Bool, Hb.tsw(acc, l1, l2, Con{b, P.pre(d, t, I)}), Hb.tsw(acc, l1, l2, Con{Pk.M.byte(d, t, I), P.pre(d, t, I)}), True{},
        Equal.cong(U32, Bool, z => Hb.tsw(acc, l1, l2, Con{z, P.pre(d, t, I)}), b, Pk.M.byte(d, t, I), eb), ha)
      Arr.BP.and.mk(Hb.tkL(l1, b), Hb.tsw(acc, l1, l2, Con{b, P.pre(d, t, I)}), TKLH(b, d, t, I, l1, hk, hl), hr)
    case P.TMC{+l, +dd}:
      +lc = Tb.lc(l)
      +dc = Tb.dc(dd)
      +X3 = U32.is_lt(Tb.lex(l), U32.shln(1, U32.to_nat(D.len_extra(lc))))
      +X4 = U32.is_lt(Tb.dex(dd), U32.shln(1, U32.to_nat(D.dist_extra(dc))))
      +V1 = E.live(l1, (257 + lc : U32))
      +V2 = E.live(l2, dc)
      +q2 = Arr.BP.and.r(U32.is_lt(dc, 30), Bool.and(X3, Bool.and(X4, Bool.and(V1, V2))), Arr.BP.and.r(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(X3, Bool.and(X4, Bool.and(V1, V2)))), hok))
      +q4 = Arr.BP.and.r(X4, Bool.and(V1, V2), Arr.BP.and.r(X3, Bool.and(X4, Bool.and(V1, V2)), q2))
      +hl1 = Arr.BP.and.l(V1, V2, q4)
      +hl2 = Arr.BP.and.r(V1, V2, q4)
      +H0 = P.pre(d, t, I)
      +hh = Equal.trans(Bool, Nat.is_lt(Pk.lenn(H0), U32.to_nat(dd)), Nat.is_lt(I, U32.to_nat(dd)), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(dd)), Pk.lenn(H0), I, lenn.pre(d, t, I)), Nt.le.flip(U32.to_nat(dd), I, kv2(l, dd, d, t, I, hk)))
      +h0 = K.kv0(l, dd, d, t, I, hk)
      +hd2 = K.kv1(l, dd, d, t, I, hk)
      +e1 = Z.TLEN(l, K.kv3(l, dd, d, t, I, hk), K.kv8(l, dd, d, t, I, hk))
      +e2 = Z.TDIST(dd, hD, h0, hd2)
      +eh = Equal.trans(List<&2, U32>, St.rep(St.tlen(lc, Tb.lex(l)), St.tdist(dc, Tb.dex(dd)), H0), St.rep(U32.to_nat(l), St.tdist(dc, Tb.dex(dd)), H0), P.pre(d, t, Nat.add(I, U32.to_nat(l))),
        Equal.cong(Nat, List<&2, U32>, z => St.rep(z, St.tdist(dc, Tb.dex(dd)), H0), St.tlen(lc, Tb.lex(l)), U32.to_nat(l), e1),
        Equal.trans(List<&2, U32>, St.rep(U32.to_nat(l), St.tdist(dc, Tb.dex(dd)), H0), St.rep(U32.to_nat(l), U32.to_nat(dd), H0), P.pre(d, t, Nat.add(I, U32.to_nat(l))),
          Equal.cong(Nat, List<&2, U32>, z => St.rep(U32.to_nat(l), z, H0), St.tdist(dc, Tb.dex(dd)), U32.to_nat(dd), e2),
          Z.KT1(P.TMC{l, dd}, d, t, I, hk)))
      +hr = Equal.trans(Bool, Hb.tsw(acc, l1, l2, St.rep(St.tlen(lc, Tb.lex(l)), St.tdist(dc, Tb.dex(dd)), H0)), Hb.tsw(acc, l1, l2, P.pre(d, t, Nat.add(I, U32.to_nat(l)))), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hb.tsw(acc, l1, l2, z), St.rep(St.tlen(lc, Tb.lex(l)), St.tdist(dc, Tb.dex(dd)), H0), P.pre(d, t, Nat.add(I, U32.to_nat(l))), eh), ha)
      Arr.BP.and.mk(Hb.tkC(l1, l2, lc, Tb.lex(l), dc, Tb.dex(dd), H0), Hb.tsw(acc, l1, l2, St.rep(St.tlen(lc, Tb.lex(l)), St.tdist(dc, Tb.dex(dd)), H0)),
        TKCH(l, dd, d, t, I, hD, hk, l1, l2, hl1, hl2, H0, hh), hr)

# TSWG's one-step unfoldings, over variable tables (so no compare
# reaches the big ones)
def tw.nil(+acc: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +d: Nat, +t: Arr.D.BT, +B: Nat, +h: {Hb.tsw(acc, l1, l2, P.pre(d, t, Z.kend(B, []))) == True{} : Bool}) -> {Hb.tsw(Z.tsl([], acc), l1, l2, P.pre(d, t, B)) == True{} : Bool}:
  h

def tw.adv(k: P.TkM, r: List<&2, P.TkM>, +acc: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +d: Nat, +t: Arr.D.BT, +B: Nat, +h: {Hb.tsw(acc, l1, l2, P.pre(d, t, Z.kend(B, Con{k, r}))) == True{} : Bool}) -> {Hb.tsw(acc, l1, l2, P.pre(d, t, Z.kadv(k, Z.kend(B, r)))) == True{} : Bool}:
  h

def tw.tsl(k: P.TkM, r: List<&2, P.TkM>, +acc: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +d: Nat, +t: Arr.D.BT, +B: Nat, +h: {Hb.tsw(Z.tsl(r, Con{Z.tok(k), acc}), l1, l2, P.pre(d, t, B)) == True{} : Bool}) -> {Hb.tsw(Z.tsl(Con{k, r}, acc), l1, l2, P.pre(d, t, B)) == True{} : Bool}:
  h

def tw.emp(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hl: {E.live(l1, 256) == True{} : Bool}) -> {Hb.tsw([], l1, l2, h) == True{} : Bool}:
  hl

def TSWG(ks: List<&2, P.TkM>, +acc: List<&2, St.Tk>, +ks0: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv0: {Z.kv(d, t, B, ks0) == True{} : Bool}, +hv: {Z.kv(d, t, B, ks) == True{} : Bool}, +hc: {K.cpo(ks0, ks) == True{} : Bool},
    +ha: {Hb.tsw(acc, HF.mt(HF.VALS(ED.GL(Z.flt(ks0)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks0)), 30, 15)), P.pre(d, t, Z.kend(B, ks))) == True{} : Bool},
    +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+K.kn(ks0), Lk.Bd(dB)) == True{} : Bool})
    -> {Hb.tsw(Z.tsl(ks, acc), HF.mt(HF.VALS(ED.GL(Z.flt(ks0)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks0)), 30, 15)), P.pre(d, t, B)) == True{} : Bool}:
  match ks:
    case Nil{}:
      tw.nil(acc, HF.mt(HF.VALS(ED.GL(Z.flt(ks0)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks0)), 30, 15)), d, t, B, ha)
    case Con{+k, +r}:
      +G = ED.GL(Z.flt(ks0))
      +Gd = ED.GD(Z.fdt(ks0))
      +I = Z.kend(B, r)
      +hr = Arr.BP.and.l(Z.kv(d, t, B, r), Z.kt(d, t, I, k), hv)
      +hk = Arr.BP.and.r(Z.kv(d, t, B, r), Z.kt(d, t, I, k), hv)
      +hc1 = Arr.BP.and.l(K.kpos(ks0, k), K.cpo(ks0, r), hc)
      +hc2 = Arr.BP.and.r(K.kpos(ks0, k), K.cpo(ks0, r), hc)
      +hok = E2.TKOK(G, Gd, Z.tok(k), K.TKW(k, d, t, I, hD, hk), K.TKC(k, ks0, d, t, B, I, hD, hv0, hk, hc1, dB, h2, hK))
      tw.tsl(k, r, acc, HF.mt(HF.VALS(ED.GL(Z.flt(ks0)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks0)), 30, 15)), d, t, B, TSWG(r, Con{Z.tok(k), acc}, ks0, d, t, B, hD, hv0, hr, hc2, TSW1(k, acc, HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), d, t, I, hD, hk, hok, tw.adv(k, r, acc, HF.mt(HF.VALS(ED.GL(Z.flt(ks0)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks0)), 30, 15)), d, t, B, ha)), dB, h2, hK))

# Exported: OKD's htw for a block of valid tokens from B, against the bytes before B
def HTW(+ks: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {Z.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+K.kn(ks), Lk.Bd(dB)) == True{} : Bool})
    -> {Hb.tsw(Z.tsl(ks, []), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), P.pre(d, t, B)) == True{} : Bool}:
  TSWG(ks, [], ks, d, t, B, hD, hv, hv, K.CPS(ks), tw.emp(HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), P.pre(d, t, Z.kend(B, ks)), E2.a.heob(Z.flt(ks), Z.fdt(ks), K.H256(ks, d, t, B, hv, dB, h2, hK))), dB, h2, hK)
