# The reader's invariant (gzip-frame's gs4, RI) when the chain's window is
# cut to its last 32 KiB or put in a fresh array (lcut's REBASE and ROOMY):
# it holds for the new window, the bytes cut off moved to the history G
# (MV: at any place and any status but a full window; the reader's window
# is of any 4-byte-packed bytes, so the theorem is for the ghost window os
# of the caller and gives the invariant's own, os1, of the same bytes).
# Written by gen_lmove.py from gs4's RM, RT, RH and RS.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as Wn
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../deflate/proof/hufflens.bend as Hl
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wdi.bend as Wi
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gd6.bend as Gw
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/bytes.bend as By
import ../chain.bend as Cn
import ./lres.bend as Rs
import ./lcrc.bend as Cr
import ./lcut.bend as Lc
import ../../../deflate/proof/outbuf.bend as Ob

# Arrays back to their trees
# --------------------------

def fromArr(a: Array<U32>) -> Arr.D.BT:
  match a:
    case ALeaf{x}:
      Arr.BTL{x}
    case ANode{l, r}:
      Arr.BTN{fromArr(l), fromArr(r)}

def FA(t: Arr.D.BT) -> {fromArr(Arr.AR.toArr(t)) == t : Arr.D.BT}:
  match t:
    case Arr.BTL{x}:
      {==}
    case Arr.BTN{+l, +r}:
      Equal.trans(Arr.D.BT, Arr.BTN{fromArr(Arr.AR.toArr(l)), fromArr(Arr.AR.toArr(r))}, Arr.BTN{l, fromArr(Arr.AR.toArr(r))}, Arr.BTN{l, r},
        Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, fromArr(Arr.AR.toArr(r))}, fromArr(Arr.AR.toArr(l)), l, FA(l)),
        Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, fromArr(Arr.AR.toArr(r)), r, FA(r)))

# The window of a reader
# ----------------------

def swo(zz: Wn.Wz, A: Array<U32>, +p: U32) -> Wn.Wz:
  match zz:
    case Wn.Wz{br, o, pos, ph, last}:
      Wn.Wz{br, A, p, ph, last}

def wpos(zz: Wn.Wz) -> U32:
  match zz:
    case Wn.Wz{br, o, pos, ph, last}:
      pos

def wtree(zz: Wn.Wz) -> Arr.D.BT:
  match zz:
    case Wn.Wz{br, o, pos, ph, last}:
      fromArr(o)

def nfl(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RFull{}:
      False{}
    case r:
      True{}

# the status' facts do not look at the window
def SOK(+K: R4.Km, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, +lim2: U32, br: D.Br, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, -A: Array<U32>, +p: U32, +hn: {nfl(st) == True{} : Bool}, +h: {R4.sok(K, st, eof, N, lim, Wn.Wz{br, o, pos, ph, last}) == True{} : Bool}) -> {R4.sok(K, st, eof, N, lim2, Wn.Wz{br, A, p, ph, last}) == True{} : Bool}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      Arr.C1.Bool.clash.ft({R4.sok(K, Rr.RFull{}, eof, N, lim2, Wn.Wz{br, A, p, ph, last}) == True{} : Bool}, hn)
    case Rr.RIn{}:
      match br:
        case D.Br{a, +b, n, buf, +bc}:
          h
    case Rr.RDone{}:
      match br:
        case D.Br{a, +b, n, buf, +bc}:
          h
    case Rr.RBadCrc{}:
      h
    case Rr.RBadSize{}:
      h
    case Rr.RBadData{}:
      h

# packr's bytes are its list's (up to a full array)
# -------------------------------------------------

def READ(+d: Nat, rs: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(Pk.q4(j), Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Pk.M.byte(d, Pk.packr(d, rs), j) == Pk.Sp(rs, j) : U32}:
  match rs:
    case Nil{}:
      Pk.Zt.byte(d, j)
    case Con{+b, +r}:
      +t = Pk.packr(d, r)
      +n = Pk.lenn(r)
      +hn : {Nat.is_lt(n, Lk.Bd(d)) == True{} : Bool} = hl
      +hl2 = Nt.lt.le1(n, Lk.Bd(d), hn)
      +hk = Pk.q4.lt(n, Arr.AR.P2(d), hn)
      +hz = Equal.trans(U32, Pk.M.byte(d, t, n), Pk.Sp(r, n), 0, READ(d, r, n, hk, hl2), Pk.Sp.high(r, n, Pk.lt.irrefl(n)))
      +rp = Pk.RP(d, t, n, j, U32.and(b, 255), By.byte0(b), Pk.packr.perf(d, r), hk, hj, Pk.mask.b4(b), hz)
      Equal.trans(U32, Pk.M.byte(d, Pk.M.put(d, t, n, U32.and(b, 255)), j), Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), Pk.M.byte(d, t, j)), Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), Pk.Sp(r, j)), rp,
        Equal.cong(U32, U32, z => Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), z), Pk.M.byte(d, t, j), Pk.Sp(r, j), READ(d, r, j, hj, hl2)))

def BAP.go(os: List<&2, U32>, +e: Nat, +t: List<&2, U32>, +all: List<&2, U32>, +ea: {all == Lk.lapp(t, os) : List<&2, U32>}, +hl: {Nat.is_lt(Pk.lenn(all), 1n+Lk.Bd(e)) == True{} : Bool}) -> {Rs.BA(e, Pk.packr(e, all), os) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +n = Pk.lenn(r)
      +hna = Nt.lt.sub2(n, Pk.lenn(all), Pk.lenn(Lk.lapp(t, Con{b, r})), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), all, Lk.lapp(t, Con{b, r}), ea), Nt.lt.le2(n, 1n+n, Pk.lenn(Lk.lapp(t, Con{b, r})), Nt.le.addl(0n, n), Cr.le.app(t, Con{b, r})))
      +hn = Nt.lt.le2(n, Pk.lenn(all), Lk.Bd(e), hna, hl)
      +eb = Equal.trans(U32, Pk.M.byte(e, Pk.packr(e, all), n), Pk.Sp(all, n), U32.and(b, 255), READ(e, all, n, Pk.q4.lt(n, Arr.AR.P2(e), hn), hl),
    Equal.trans(U32, Pk.Sp(all, n), Pk.Sp(Lk.lapp(t, Con{b, r}), n), U32.and(b, 255), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, n), all, Lk.lapp(t, Con{b, r}), ea),
    Equal.trans(U32, Pk.Sp(Lk.lapp(t, Con{b, r}), n), Pk.Sp(Con{b, r}, n), U32.and(b, 255), Cr.Sp.low(t, Con{b, r}, n, Nt.le.addl(0n, n)),
    Cr.Sp.top(b, r))))
      Arr.BP.and.mk(U32.is_eq(Pk.M.byte(e, Pk.packr(e, all), n), U32.and(b, 255)), Rs.BA(e, Pk.packr(e, all), r), (%eb : {U32.is_eq(Pk.M.byte(e, Pk.packr(e, all), n), _) == True{} : Bool}; Nt.ueqr(Pk.M.byte(e, Pk.packr(e, all), n))),
        BAP.go(r, e, Lk.lapp(t, Con{b, []}), all, Equal.trans(List<&2, U32>, all, Lk.lapp(t, Con{b, r}), Lk.lapp(Lk.lapp(t, Con{b, []}), r), ea, Lc.lapp.snoc(t, b, r)), hl))

# Exported
def BAP(+e: Nat, +os: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}) -> {Rs.BA(e, Pk.packr(e, os), os) == True{} : Bool}:
  BAP.go(os, e, [], os, {==}, hl)

# the sizes the proofs do not unfold: a quarter of 32 KiB in words, 2^32
def SZ(+e: Nat, +P: Nat) -> Data:
  Sigma<&2, &2, Nat, n8 => Sigma<&2, &2, {Ob.dd(n8) == P : Nat}, _ => Sigma<&2, &2, Nat, M => Sigma<&2, &2, {Arr.C4.Nat.up(32n, 1n) == M : Nat}, _ => {Nat.is_lt(Lk.Bd(e), 1n+M) == True{} : Bool}>>>>

# two windows of the same bytes, cut
def CUT2(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +n8: Nat, +hW: {Ob.dd(n8) == P : Nat}, +M: Nat, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +hMB: {Nat.is_lt(Lk.Bd(e), 1n+M) == True{} : Bool}, +os: List<&2, U32>, +os1: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hl: {Pk.lenn(os) == Pk.lenn(os1) : Nat}, +ht: {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, +e2: Nat) -> {Pk.packr(e2, Wo.tk(P, os1)) == Pk.packr(e2, Wo.tk(P, os)) : Arr.D.BT}:
  +y = Pk.packr(e, os)
  +hy = Pk.packr.perf(e, os)
  +s = (pos - Cn.hist() : U32)
  +hs = Equal.trans(Nat, Nat.add(U32.to_nat(s), P), Nat.add(Pk.lenn(os), 0n), Pk.lenn(os), Lc.SUBH(P, hP, pos, Pk.lenn(os), hp, False{}, hoP, M, eM), Rs.ad0(Pk.lenn(os)))
  +hO1 = Nt.le.rw(Pk.lenn(os1), Pk.lenn(os), Lk.Bd(e), Equal.sym(Nat, Pk.lenn(os), Pk.lenn(os1), hl), hO)
  +hb1 : {Rs.BA(e, y, os1) == True{} : Bool} = (%Equal.sym(Arr.D.BT, y, Pk.packr(e, os1), ht) : {Rs.BA(e, _, os1) == True{} : Bool}; BAP(e, os1, hO1))
  +h1P : {Nat.is_lt(Pk.lenn(os1), P) == False{} : Bool} = (%hl : {Nat.is_lt(_, P) == False{} : Bool}; hoP)
  +hs1 = Equal.trans(Nat, Nat.add(U32.to_nat(s), P), Pk.lenn(os), Pk.lenn(os1), hs, hl)
  +c0 = Lc.CUTL(e, h2, y, hy, M, Arr.AR.P2(30n), {==}, eM, hMB, os, BAP(e, os, hO), hO, P, n8, hW, hoP, s, hs, e2)
  +c1 = Lc.CUTL(e, h2, y, hy, M, Arr.AR.P2(30n), {==}, eM, hMB, os1, hb1, hO1, P, n8, hW, h1P, s, hs1, e2)
  Equal.trans(Arr.D.BT, Pk.packr(e2, Wo.tk(P, os1)), Pk.packr(e2, Lc.EXT(n8, y, s, [])), Pk.packr(e2, Wo.tk(P, os)), Equal.sym(Arr.D.BT, Pk.packr(e2, Lc.EXT(n8, y, s, [])), Pk.packr(e2, Wo.tk(P, os1)), c1), c0)

def CUT2.s(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +os1: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hl: {Pk.lenn(os) == Pk.lenn(os1) : Nat}, +ht: {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, +e2: Nat) -> {Pk.packr(e2, Wo.tk(P, os1)) == Pk.packr(e2, Wo.tk(P, os)) : Arr.D.BT}:
  match sz:
    case (+n8, +a1):
      match a1:
        case (+hW, +a2):
          match a2:
            case (+M, +a3):
              match a3:
                case (+eM, +hMB):
                  CUT2(e, h2, P, hP, n8, hW, M, eM, hMB, os, os1, hoP, hO, pos, hp, hl, ht, e2)

# Exported: they are right
def SZ.i(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}) -> SZ(e, P):
  (8192n, (Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(Cn.hist()), P, Lc.HW(), hP), (Arr.C4.Nat.up(32n, 1n), ({==}, Nt.lt.le1(Lk.Bd(e), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(e, h2))))))

# the history's size as the floor's cap (gmf's hQ), with no unary 32768
def HQ2(+P: Nat, +Q: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +hQ: {P == Q : Nat}) -> {S.p2(15n) == Q : Nat}:
  +hu = Equal.trans(Nat, U32.to_nat(Cn.hist()), Arr.AR.P2(15n), S.p2(15n), Equal.trans(Nat, U32.to_nat(Cn.hist()), U32.to_nat(Arr.AR.A.pow(15n)), Arr.AR.P2(15n), Equal.cong(U32, Nat, w => U32.to_nat(w), Cn.hist(), Arr.AR.A.pow(15n), {==}), Arr.AR.pow.val(15n, {==})), Hl.PP(15n))
  Equal.trans(Nat, S.p2(15n), P, Q, Equal.trans(Nat, S.p2(15n), U32.to_nat(Cn.hist()), P, Equal.sym(Nat, U32.to_nat(Cn.hist()), S.p2(15n), hu), hP), hQ)

def OW1(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +Q: Nat, +h: R4.OW(os, pos, G, lim, Q)) -> {U32.to_nat(pos) == Pk.lenn(os) : Nat}:
  match h:
    case (+a, +b):
      a

# the history and the window are one list
def HEQ(+P: Nat, +os: List<&2, U32>, +G: List<&2, U32>) -> {Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)) == Lk.lapp(os, G) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp(Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), G), Lk.lapp(os, G),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), G), Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp.assoc(Wo.tk(P, os), Wo.dp(P, os), G)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), os, Wo.tk.dp(P, os)))

def TKQ(+os: List<&2, U32>, +Q: Nat, +P: Nat, +hQ: {P == Q : Nat}, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(Wo.tk(P, os)), Q) == False{} : Bool}:
  %hQ : {Nat.is_lt(Pk.lenn(Wo.tk(P, os)), _) == False{} : Bool}
  %Equal.sym(Nat, Pk.lenn(Wo.tk(P, os)), P, Wo.tk.len(P, os, hoP)) : {Nat.is_lt(_, P) == False{} : Bool}
  Pk.lt.irrefl(P)

def OW2(+os: List<&2, U32>, +G: List<&2, U32>, +Q: Nat, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +hQ: {P == Q : Nat}, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}) -> R4.OW(Wo.tk(P, os), Cn.hist(), G, lim2, Q):
  +l = Wo.tk.len(P, os, hoP)
  (Equal.trans(Nat, U32.to_nat(Cn.hist()), P, Pk.lenn(Wo.tk(P, os)), hP, Equal.sym(Nat, Pk.lenn(Wo.tk(P, os)), P, l)), (Nt.le.rw(Pk.lenn(Wo.tk(P, os)), P, U32.to_nat(lim2), l, hL), Wi.GOKF(Wo.tk(P, os), G, Q, TKQ(os, Q, P, hQ, hoP))))

# where the window's start stood, the caller's new from is the history's
def FR(+from: U32, +pos: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e: {from == pos : U32}) -> {from2 == Cn.hist() : U32}:
  Nt.ueq(from2, Cn.hist(), (%Equal.trans(Bool, U32.is_eq(from, pos), U32.is_eq(pos, pos), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, pos), from, pos, e), Nt.ueqr(pos)) : {Bool.or(Bool.not(_), U32.is_eq(from2, Cn.hist())) == True{} : Bool}; hf))

# The invariant moved
# -------------------

def MV.RM(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, h: R4.RM(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RM(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, from2, eof, st, seen, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match h:
    case (+os1, +w0):
      match w0:
        case (+pos1, +w1):
          match w1:
            case (+q_s, +w2):
              match w2:
                case (+q_done, +w3):
                  match w3:
                    case (+q_D, +w4):
                      match w4:
                        case (+q_o, +w5):
                          match w5:
                            case (+q_tl, +w6):
                              match w6:
                                case (+q_o2, +w7):
                                  match w7:
                                    case (+q_pad, +w8):
                                      match w8:
                                        case (+q_B, +w9):
                                          match w9:
                                            case (+q_k, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +w15):
                                                                  match w15:
                                                                    case (+f16, +w16):
                                                                      match w16:
                                                                        case (+f17, +w17):
                                                                          match w17:
                                                                            case (+f18, +w18):
                                                                              match w18:
                                                                                case (+f19, +w19):
                                                                                  match w19:
                                                                                    case (+f20, +w20):
                                                                                      match w20:
                                                                                        case (+f21, +w21):
                                                                                          match w21:
                                                                                            case (+f22, +w22):
                                                                                              match w22:
                                                                                                case (+f23, +w23):
                                                                                                  match w23:
                                                                                                    case (+f24, +w24):
                                                                                                      match w24:
                                                                                                        case (+f25, +w25):
                                                                                                          match w25:
                                                                                                            case (+f26, +f27):
                                                                                                              +ow1 = OW1(os1, pos1, G, lim, Q, f14)
                                                                                                              +zp = Equal.cong(Wn.Wz, U32, x => wpos(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Ws.wz(d, Wp.win(z, I, N), n, e, os1, pos1, q_s, q_k), f11)
                                                                                                              +zt = Equal.trans(Arr.D.BT, Pk.packr(e, os), fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os1), Equal.sym(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os), FA(Pk.packr(e, os))), Equal.trans(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), fromArr(Arr.AR.toArr(Pk.packr(e, os1))), Pk.packr(e, os1), Equal.cong(Wn.Wz, Arr.D.BT, x => wtree(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Ws.wz(d, Wp.win(z, I, N), n, e, os1, pos1, q_s, q_k), f11), FA(Pk.packr(e, os1))))
                                                                                                              +hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(pos), Pk.lenn(os1), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pos1), Pk.lenn(os1), Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pos1, zp), ow1))
                                                                                                              +h1P : {Nat.is_lt(Pk.lenn(os1), P) == False{} : Bool} = (%hl : {Nat.is_lt(_, P) == False{} : Bool}; hoP)
                                                                                                              +o2 = Wo.tk(P, os1)
                                                                                                              +G2 = Lk.lapp(Wo.dp(P, os1), G)
                                                                                                              +c2 = CUT2.s(e, h2, P, hP, sz, os, os1, hoP, hO, pos, hp, hl, zt, e2)
                                                                                                              +eH = HEQ(P, os1, G)
                                                                                                              (os1, (G2, (hl, (zt, (eH, (o2, (Cn.hist(), (q_s, (q_done, (q_D, (q_o, (q_tl, (q_o2, (q_pad, (q_B, (q_k, ((%c2 : {Wn.Wz{br, Arr.AR.toArr(_), Cn.hist(), ph, last} == Ws.wz(d, Wp.win(z, I, N), n, e2, o2, Cn.hist(), q_s, q_k) : Wn.Wz}; Equal.cong(Wn.Wz, Wn.Wz, x => swo(x, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Ws.wz(d, Wp.win(z, I, N), n, e, os1, pos1, q_s, q_k), f11)), (f12, (FR(from, pos, from2, hf, Equal.trans(U32, from, pos1, pos, f13, Equal.sym(U32, pos, pos1, zp))), (OW2(os1, G2, Q, P, hP, hQ, h1P, lim2, hL), (Gw.OSLX(Rr.mem_floor(pos1, seen), Rr.mem_floor(Cn.hist(), seen), 8n, z, I, N, eof, Gb.TM(q_pad, List.drop(&2, U32, z, q_B), z), Q, St.onto(q_o, St.onto(q_done, [])), G, os1, pos1, q_s, f15, P, Cn.hist(), Equal.trans(Nat, U32.to_nat(Cn.hist()), P, Pk.lenn(o2), hP, Equal.sym(Nat, Pk.lenn(o2), P, Wo.tk.len(P, os1, h1P))), TKQ(os1, Q, P, hQ, h1P), Mf.DROPM(Ws.smod(q_s), os1, o2, pos1, Cn.hist(), seen, Q, HQ2(P, Q, hP, hQ), ow1, Equal.trans(Nat, U32.to_nat(Cn.hist()), P, Pk.lenn(o2), hP, Equal.sym(Nat, Pk.lenn(o2), P, Wo.tk.len(P, os1, h1P))), TKQ(os1, Q, P, hQ, h1P), Mf.INV.m(Rr.mem_floor(pos1, seen), 8n, z, I, N, eof, Gb.TM(q_pad, List.drop(&2, U32, z, q_B), z), Q, St.onto(q_o, St.onto(q_done, [])), G, os1, pos1, q_s, f15))), (f16, (f17, (f18, (f19, (f20, (f21, (Equal.trans(List<&2, U32>, Lk.lapp(o2, G2), Lk.lapp(os1, G), St.onto(q_D, St.onto(q_done, [])), eH, f22), (f23, (f24, (f25, (f26, f27))))))))))))))))))))))))))))))))

def MV.RT(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, h: R4.RT(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RT(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, from2, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match h:
    case (+q_P, +w0):
      match w0:
        case (+q_p, +w1):
          match w1:
            case (+os1, +w2):
              match w2:
                case (+pos1, +w3):
                  match w3:
                    case (+q_done, +w4):
                      match w4:
                        case (+q_o, +w5):
                          match w5:
                            case (+q_tl, +w6):
                              match w6:
                                case (+q_o2, +w7):
                                  match w7:
                                    case (+f8, +w8):
                                      match w8:
                                        case (+f9, +w9):
                                          match w9:
                                            case (+f10, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +w15):
                                                                  match w15:
                                                                    case (+f16, +w16):
                                                                      match w16:
                                                                        case (+f17, +w17):
                                                                          match w17:
                                                                            case (+f18, +w18):
                                                                              match w18:
                                                                                case (+f19, +f20):
                                                                                  +ow1 = OW1(os1, pos1, G, lim, Q, f12)
                                                                                  +zp = Equal.cong(Wn.Wz, U32, x => wpos(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f8)
                                                                                  +zt = Equal.trans(Arr.D.BT, Pk.packr(e, os), fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os1), Equal.sym(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os), FA(Pk.packr(e, os))), Equal.trans(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), fromArr(Arr.AR.toArr(Pk.packr(e, os1))), Pk.packr(e, os1), Equal.cong(Wn.Wz, Arr.D.BT, x => wtree(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f8), FA(Pk.packr(e, os1))))
                                                                                  +hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(pos), Pk.lenn(os1), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pos1), Pk.lenn(os1), Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pos1, zp), ow1))
                                                                                  +h1P : {Nat.is_lt(Pk.lenn(os1), P) == False{} : Bool} = (%hl : {Nat.is_lt(_, P) == False{} : Bool}; hoP)
                                                                                  +o2 = Wo.tk(P, os1)
                                                                                  +G2 = Lk.lapp(Wo.dp(P, os1), G)
                                                                                  +c2 = CUT2.s(e, h2, P, hP, sz, os, os1, hoP, hO, pos, hp, hl, zt, e2)
                                                                                  +eH = HEQ(P, os1, G)
                                                                                  (os1, (G2, (hl, (zt, (eH, (q_P, (q_p, (o2, (Cn.hist(), (q_done, (q_o, (q_tl, (q_o2, ((%c2 : {Wn.Wz{br, Arr.AR.toArr(_), Cn.hist(), ph, last} == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()) : Wn.Wz}; Equal.cong(Wn.Wz, Wn.Wz, x => swo(x, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f8)), (FR(from, pos, from2, hf, Equal.trans(U32, from, pos1, pos, f9, Equal.sym(U32, pos, pos1, zp))), (f10, (f11, (OW2(os1, G2, Q, P, hP, hQ, h1P, lim2, hL), (Equal.trans(List<&2, U32>, Lk.lapp(o2, G2), Lk.lapp(os1, G), St.onto(q_o, St.onto(q_done, [])), eH, f13), (f14, (f15, (f16, (f17, (f18, (f19, f20)))))))))))))))))))))))))

def MV.RH(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +first: Bool, h: R4.RH(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RH(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, from2, first, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match h:
    case (+q_P, +w0):
      match w0:
        case (+q_p, +w1):
          match w1:
            case (+os1, +w2):
              match w2:
                case (+pos1, +w3):
                  match w3:
                    case (+q_done, +w4):
                      match w4:
                        case (+q_Y, +w5):
                          match w5:
                            case (+q_orest, +w6):
                              match w6:
                                case (+f7, +w7):
                                  match w7:
                                    case (+f8, +w8):
                                      match w8:
                                        case (+f9, +w9):
                                          match w9:
                                            case (+f10, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +f16):
                                                                  +ow1 = OW1(os1, pos1, G, lim, Q, f11)
                                                                  +zp = Equal.cong(Wn.Wz, U32, x => wpos(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f7)
                                                                  +zt = Equal.trans(Arr.D.BT, Pk.packr(e, os), fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os1), Equal.sym(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os), FA(Pk.packr(e, os))), Equal.trans(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), fromArr(Arr.AR.toArr(Pk.packr(e, os1))), Pk.packr(e, os1), Equal.cong(Wn.Wz, Arr.D.BT, x => wtree(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f7), FA(Pk.packr(e, os1))))
                                                                  +hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(pos), Pk.lenn(os1), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pos1), Pk.lenn(os1), Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pos1, zp), ow1))
                                                                  +h1P : {Nat.is_lt(Pk.lenn(os1), P) == False{} : Bool} = (%hl : {Nat.is_lt(_, P) == False{} : Bool}; hoP)
                                                                  +o2 = Wo.tk(P, os1)
                                                                  +G2 = Lk.lapp(Wo.dp(P, os1), G)
                                                                  +c2 = CUT2.s(e, h2, P, hP, sz, os, os1, hoP, hO, pos, hp, hl, zt, e2)
                                                                  +eH = HEQ(P, os1, G)
                                                                  (os1, (G2, (hl, (zt, (eH, (q_P, (q_p, (o2, (Cn.hist(), (q_done, (q_Y, (q_orest, ((%c2 : {Wn.Wz{br, Arr.AR.toArr(_), Cn.hist(), ph, last} == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()) : Wn.Wz}; Equal.cong(Wn.Wz, Wn.Wz, x => swo(x, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f7)), (FR(from, pos, from2, hf, Equal.trans(U32, from, pos1, pos, f8, Equal.sym(U32, pos, pos1, zp))), (f9, (f10, (OW2(os1, G2, Q, P, hP, hQ, h1P, lim2, hL), (Equal.trans(List<&2, U32>, Lk.lapp(o2, G2), Lk.lapp(os1, G), St.onto(q_done, []), eH, f12), (f13, (f14, (f15, f16)))))))))))))))))))))

def MV.RS(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +flg: U32, +hh: Rr.Hp, +crc: U32, +cnt: U32, h: R4.RS(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, from, flg, hh, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RS(K, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, from2, flg, hh, crc, cnt, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match h:
    case (+q_P, +w0):
      match w0:
        case (+q_p, +w1):
          match w1:
            case (+os1, +w2):
              match w2:
                case (+pos1, +w3):
                  match w3:
                    case (+q_done, +w4):
                      match w4:
                        case (+q_X, +w5):
                          match w5:
                            case (+q_R, +w6):
                              match w6:
                                case (+q_o, +w7):
                                  match w7:
                                    case (+q_tl, +w8):
                                      match w8:
                                        case (+q_o2, +w9):
                                          match w9:
                                            case (+f10, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +w15):
                                                                  match w15:
                                                                    case (+f16, +w16):
                                                                      match w16:
                                                                        case (+f17, +w17):
                                                                          match w17:
                                                                            case (+f18, +w18):
                                                                              match w18:
                                                                                case (+f19, +w19):
                                                                                  match w19:
                                                                                    case (+f20, +w20):
                                                                                      match w20:
                                                                                        case (+f21, +w21):
                                                                                          match w21:
                                                                                            case (+f22, +f23):
                                                                                              +ow1 = OW1(os1, pos1, G, lim, Q, f14)
                                                                                              +zp = Equal.cong(Wn.Wz, U32, x => wpos(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f10)
                                                                                              +zt = Equal.trans(Arr.D.BT, Pk.packr(e, os), fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os1), Equal.sym(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), Pk.packr(e, os), FA(Pk.packr(e, os))), Equal.trans(Arr.D.BT, fromArr(Arr.AR.toArr(Pk.packr(e, os))), fromArr(Arr.AR.toArr(Pk.packr(e, os1))), Pk.packr(e, os1), Equal.cong(Wn.Wz, Arr.D.BT, x => wtree(x), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f10), FA(Pk.packr(e, os1))))
                                                                                              +hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(pos), Pk.lenn(os1), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pos1), Pk.lenn(os1), Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pos1, zp), ow1))
                                                                                              +h1P : {Nat.is_lt(Pk.lenn(os1), P) == False{} : Bool} = (%hl : {Nat.is_lt(_, P) == False{} : Bool}; hoP)
                                                                                              +o2 = Wo.tk(P, os1)
                                                                                              +G2 = Lk.lapp(Wo.dp(P, os1), G)
                                                                                              +c2 = CUT2.s(e, h2, P, hP, sz, os, os1, hoP, hO, pos, hp, hl, zt, e2)
                                                                                              +eH = HEQ(P, os1, G)
                                                                                              (os1, (G2, (hl, (zt, (eH, (q_P, (q_p, (o2, (Cn.hist(), (q_done, (q_X, (q_R, (q_o, (q_tl, (q_o2, ((%c2 : {Wn.Wz{br, Arr.AR.toArr(_), Cn.hist(), ph, last} == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()) : Wn.Wz}; Equal.cong(Wn.Wz, Wn.Wz, x => swo(x, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()), Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, os1)), pos1), f10)), (FR(from, pos, from2, hf, Equal.trans(U32, from, pos1, pos, f11, Equal.sym(U32, pos, pos1, zp))), (f12, (f13, (OW2(os1, G2, Q, P, hP, hQ, h1P, lim2, hL), (Equal.trans(List<&2, U32>, Lk.lapp(o2, G2), Lk.lapp(os1, G), St.onto(q_done, []), eH, f15), (f16, (f17, (f18, (f19, (f20, (f21, (f22, f23))))))))))))))))))))))))))))

def MV.RTS(st: Rr.Rs, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, h: R4.RTS(K, st, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RTS(K, st, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, from2, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match st:
    case Rr.RGo{}:
      MV.RT(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, h)
    case Rr.RFull{}:
      MV.RT(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, h)
    case Rr.RIn{}:
      MV.RT(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, h)
    case Rr.RDone{}:
      MV.RT(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, h)
    case Rr.RBadCrc{}:
      (os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))
    case Rr.RBadSize{}:
      (os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))
    case Rr.RBadData{}:
      (os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))

def MV.RSS(st: Rr.Rs, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +flg: U32, +hh: Rr.Hp, +crc: U32, +cnt: U32, h: R4.RSS(K, st, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, from, flg, hh, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RSS(K, st, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, from2, flg, hh, crc, cnt, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match st:
    case Rr.RGo{}:
      MV.RS(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, flg, hh, crc, cnt, h)
    case Rr.RFull{}:
      MV.RS(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, flg, hh, crc, cnt, h)
    case Rr.RIn{}:
      MV.RS(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, flg, hh, crc, cnt, h)
    case Rr.RDone{}:
      MV.RS(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, flg, hh, crc, cnt, h)
    case Rr.RBadCrc{}:
      (os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))
    case Rr.RBadSize{}:
      (os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))
    case Rr.RBadData{}:
      (os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))

def MV.A(at: Rr.At, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +eof: Bool, st: Rr.Rs, h: R4.RA(K, at, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RA(K, at, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, from2, eof, st, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>:
  match at:
    case Rr.AMem{+seen}:
      MV.RM(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, st, seen, h)
    case Rr.ATrl{}:
      MV.RTS(st, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, h)
    case Rr.AHdr{}:
      MV.RH(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, False{}, h)
    case Rr.AFirst{}:
      MV.RH(e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, True{}, h)
    case Rr.AScan{+flg, +hp2}:
      MV.RSS(st, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, flg, hp2, crc, cnt, h)

def MV.I(+e: Nat, +P: Nat, +os: List<&2, U32>, +e2: Nat, +lim2: U32, +Q: Nat, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from2: U32, -at: Rr.At, +eof: Bool, +eof2: Bool, -st: Rr.Rs,
    +e1: {eof2 == eof : Bool}, +e3: {R4.sok(K, st, eof, N, lim2, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}) == True{} : Bool}, r: Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RA(K, at, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, from2, eof, st, d, z, I, N, n, e2, lim2, Q, G2, out, m)>>>>>) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RI(K, Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, total, from2, at, eof2, st}, d, z, I, N, n, eof, e2, lim2, Q, G2, out, m)>>>>>:
  match r:
    case (+o1, +r1):
      match r1:
        case (+G2, +r2):
          match r2:
            case (+r3, +r4):
              match r4:
                case (+r5, +r6):
                  match r6:
                    case (+r7, +r8):
                      (o1, (G2, (r3, (r5, (r7, (e1, (e3, r8)))))))

def MV.S(st: Rr.Rs, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, at: Rr.At, +eof: Bool, +eof2: Bool, +hn: {nfl(st) == True{} : Bool}, +e1: {eof2 == eof : Bool}, +e3: {R4.sok(K, st, eof, N, lim, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}) == True{} : Bool}, h3: R4.RA(K, at, Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RI(K, Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, total, from2, at, eof2, st}, d, z, I, N, n, eof, e2, lim2, Q, G2, out, m)>>>>>:
  match st:
    case Rr.RGo{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RGo{}, e1, SOK(K, Rr.RGo{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RGo{}, h3))
    case Rr.RFull{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RFull{}, e1, SOK(K, Rr.RFull{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RFull{}, h3))
    case Rr.RIn{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RIn{}, e1, SOK(K, Rr.RIn{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RIn{}, h3))
    case Rr.RDone{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RDone{}, e1, SOK(K, Rr.RDone{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RDone{}, h3))
    case Rr.RBadCrc{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RBadCrc{}, e1, SOK(K, Rr.RBadCrc{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RBadCrc{}, h3))
    case Rr.RBadSize{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RBadSize{}, e1, SOK(K, Rr.RBadSize{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RBadSize{}, h3))
    case Rr.RBadData{}:
      MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, Rr.RBadData{}, e1, SOK(K, Rr.RBadData{}, eof, N, lim, lim2, br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), hn, e3), MV.A(at, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, eof, Rr.RBadData{}, h3))

# Exported: the reader's invariant, its window os cut to the last P = 32
# KiB, in an array of 2^e2 words under any limit of at least P: the bytes
# cut off go to the history (the window and the history together are as
# they were)
def MV(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +sz: SZ(e, P), +os: List<&2, U32>, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +from2: U32, +hf: {Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == True{} : Bool}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {Nat.is_lt(P, 1n+U32.to_nat(lim2)) == True{} : Bool}, +Q: Nat, +hQ: {P == Q : Nat}, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, br: D.Br, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, at: Rr.At, +eof: Bool, +eof2: Bool, st: Rr.Rs, +hn: {nfl(st) == True{} : Bool}, h: R4.RI(K, Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RI(K, Rr.Rd{Wn.Wz{br, Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, total, from2, at, eof2, st}, d, z, I, N, n, eof, e2, lim2, Q, G2, out, m)>>>>>:
  match h:
    case (+e1, +h1):
      match h1:
        case (+e3, +h3):
          MV.S(st, e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, at, eof, eof2, hn, e1, e3, h3)
