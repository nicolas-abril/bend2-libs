# Writes lmove.bend: the reader's invariant when the chain's window is cut.
# Run from its directory: python3 gen_lmove.py OUT
import re
import sys

from genlib import F, LU, T, chain, cong, sigma, w, write

N, U = "Nat", "U32"
LT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {T}}}"
LE = lambda a, b: LT(a, "1n+" + b)
EQN = lambda a, b: f"{{{a} == {b} : Nat}}"
w("""# The reader's invariant (gzip-frame's gs4, RI) when the chain's window is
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

""")

w(f"""# packr's bytes are its list's (up to a full array)
# -------------------------------------------------

def READ(+d: Nat, rs: {LU}, +j: Nat, +hj: {LT('Pk.q4(j)', 'Arr.AR.P2(d)')}, +hl: {LE('Pk.lenn(rs)', 'Lk.Bd(d)')}) -> {{Pk.M.byte(d, Pk.packr(d, rs), j) == Pk.Sp(rs, j) : U32}}:
  match rs:
    case Nil{{}}:
      Pk.Zt.byte(d, j)
    case Con{{+b, +r}}:
      +t = Pk.packr(d, r)
      +n = Pk.lenn(r)
      +hn : {LT('n', 'Lk.Bd(d)')} = hl
      +hl2 = Nt.lt.le1(n, Lk.Bd(d), hn)
      +hk = Pk.q4.lt(n, Arr.AR.P2(d), hn)
      +hz = Equal.trans(U32, Pk.M.byte(d, t, n), Pk.Sp(r, n), 0, READ(d, r, n, hk, hl2), Pk.Sp.high(r, n, Pk.lt.irrefl(n)))
      +rp = Pk.RP(d, t, n, j, U32.and(b, 255), By.byte0(b), Pk.packr.perf(d, r), hk, hj, Pk.mask.b4(b), hz)
      Equal.trans(U32, Pk.M.byte(d, Pk.M.put(d, t, n, U32.and(b, 255)), j), Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), Pk.M.byte(d, t, j)), Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), Pk.Sp(r, j)), rp,
        Equal.cong(U32, U32, z => Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), z), Pk.M.byte(d, t, j), Pk.Sp(r, j), READ(d, r, j, hj, hl2)))

def BAP.go(os: {LU}, +e: Nat, +t: {LU}, +all: {LU}, +ea: {{all == Lk.lapp(t, os) : {LU}}}, +hl: {LE('Pk.lenn(all)', 'Lk.Bd(e)')}) -> {{Rs.BA(e, Pk.packr(e, all), os) == {T}}}:
  match os:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +n = Pk.lenn(r)
      +hna = Nt.lt.sub2(n, Pk.lenn(all), Pk.lenn(Lk.lapp(t, Con{{b, r}})), Equal.cong({LU}, Nat, z => Pk.lenn(z), all, Lk.lapp(t, Con{{b, r}}), ea), Nt.lt.le2(n, 1n+n, Pk.lenn(Lk.lapp(t, Con{{b, r}})), Nt.le.addl(0n, n), Cr.le.app(t, Con{{b, r}})))
      +hn = Nt.lt.le2(n, Pk.lenn(all), Lk.Bd(e), hna, hl)
      +eb = """ + chain(U, ["Pk.M.byte(e, Pk.packr(e, all), n)", "Pk.Sp(all, n)", "Pk.Sp(Lk.lapp(t, Con{b, r}), n)", "Pk.Sp(Con{b, r}, n)", "U32.and(b, 255)"], [
    "READ(e, all, n, Pk.q4.lt(n, Arr.AR.P2(e), hn), hl)",
    cong(LU, U, "z => Pk.Sp(z, n)", "all", "Lk.lapp(t, Con{b, r})", "ea"),
    "Cr.Sp.low(t, Con{b, r}, n, Nt.le.addl(0n, n))", "Cr.Sp.top(b, r)"]) + f"""
      Arr.BP.and.mk(U32.is_eq(Pk.M.byte(e, Pk.packr(e, all), n), U32.and(b, 255)), Rs.BA(e, Pk.packr(e, all), r), (%eb : {{U32.is_eq(Pk.M.byte(e, Pk.packr(e, all), n), _) == {T}}}; Nt.ueqr(Pk.M.byte(e, Pk.packr(e, all), n))),
        BAP.go(r, e, Lk.lapp(t, Con{{b, []}}), all, Equal.trans({LU}, all, Lk.lapp(t, Con{{b, r}}), Lk.lapp(Lk.lapp(t, Con{{b, []}}), r), ea, Lc.lapp.snoc(t, b, r)), hl))

# Exported
def BAP(+e: Nat, +os: {LU}, +hl: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}) -> {{Rs.BA(e, Pk.packr(e, os), os) == {T}}}:
  BAP.go(os, e, [], os, {{==}}, hl)

# the sizes the proofs do not unfold: a quarter of 32 KiB in words, 2^32
def SZ(+e: Nat, +P: Nat) -> Data:
  Sigma<&2, &2, Nat, n8 => Sigma<&2, &2, {EQN('Ob.dd(n8)', 'P')}, _ => Sigma<&2, &2, Nat, M => Sigma<&2, &2, {EQN('Arr.C4.Nat.up(32n, 1n)', 'M')}, _ => {LE('Lk.Bd(e)', 'M')}>>>>

# two windows of the same bytes, cut
def CUT2(+e: Nat, +h2: {LT('2n+e', '32n')}, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +n8: Nat, +hW: {EQN('Ob.dd(n8)', 'P')}, +M: Nat, +eM: {EQN('Arr.C4.Nat.up(32n, 1n)', 'M')}, +hMB: {LE('Lk.Bd(e)', 'M')}, +os: {LU}, +os1: {LU}, +hoP: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}, +hO: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}, +pos: U32, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +hl: {EQN('Pk.lenn(os)', 'Pk.lenn(os1)')}, +ht: {{Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}}, +e2: Nat) -> {{Pk.packr(e2, Wo.tk(P, os1)) == Pk.packr(e2, Wo.tk(P, os)) : Arr.D.BT}}:
  +y = Pk.packr(e, os)
  +hy = Pk.packr.perf(e, os)
  +s = (pos - Cn.hist() : U32)
  +hs = Equal.trans(Nat, Nat.add(U32.to_nat(s), P), Nat.add(Pk.lenn(os), 0n), Pk.lenn(os), Lc.SUBH(P, hP, pos, Pk.lenn(os), hp, False{{}}, hoP, M, eM), Rs.ad0(Pk.lenn(os)))
  +hO1 = Nt.le.rw(Pk.lenn(os1), Pk.lenn(os), Lk.Bd(e), Equal.sym(Nat, Pk.lenn(os), Pk.lenn(os1), hl), hO)
  +hb1 : {{Rs.BA(e, y, os1) == {T}}} = (%Equal.sym(Arr.D.BT, y, Pk.packr(e, os1), ht) : {{Rs.BA(e, _, os1) == {T}}}; BAP(e, os1, hO1))
  +h1P : {{Nat.is_lt(Pk.lenn(os1), P) == {F}}} = (%hl : {{Nat.is_lt(_, P) == {F}}}; hoP)
  +hs1 = Equal.trans(Nat, Nat.add(U32.to_nat(s), P), Pk.lenn(os), Pk.lenn(os1), hs, hl)
  +c0 = Lc.CUTL(e, h2, y, hy, M, Arr.AR.P2(30n), {{==}}, eM, hMB, os, BAP(e, os, hO), hO, P, n8, hW, hoP, s, hs, e2)
  +c1 = Lc.CUTL(e, h2, y, hy, M, Arr.AR.P2(30n), {{==}}, eM, hMB, os1, hb1, hO1, P, n8, hW, h1P, s, hs1, e2)
  Equal.trans(Arr.D.BT, Pk.packr(e2, Wo.tk(P, os1)), Pk.packr(e2, Lc.EXT(n8, y, s, [])), Pk.packr(e2, Wo.tk(P, os)), Equal.sym(Arr.D.BT, Pk.packr(e2, Lc.EXT(n8, y, s, [])), Pk.packr(e2, Wo.tk(P, os1)), c1), c0)

def CUT2.s(+e: Nat, +h2: {LT('2n+e', '32n')}, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +sz: SZ(e, P), +os: {LU}, +os1: {LU}, +hoP: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}, +hO: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}, +pos: U32, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +hl: {EQN('Pk.lenn(os)', 'Pk.lenn(os1)')}, +ht: {{Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}}, +e2: Nat) -> {{Pk.packr(e2, Wo.tk(P, os1)) == Pk.packr(e2, Wo.tk(P, os)) : Arr.D.BT}}:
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
def SZ.i(+e: Nat, +h2: {LT('2n+e', '32n')}, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}) -> SZ(e, P):
  (8192n, (Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(Cn.hist()), P, Lc.HW(), hP), (Arr.C4.Nat.up(32n, 1n), ({{==}}, Nt.lt.le1(Lk.Bd(e), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(e, h2))))))

# the history's size as the floor's cap (gmf's hQ), with no unary 32768
def HQ2(+P: Nat, +Q: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +hQ: {EQN('P', 'Q')}) -> {EQN('S.p2(15n)', 'Q')}:
  +hu = Equal.trans(Nat, U32.to_nat(Cn.hist()), Arr.AR.P2(15n), S.p2(15n), Equal.trans(Nat, U32.to_nat(Cn.hist()), U32.to_nat(Arr.AR.A.pow(15n)), Arr.AR.P2(15n), Equal.cong(U32, Nat, w => U32.to_nat(w), Cn.hist(), Arr.AR.A.pow(15n), {{==}}), Arr.AR.pow.val(15n, {{==}})), Hl.PP(15n))
  Equal.trans(Nat, S.p2(15n), P, Q, Equal.trans(Nat, S.p2(15n), U32.to_nat(Cn.hist()), P, Equal.sym(Nat, U32.to_nat(Cn.hist()), S.p2(15n), hu), hP), hQ)

def OW1(+os: {LU}, +pos: U32, +G: {LU}, +lim: U32, +Q: Nat, +h: R4.OW(os, pos, G, lim, Q)) -> {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}:
  match h:
    case (+a, +b):
      a

# the history and the window are one list
def HEQ(+P: Nat, +os: {LU}, +G: {LU}) -> {{Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)) == Lk.lapp(os, G) : {LU}}}:
  Equal.trans({LU}, Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp(Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), G), Lk.lapp(os, G),
    Equal.sym({LU}, Lk.lapp(Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), G), Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp.assoc(Wo.tk(P, os), Wo.dp(P, os), G)),
    Equal.cong({LU}, {LU}, l => Lk.lapp(l, G), Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), os, Wo.tk.dp(P, os)))

def OW2(+os: {LU}, +G: {LU}, +Q: Nat, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +hQ: {EQN('P', 'Q')}, +hoP: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}, +lim2: U32, +hL: {LE('P', 'U32.to_nat(lim2)')}) -> R4.OW(Wo.tk(P, os), Cn.hist(), G, lim2, Q):
  +l = Wo.tk.len(P, os, hoP)
  (Equal.trans(Nat, U32.to_nat(Cn.hist()), P, Pk.lenn(Wo.tk(P, os)), hP, Equal.sym(Nat, Pk.lenn(Wo.tk(P, os)), P, l)), (Nt.le.rw(Pk.lenn(Wo.tk(P, os)), P, U32.to_nat(lim2), l, hL), Wi.GOKF(Wo.tk(P, os), G, Q, TKQ(os, Q, P, hQ, hoP))))

def TKQ(+os: {LU}, +Q: Nat, +P: Nat, +hQ: {EQN('P', 'Q')}, +hoP: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}) -> {{Nat.is_lt(Pk.lenn(Wo.tk(P, os)), Q) == {F}}}:
  %hQ : {{Nat.is_lt(Pk.lenn(Wo.tk(P, os)), _) == {F}}}
  %Equal.sym(Nat, Pk.lenn(Wo.tk(P, os)), P, Wo.tk.len(P, os, hoP)) : {{Nat.is_lt(_, P) == {F}}}
  Pk.lt.irrefl(P)

# where the window's start stood, the caller's new from is the history's
def FR(+from: U32, +pos: U32, +from2: U32, +hf: {{Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == {T}}}, +e: {{from == pos : U32}}) -> {{from2 == Cn.hist() : U32}}:
  Nt.ueq(from2, Cn.hist(), (%Equal.trans(Bool, U32.is_eq(from, pos), U32.is_eq(pos, pos), True{{}}, Equal.cong(U32, Bool, z => U32.is_eq(z, pos), from, pos, e), Nt.ueqr(pos)) : {{Bool.or(Bool.not(_), U32.is_eq(from2, Cn.hist())) == {T}}}; hf))

""")
w("""# The invariant moved
# -------------------
""")
TOP = f"""+e: Nat, +h2: {LT('2n+e', '32n')}, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +sz: SZ(e, P), +os: {LU}, +hoP: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}, +hO: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}, +pos: U32, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +from: U32, +from2: U32, +hf: {{Bool.or(Bool.not(U32.is_eq(from, pos)), U32.is_eq(from2, Cn.hist())) == {T}}}, +e2: Nat, +lim: U32, +lim2: U32, +hL: {LE('P', 'U32.to_nat(lim2)')}, +Q: Nat, +hQ: {EQN('P', 'Q')}"""
TOPA = "e, h2, P, hP, sz, os, hoP, hO, pos, hp, from, from2, hf, e2, lim, lim2, hL, Q, hQ"
RST = f"+K: R4.Km, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +G: {LU}, +out: {LU}, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool"
RSTA = "K, d, z, I, N, n, G, out, m, br, ph, last"
A0 = "Arr.AR.toArr(Pk.packr(e, os))"
A2 = "Arr.AR.toArr(Pk.packr(e2, Wo.tk(P, os)))"
Z0 = f"Wn.Wz{{br, {A0}, pos, ph, last}}"
Z2 = f"Wn.Wz{{br, {A2}, Cn.hist(), ph, last}}"


def res(fact):
    return f"Sigma<&2, &2, {LU}, os1 => Sigma<&2, &2, {LU}, G2 => Sigma<&2, &2, {EQN('Pk.lenn(os)', 'Pk.lenn(os1)')}, _ => Sigma<&2, &2, {{Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}}, _ => Sigma<&2, &2, {{Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : {LU}}}, _ => {fact}>>>>>"


KIND = {
    "RM": ("+crc: U32, +cnt: U32, +eof: Bool, -st: Rr.Rs, +seen: U32", "crc, cnt, eof, st, seen", lambda zz, fr, e, lim, G: f"R4.RM(K, {zz}, crc, cnt, {fr}, eof, st, seen, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)"),
    "RT": ("+crc: U32, +cnt: U32", "crc, cnt", lambda zz, fr, e, lim, G: f"R4.RT(K, {zz}, crc, cnt, {fr}, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)"),
    "RH": ("+first: Bool", "first", lambda zz, fr, e, lim, G: f"R4.RH(K, {zz}, {fr}, first, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)"),
    "RS": ("+flg: U32, +hh: Rr.Hp, +crc: U32, +cnt: U32", "flg, hh, crc, cnt", lambda zz, fr, e, lim, G: f"R4.RS(K, {zz}, {fr}, flg, hh, crc, cnt, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)"),
}
for name, (ps, pa, ty) in KIND.items():
    fs = sigma(name)
    vs = []
    for i, (b, t) in enumerate(fs):
        vs.append({"os": "os1", "pos": "pos1"}.get(b, "q_" + b) if b else f"f{i}")
    ow = next(i for i, (b, t) in enumerate(fs) if t.startswith("OW("))
    L = [f"def MV.{name}({TOP}, {RST}, {ps}, h: {ty(Z0, 'from', 'e', 'lim', 'G')}) -> {res(ty(Z2, 'from2', 'e2', 'lim2', 'G2'))}:"]
    ind = "  "
    cur = "h"
    for i in range(len(fs) - 1):
        last = i == len(fs) - 2
        nx = vs[-1] if last else f"w{i}"
        L += [f"{ind}match {cur}:", f"{ind}  case (+{vs[i]}, +{nx}):"]
        ind += "    "
        cur = nx
    L.append(f"{ind}+ow1 = OW1(os1, pos1, G, lim, Q, {vs[ow]})")
    zi = next(i for i, (b, t) in enumerate(fs) if t.startswith("{zz =="))
    rhs = fs[zi][1][len("{zz == "):fs[zi][1].rindex(" : ")]
    ren = lambda t, m: re.sub(r"(?<![\w.])(" + "|".join(m) + r")\b(?!\()", lambda k: m[k.group(1)], t)
    mp = {b: ("q_" + b) for b, t in fs if b}
    mp.update({"os": "os1", "pos": "pos1"})
    r1 = ren(rhs, mp)
    r1 = r1 if not r1.startswith("Ws.wz") else r1
    L.append(f"{ind}+zp = Equal.cong(Wn.Wz, U32, x => wpos(x), {Z0}, {r1}, {vs[zi]})")
    L.append(f"{ind}+zt = Equal.trans(Arr.D.BT, Pk.packr(e, os), fromArr({A0}), Pk.packr(e, os1), Equal.sym(Arr.D.BT, fromArr({A0}), Pk.packr(e, os), FA(Pk.packr(e, os))), Equal.trans(Arr.D.BT, fromArr({A0}), fromArr(Arr.AR.toArr(Pk.packr(e, os1))), Pk.packr(e, os1), Equal.cong(Wn.Wz, Arr.D.BT, x => wtree(x), {Z0}, {r1}, {vs[zi]}), FA(Pk.packr(e, os1))))")
    L.append(f"{ind}+hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(pos), Pk.lenn(os1), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pos1), Pk.lenn(os1), Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pos1, zp), ow1))")
    L.append(f"{ind}+h1P : {{Nat.is_lt(Pk.lenn(os1), P) == {F}}} = (%hl : {{Nat.is_lt(_, P) == {F}}}; hoP)")
    L.append(f"{ind}+o2 = Wo.tk(P, os1)")
    L.append(f"{ind}+G2 = Lk.lapp(Wo.dp(P, os1), G)")
    L.append(f"{ind}+c2 = CUT2.s(e, h2, P, hP, sz, os, os1, hoP, hO, pos, hp, hl, zt, e2)")
    L.append(f"{ind}+eH = HEQ(P, os1, G)")
    nv = []
    for i, (b, t) in enumerate(fs):
        v = vs[i]
        if b == "os":
            v = "o2"
        elif b == "pos":
            v = "Cn.hist()"
        elif t.startswith("{zz =="):
            new = ren(rhs, dict(mp, os="o2", pos="Cn.hist()", e="e2"))
            v = f"(%c2 : {{Wn.Wz{{br, Arr.AR.toArr(_), Cn.hist(), ph, last}} == {new} : Wn.Wz}}; Equal.cong(Wn.Wz, Wn.Wz, x => swo(x, Arr.AR.toArr(Pk.packr(e2, o2)), Cn.hist()), {Z0}, {r1}, {vs[zi]}))"
        elif t.startswith("{from == pos"):
            v = f"FR(from, pos, from2, hf, Equal.trans(U32, from, pos1, pos, {vs[i]}, Equal.sym(U32, pos, pos1, zp)))"
        elif t.startswith("OW("):
            v = "OW2(os1, G2, Q, P, hP, hQ, h1P, lim2, hL)"
        elif t.startswith("Ws.INV("):
            a = ren(t, mp)
            assert a.startswith("Ws.INV(") and a.endswith(", q_s)")
            xb, z_, I_, N_, eof_, rest = a[len("Ws.INV("):-1].split(", ", 5)
            # the member's floor: at pos1, then at the cut window's end (DROPM)
            FL1, FL2 = "Rr.mem_floor(pos1, seen)", "Rr.mem_floor(Cn.hist(), seen)"
            assert a.startswith("Ws.INV(" + FL1 + ", ")
            IA = a[len("Ws.INV(" + FL1 + ", "):-1]
            HP2 = "Equal.trans(Nat, U32.to_nat(Cn.hist()), P, Pk.lenn(o2), hP, Equal.sym(Nat, Pk.lenn(o2), P, Wo.tk.len(P, os1, h1P)))"
            HQ2 = "HQ2(P, Q, hP, hQ)"
            HM2 = f"Mf.DROPM(Ws.smod(q_s), os1, o2, pos1, Cn.hist(), seen, Q, {HQ2}, ow1, {HP2}, TKQ(os1, Q, P, hQ, h1P), Mf.INV.m({FL1}, {IA}, {vs[i]}))"
            v = f"Gw.OSLX({FL1}, {FL2}, {IA}, {vs[i]}, P, Cn.hist(), {HP2}, TKQ(os1, Q, P, hQ, h1P), {HM2})"
            # OSLX takes F before G and os: INV's order is the same
        elif t.startswith("{Lk.lapp(os, G) =="):
            r = ren(t[len("{Lk.lapp(os, G) == "):t.rindex(" : ")], mp)
            v = f"Equal.trans({LU}, Lk.lapp(o2, G2), Lk.lapp(os1, G), {r}, eH, {vs[i]})"
        nv.append(v)
    L.append(f"{ind}(os1, (G2, (hl, (zt, (eH, ({', ('.join(nv[:-1])}, {nv[-1]}{')' * (len(nv) - 1)})))))")
    w("\n".join(L) + "\n")

RAF = lambda zz, fr, e, lim, G, at="at", st="st": f"R4.RA(K, {at}, {zz}, crc, cnt, {fr}, eof, {st}, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)"
CC = "+crc: U32, +cnt: U32"
STS = ["RGo", "RFull", "RIn", "RDone", "RBadCrc", "RBadSize", "RBadData"]


def bysts(nm, ps, pa, good, ty):
    L = [f"def {nm}(st: Rr.Rs, {TOP}, {RST}, {ps}, h: {ty(Z0, 'from', 'e', 'lim', 'G')}) -> {res(ty(Z2, 'from2', 'e2', 'lim2', 'G2'))}:", "  match st:"]
    for st in STS:
        L.append(f"    case Rr.{st}{{}}:")
        L.append("      " + (good if not st.startswith("RBad") else "(os, (Lk.lapp(Wo.dp(P, os), G), ({==}, ({==}, (HEQ(P, os, G), {==})))))"))
    w("\n".join(L) + "\n")


bysts("MV.RTS", CC, "crc, cnt", f"MV.RT({TOPA}, {RSTA}, crc, cnt, h)", lambda zz, fr, e, lim, G: f"R4.RTS(K, st, {zz}, crc, cnt, {fr}, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)")
bysts("MV.RSS", "+flg: U32, +hh: Rr.Hp, " + CC, "flg, hh, crc, cnt", f"MV.RS({TOPA}, {RSTA}, flg, hh, crc, cnt, h)", lambda zz, fr, e, lim, G: f"R4.RSS(K, st, {zz}, {fr}, flg, hh, crc, cnt, d, z, I, N, n, {e}, {lim}, Q, {G}, out, m)")
w(f"""def MV.A(at: Rr.At, {TOP}, {RST}, {CC}, +eof: Bool, st: Rr.Rs, h: {RAF(Z0, 'from', 'e', 'lim', 'G')}) -> {res(RAF(Z2, 'from2', 'e2', 'lim2', 'G2'))}:
  match at:
    case Rr.AMem{{+seen}}:
      MV.RM({TOPA}, {RSTA}, crc, cnt, eof, st, seen, h)
    case Rr.ATrl{{}}:
      MV.RTS(st, {TOPA}, {RSTA}, crc, cnt, h)
    case Rr.AHdr{{}}:
      MV.RH({TOPA}, {RSTA}, False{{}}, h)
    case Rr.AFirst{{}}:
      MV.RH({TOPA}, {RSTA}, True{{}}, h)
    case Rr.AScan{{+flg, +hp2}}:
      MV.RSS(st, {TOPA}, {RSTA}, flg, hp2, crc, cnt, h)
""")
RIF = lambda zz, fr, e, lim, G: f"R4.RI(K, Rr.Rd{{{zz}, crc, cnt, total, {fr}, at, eof2, st}}, d, z, I, N, n, eof, {e}, {lim}, Q, {G}, out, m)"
w(f"""def MV.I(+e: Nat, +P: Nat, +os: {LU}, +e2: Nat, +lim2: U32, +Q: Nat, +K: R4.Km, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +G: {LU}, +out: {LU}, +m: Nat, -br: D.Br, -ph: Wn.Ph, -last: Bool, {CC}, +total: U32, +from2: U32, -at: Rr.At, +eof: Bool, +eof2: Bool, -st: Rr.Rs,
    +e1: {{eof2 == eof : Bool}}, +e3: {{R4.sok(K, st, eof, N, lim2, {Z2}) == {T}}}, r: {res(RAF(Z2, 'from2', 'e2', 'lim2', 'G2'))}) -> {res(RIF(Z2, 'from2', 'e2', 'lim2', 'G2'))}:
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

""")
CALL = lambda st: f"MV.I(e, P, os, e2, lim2, Q, K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, from2, at, eof, eof2, {st}, e1, SOK(K, {st}, eof, N, lim, lim2, br, {A0}, pos, ph, last, {A2}, Cn.hist(), hn, e3), MV.A(at, {TOPA}, {RSTA}, crc, cnt, eof, {st}, h3))"
RSTB = RST.replace("-br", "br")
L = [f"def MV.S(st: Rr.Rs, {TOP}, {RSTB}, {CC}, +total: U32, at: Rr.At, +eof: Bool, +eof2: Bool, +hn: {{nfl(st) == {T}}}, +e1: {{eof2 == eof : Bool}}, +e3: {{R4.sok(K, st, eof, N, lim, {Z0}) == {T}}}, h3: {RAF(Z0, 'from', 'e', 'lim', 'G')}) -> {res(RIF(Z2, 'from2', 'e2', 'lim2', 'G2'))}:", "  match st:"]
for st in STS:
    L += [f"    case Rr.{st}{{}}:", "      " + CALL(f"Rr.{st}{{}}")]
w("\n".join(L) + "\n")
w(f"""# Exported: the reader's invariant, its window os cut to the last P = 32
# KiB, in an array of 2^e2 words under any limit of at least P: the bytes
# cut off go to the history (the window and the history together are as
# they were)
def MV({TOP}, {RSTB}, {CC}, +total: U32, at: Rr.At, +eof: Bool, +eof2: Bool, st: Rr.Rs, +hn: {{nfl(st) == {T}}}, h: {RIF(Z0, 'from', 'e', 'lim', 'G')}) -> {res(RIF(Z2, 'from2', 'e2', 'lim2', 'G2'))}:
  match h:
    case (+e1, +h1):
      match h1:
        case (+e3, +h3):
          MV.S(st, {TOPA}, {RSTA}, crc, cnt, total, at, eof, eof2, hn, e1, e3, h3)
""")
write(sys.argv[1] if len(sys.argv) > 1 else "lmove.bend")
