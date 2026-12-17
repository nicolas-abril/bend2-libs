# Writes lview.bend: the chain's reader from one view of the input to a later
# one. Run from its directory: python3 gen_lview.py OUT
import re
import sys

from genlib import F, LU, T, floor, sigma, w, write

N, U = "Nat", "U32"
LT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {T}}}"
NLT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {F}}}"
LE = lambda a, b: LT(a, "1n+" + b)
EQN = lambda a, b: f"{{{a} == {b} : Nat}}"
STS = ["RGo", "RFull", "RIn", "RDone", "RBadCrc", "RBadSize", "RBadData"]
w("""# The chain's reader from one view of the input to a later one (chain.bend's
# swap; give, unview and review only take a view's array out and put it
# back). The reader's invariant (gzip-frame's gs4, RI) holds in the view
# z[I + Sx, I + Sx + N2) when it held in z[I, I + N), if the new one starts
# at or before the reader's first unused byte and ends no earlier (SWR; SWAP
# for the program's swap): at any place and any status, a reader short of
# input going on. Written by gen_lview.py from gs4's RM, RT, RH and RS.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as Wn
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wfill.bend as Wf
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gse.bend as Ge
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gd4.bend as Gu
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/divmod.bend as DM
import ../chain.bend as Cn
import ../resw.bend as Rw

# Numbers
# -------
""")
w(f"""# P - S at most N2, from P <= N <= S + N2
def SUBV(Sx: Nat, P: Nat, +N2: Nat, +h: {NLT('Nat.add(Sx, N2)', 'P')}) -> {NLT('N2', 'Nat.sub(P, Sx)')}:
  match Sx P:
    case 0n 0n:
      h
    case 0n 1n+(+p):
      h
    case 1n+(+s) 0n:
      Nt.lt0(N2)
    case 1n+(+s) 1n+(+p):
      SUBV(s, p, N2, h)

def SUBL(a: Nat, b: Nat) -> {LE('Nat.sub(a, b)', 'a')}:
  match a b:
    case 0n 0n:
      {{==}}
    case 0n 1n+(+q):
      {{==}}
    case 1n+(+p) 0n:
      Nt.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      Nt.lt.le1(Nat.sub(p, q), 1n+p, SUBL(p, q))

# a measure's bound: j + (N2 - x) for j up to 3
def UPN(+j: Nat, +N2: Nat, +x: Nat) -> {LT('Nat.sub(N2, x)', '1n+Nat.add(j, N2)')}:
  Nt.lt.le2(Nat.sub(N2, x), 1n+N2, 1n+Nat.add(j, N2), SUBL(N2, x), Nt.le.addl(j, N2))

# q + S at most P: both are
def GES(+P: Nat, +q: Nat, +Sx: Nat, +h: {NLT('P', 'Nat.add(q, Sx)')}) -> {NLT('P', 'Sx')}:
  Gu.NLTT(P, Nat.add(q, Sx), Sx, h, Nt.le.nlt(Sx, Nat.add(q, Sx), Nt.le.addl(q, Sx)))

def GEQ(+P: Nat, +q: Nat, +Sx: Nat, +h: {NLT('P', 'Nat.add(q, Sx)')}) -> {NLT('P', 'q')}:
  Gu.NLTT(P, Nat.add(q, Sx), q, h, Nt.le.nlt(q, Nat.add(q, Sx), Nt.le.addr(q, Sx)))

# the same byte of the input
def EVV(+I: Nat, +P: Nat, +Sx: Nat, +h: {NLT('P', 'Sx')}) -> {EQN('Nat.add(Nat.add(I, Sx), Nat.sub(P, Sx))', 'Nat.add(I, P)')}:
  Equal.trans(Nat, Nat.add(Nat.add(I, Sx), Nat.sub(P, Sx)), Nat.add(I, Nat.add(Sx, Nat.sub(P, Sx))), Nat.add(I, P), Arr.C4.Nat.add_assoc(I, Sx, Nat.sub(P, Sx)), Equal.cong(Nat, Nat, v => Nat.add(I, v), Nat.add(Sx, Nat.sub(P, Sx)), P, DM.add_sub(Sx, P, h)))

# The input's end: a reader that may read on past its view's end (eof1) is
# in the last view, and stays in it
def EOK(+eof1: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat) -> Data:
  {{Bool.or(Bool.not(eof1), Bool.and(eof2, Nat.is_eq(Nat.add(Sx, N2), N))) == {T}}}

# the reader's bound in the new view
def BND(eof1: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat, +P: Nat, +he: EOK(eof1, eof2, N, Sx, N2), +hN: {NLT('Nat.add(Sx, N2)', 'N')}, +hP: {{Bool.and(Bool.not(eof1), Nat.is_lt(N, P)) == {F}}}) -> {{Bool.and(Bool.not(eof2), Nat.is_lt(N2, Nat.sub(P, Sx))) == {F}}}:
  match eof1:
    case False{{}}:
      Wf.PF(eof2, N2, Nat.sub(P, Sx), SUBV(Sx, P, N2, Gu.NLTT(Nat.add(Sx, N2), N, P, hN, hP)))
    case True{{}}:
      +e : {{eof2 == {T}}} = Arr.BP.and.l(eof2, Nat.is_eq(Nat.add(Sx, N2), N), he)
      %Equal.sym(Bool, eof2, True{{}}, e) : {{Bool.and(Bool.not(_), Nat.is_lt(N2, Nat.sub(P, Sx))) == {F}}}
      {{==}}

# INV at any end of input and view the reader is in
# -------------------------------------------------

def INVE(+xb: Nat, +z: {LU}, +I: Nat, +N: Nat, +eof: Bool, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: {LU}, +G: {LU}, +os: {LU}, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(xb, z, I, N, eof, T, Q, F, G, os, pos, s), +h: {{Bool.and(Bool.not(eof2), Nat.is_lt(N2, Hb.rP(Ws.srd(s)))) == {F}}}) -> Ws.INV(xb, z, I, N2, eof2, T, Q, F, G, os, pos, s):
  match hI:
    case (+g, +q):
      match g:
        case (+g1, +g2):
          match g2:
            case (+g3, +g4):
              ((g1, (h, g4)), q)

# INV moved to the new view
def INVV(+xb: Nat, +z: {LU}, +I: Nat, +N: Nat, +eof: Bool, +Sx: Nat, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: {LU}, +G: {LU}, +os: {LU}, +pos: U32, +sw: U32, +hs: {EQN('U32.to_nat(sw)', 'Sx')}, +s: Ws.Sp, +hI: Ws.INV(xb, z, I, N, eof, T, Q, F, G, os, pos, s), +he: EOK(eof, eof2, N, Sx, N2), +hN: {NLT('Nat.add(Sx, N2)', 'N')}, +hP: {NLT('Hb.rP(Ws.srd(s))', 'Sx')}) -> Ws.INV(xb, z, Nat.add(I, Sx), N2, eof2, T, Q, F, G, os, pos, Wf.ssh(s, sw, Sx)):
  +P = Hb.rP(Ws.srd(s))
  +X = Nat.sub(P, Sx)
  +hri = Ws.INV.R(xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI)
  +hb = Ws.INV.P(xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI)
  +i1 = INVE(xb, z, I, N, eof, P, False{{}}, T, Q, F, G, os, pos, s, hI, Pk.lt.irrefl(P))
  +i2 = Gu.INV.FX(xb, z, I, P, Nat.add(I, Sx), X, False{{}}, T, Q, F, G, os, pos, sw, Sx, s, i1, Wf.USUB(Hb.rpos(Ws.srd(s)), sw, P, Sx, Hb.ri.P(Ws.srd(s), hri), hs, hP), Pk.lt.irrefl(X), EVV(I, P, Sx, hP))
  INVE(xb, z, Nat.add(I, Sx), X, False{{}}, N2, eof2, T, Q, F, G, os, pos, Wf.ssh(s, sw, Sx), i2,
    (%Equal.sym(Hb.RS, Ws.srd(Wf.ssh(s, sw, Sx)), Wf.rsh(Ws.srd(s), sw, Sx), Wf.SRD(s, sw, Sx)) : {{Bool.and(Bool.not(eof2), Nat.is_lt(N2, Hb.rP(_))) == {F}}}; BND(eof, eof2, N, Sx, N2, P, he, hN, hb)))

# The reader set on the new view
# ------------------------------

# the state after a swap: short of input (RIn) is live again
def swst(st: Rr.Rs) -> Rr.Rs:
  match st:
    case Rr.RIn{{}}:
      Rr.RGo{{}}
    case r:
      r

def swb(zz: Wn.Wz, A: Array<U32>, +n2: U32, +sw: U32) -> Wn.Wz:
  match zz:
    case Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}:
      Wn.Wz{{D.Br{{A, (bp - sw : U32), n2, buf, bc}}, o, pos, ph, last}}

def swz(st: Rr.Rs, zz: Wn.Wz, A: Array<U32>, +n2: U32, +sw: U32) -> Wn.Wz:
  match st:
    case Rr.RIn{{}}:
      Wn.resume(swb(zz, A, n2, sw))
    case r:
      swb(zz, A, n2, sw)

def zbp(zz: Wn.Wz) -> U32:
  match zz:
    case Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}:
      bp

def zbc(zz: Wn.Wz) -> U32:
  match zz:
    case Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}:
      bc

# a snapshot's stop after a swap
def swk(k: Ws.Sk) -> Ws.Sk:
  match k:
    case Ws.KI{{}}:
      Ws.KL{{}}
    case r:
      r

def SWK(+k: Ws.Sk, +d: Nat, +rs: {LU}, +n: U32, +e: Nat, +os: {LU}, +pos: U32, +s: Ws.Sp, +d2: Nat, +rs2: {LU}, +n2: U32, +sw: U32, +Sx: Nat) -> {{swz(R4.ks(k), Ws.wz(d, rs, n, e, os, pos, s, k), Arr.AR.toArr(Pk.packr(d2, rs2)), n2, sw) == Ws.wz(d2, rs2, n2, e, os, pos, Wf.ssh(s, sw, Sx), swk(k)) : Wn.Wz}}:
""" + "  match k s:\n" + "".join(f"    case Ws.{k}{{}} Ws.{c}:\n      {{==}}\n" for k in ["KL", "KF", "KI"] for c in ["SH{+r, +o, +fs, +ps, +last}", "SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}", "SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}", "SE{+r, +o, +ps}"]) + f"""
def KSW(k: Ws.Sk) -> {{R4.ks(swk(k)) == swst(R4.ks(k)) : Rr.Rs}}:
  match k:
    case Ws.KL{{}}:
      {{==}}
    case Ws.KF{{}}:
      {{==}}
    case Ws.KI{{}}:
      {{==}}

def SWB(st: Rr.Rs, -A: Array<U32>, +p: U32, +n: U32, -O: Array<U32>, +pos: U32, -A2: Array<U32>, +n2: U32, +sw: U32) -> {{swz(st, Rr.at_byte(A, p, n, O, pos), A2, n2, sw) == Rr.at_byte(A2, (p - sw : U32), n2, O, pos) : Wn.Wz}}:
  match st:
""" + "".join(f"    case Rr.{s}{{}}:\n      {{==}}\n" for s in STS))

# the trailer's byte stays in the view
w(f"""def HBS(+z: {LU}, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, +B: Nat, +Q: Nat, +F: {LU}, +G: {LU}, +os: {LU}, +pos: U32, +s: Ws.Sp, +Sx: Nat,
    +inv: Ws.INV(8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, F, G, os, pos, s), +hT: {NLT('S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z))', '128n')}, +hBz: {NLT('Pk.lenn(z)', 'B')}, +hq: {NLT('Hb.rP(Ws.srd(s))', 'Nat.add(C2.halfk(3n, Hb.rC(Ws.srd(s))), Sx)')}) -> {NLT('B', 'Nat.add(I, Sx)')}:
  +A = List.drop(&2, U32, z, B)
  +TT = Gb.TM(pad, A, z)
  +P = Hb.rP(Ws.srd(s))
  +q = C2.halfk(3n, Hb.rC(Ws.srd(s)))
  +hri = Ws.INV.R(8n, z, I, N, eof, TT, Q, F, os, G, pos, s, inv)
  +hab = Ge.UAB(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, P), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), Wm.menc(Ws.smod(s)), TT, Ws.INV.V(8n, z, I, N, eof, TT, Q, F, os, G, pos, s, inv), hT, Hb.ri.c33(Ws.srd(s), hri),
    B, Nat.add(Pk.lenn(A), 8n), S.blen(pad), Gr.EB(z, B, A, {{==}}, hBz), Gr.TL(pad, A, z))
  Gu.BI2(I, P, q, B, Sx, GEQ(P, q, Sx, hq), hab, Gu.SUBGE(P, q, Sx, hq))

# the caller's numbers as the snapshot's
def UQ(+bp: U32, +bc: U32, +r: Hb.RS, +hr: {{Hb.rinv(r) == {T}}}, +e1: {{bp == Hb.rpos(r) : U32}}, +e2: {{bc == Hb.rcnt(r) : U32}}, +Sx: Nat, +h: {NLT('U32.to_nat(bp)', 'Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)')}) -> {NLT('Hb.rP(r)', 'Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)')}:
  %Equal.trans(Nat, U32.to_nat(bp), U32.to_nat(Hb.rpos(r)), Hb.rP(r), Equal.cong(U32, Nat, x => U32.to_nat(x), bp, Hb.rpos(r), e1), Hb.ri.P(r, hr)) : {NLT('_', 'Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)')}
  %Equal.trans(Nat, U32.to_nat(bc), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Equal.cong(U32, Nat, x => U32.to_nat(x), bc, Hb.rcnt(r), e2), Hb.ri.C(r, hr)) : {NLT('U32.to_nat(bp)', 'Nat.add(C2.halfk(3n, _), Sx)')}
  h

# at a byte: no bits kept
def UQB(+bp: U32, +bc: U32, +p: U32, +P: Nat, +hp: {EQN('U32.to_nat(p)', 'P')}, +e1: {{bp == p : U32}}, +e2: {{bc == 0 : U32}}, +Sx: Nat, +h: {NLT('U32.to_nat(bp)', 'Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)')}) -> {NLT('P', 'Sx')}:
  %Equal.trans(Nat, U32.to_nat(bp), U32.to_nat(p), P, Equal.cong(U32, Nat, x => U32.to_nat(x), bp, p, e1), hp) : {NLT('_', 'Sx')}
  %e2 : {NLT('U32.to_nat(bp)', 'Nat.add(C2.halfk(3n, U32.to_nat(_)), Sx)')}
  h

# The invariant moved
# -------------------
""")
Z0 = "Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}"
AA = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)))"
NEW = f"+Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {EQN('U32.to_nat(sw)', 'Sx')}, +hN: {NLT('Nat.add(Sx, N2)', 'N')}, +bp: U32, +bc: U32, +hq: {NLT('U32.to_nat(bp)', 'Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)')}"
NEWA = "Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq"
OLD = f"+K: R4.Km, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: {LU}, +out: {LU}, +m: Nat, +from: U32"
OLDA = "K, d, z, I, N, n, e, lim, Q, G, out, m, from"
ST = f"+buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool"
STA = "buf, o, pos, ph, last"
G0 = "d, z, I, N, n, e, lim, Q, G, out, m"
G2 = "d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2"
ZN = lambda st: f"swz({st}, {Z0}, {AA}, n2, sw)"
res = lambda f: f"Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {LT('m2', '4n+N2')}, _ => {f}>>"
# the member data's invariant is at its floor
FLQ = "Rr.mem_floor(q_pos, seen)"
KIND = {
    "RM": ("+crc: U32, +cnt: U32, +eof: Bool, +eof2: Bool, +he: EOK(eof, eof2, N, Sx, N2), +seen: U32", "crc, cnt, eof, eof2, he, seen", lambda zz, st, g, eof: f"R4.RM(K, {zz}, crc, cnt, from, {eof}, {st}, seen, {g})"),
    "RT": ("+crc: U32, +cnt: U32", "crc, cnt", lambda zz, st, g, eof: f"R4.RT(K, {zz}, crc, cnt, from, {g})"),
    "RH": ("+first: Bool", "first", lambda zz, st, g, eof: f"R4.RH(K, {zz}, from, first, {g})"),
    "RS": ("+flg: U32, +hh: Rr.Hp, +crc: U32, +cnt: U32", "flg, hh, crc, cnt", lambda zz, st, g, eof: f"R4.RS(K, {zz}, from, flg, hh, crc, cnt, {g})"),
}
BUMP = {"RM": ("Nat.add(1n, Nat.sub(N2, Nat.sub(q_B, Nat.add(I, Sx))))", "UPN(2n, N2, Nat.sub(q_B, Nat.add(I, Sx)))"), "RT": ("Nat.sub(N2, Nat.sub(q_P, Sx))", "UPN(3n, N2, Nat.sub(q_P, Sx))"), "RH": ("Nat.add(3n, Nat.sub(N2, Nat.sub(q_P, Sx)))", "UPN(0n, N2, Nat.sub(q_P, Sx))"), "RS": ("Nat.add(2n, Nat.sub(N2, Nat.sub(q_P, Sx)))", "UPN(1n, N2, Nat.sub(q_P, Sx))")}
for name, (ps, pa, ty) in KIND.items():
    fs = sigma(name)
    mp = {b: "q_" + b for b, t in fs if b}
    vs = [mp[b] if b else f"f{i}" for i, (b, t) in enumerate(fs)]
    ren = lambda t: re.sub(r"(?<![\w.])(" + "|".join(mp) + r")\b(?!\()", lambda k: mp[k.group(1)], t)
    at = lambda pre: next(i for i, (b, t) in enumerate(fs) if t.startswith(pre))
    L = [f"def SW.{name}({'' if name == 'RM' else 'st: Rr.Rs, '}{OLD}, {NEW}, {ST}, {ps}{', -st: Rr.Rs' if name == 'RM' else ''}, h: {ty(Z0, 'st', G0, 'eof')}) -> {res(ty(ZN('st'), 'swst(st)', G2, 'eof2'))}:"]
    ind, cur = "  ", "h"
    for i in range(len(fs) - 1):
        nx = vs[-1] if i == len(fs) - 2 else f"w{i}"
        L += [f"{ind}match {cur}:", f"{ind}  case (+{vs[i]}, +{nx}):"]
        ind += "    "
        cur = nx
    zi = at("{zz ==")
    rhs = ren(fs[zi][1][len("{zz == "):fs[zi][1].rindex(" : ")])
    e1 = lambda p, b: f"Equal.cong(Wn.Wz, U32, x => {p}(x), {Z0}, {b}, {vs[zi]})"
    L.append(f"{ind}+eb = {e1('zbp', rhs)}")
    L.append(f"{ind}+ec = {e1('zbc', rhs)}")
    cz = f"Equal.cong(Wn.Wz, Wn.Wz, x => swz(STX, x, {AA}, n2, sw), {Z0}, {rhs}, {vs[zi]})"
    if name == "RM":
        ii = at("Ws.INV(")
        a = ren(fs[ii][1])[len("Ws.INV("):-1].split(", ")
        TT, FF = "Gb.TM(q_pad, List.drop(&2, U32, z, q_B), z)", "St.onto(q_o, St.onto(q_done, []))"
        assert fs[ii][1] == "Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s)"
        iv = vs[ii]
        L.append(f"{ind}+hri = Ws.INV.R({FLQ}, 8n, z, I, N, eof, {TT}, Q, {FF}, q_os, G, q_pos, q_s, {iv})")
        L.append(f"{ind}+hu = UQ(bp, bc, Ws.srd(q_s), hri, eb, ec, Sx, hq)")
        L.append(f"{ind}+hP = GES(Hb.rP(Ws.srd(q_s)), C2.halfk(3n, Hb.rC(Ws.srd(q_s))), Sx, hu)")
    else:
        L.append(f"{ind}+hP = UQB(bp, bc, q_p, q_P, {vs[at('{U32.to_nat(p) == P')]}, eb, ec, Sx, hq)")
    nv = []
    for i, (b, t) in enumerate(fs):
        v = vs[i]
        if b == "s":
            v = "Wf.ssh(q_s, sw, Sx)"
        elif b == "k":
            v = "swk(q_k)"
        elif b == "P":
            v = "Nat.sub(q_P, Sx)"
        elif b == "p":
            v = "(q_p - sw : U32)"
        elif i == zi and name == "RM":
            ks = vs[at("{ks(k) == st")]
            w2 = f"Ws.wz(d2, Wp.win(z, Nat.add(I, Sx), N2), n2, e, q_os, q_pos, Wf.ssh(q_s, sw, Sx), swk(q_k))"
            v = f"(%{ks} : {{swz(_, {Z0}, {AA}, n2, sw) == {w2} : Wn.Wz}}; Equal.trans(Wn.Wz, swz(R4.ks(q_k), {Z0}, {AA}, n2, sw), swz(R4.ks(q_k), {rhs}, {AA}, n2, sw), {w2}, {cz.replace('STX', 'R4.ks(q_k)')}, SWK(q_k, d, Wp.win(z, I, N), n, e, q_os, q_pos, q_s, d2, Wp.win(z, Nat.add(I, Sx), N2), n2, sw, Sx)))"
        elif i == zi:
            w2 = f"Rr.at_byte(H2.AZ(d2, Gj.ZW(z, Nat.add(I, Sx), N2)), (q_p - sw : U32), n2, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos)"
            v = f"Equal.trans(Wn.Wz, {ZN('st')}, swz(st, {rhs}, {AA}, n2, sw), {w2}, {cz.replace('STX', 'st')}, SWB(st, H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos, {AA}, n2, sw))"
        elif t.startswith("{ks(k) == st"):
            v = f"(%{v} : {{R4.ks(swk(q_k)) == swst(_) : Rr.Rs}}; KSW(q_k))"
        elif t.startswith("Ws.INV("):
            v = f"INVV({FLQ}, 8n, z, I, N, eof, Sx, N2, eof2, {TT}, Q, {FF}, G, q_os, q_pos, sw, hs, q_s, {v}, he, hN, hP)"
        elif t.startswith("{Nat.is_lt(B, I)"):
            v = f"HBS({FLQ}, z, I, N, eof, q_pad, q_B, Q, {FF}, G, q_os, q_pos, q_s, Sx, {iv}, {vs[at('{Nat.is_lt(S.blen(Gb.TM')]}, {vs[at('{Nat.is_lt(Pk.lenn(z), B)')]}, hu)"
        elif t.startswith("{U32.to_nat(p) == P"):
            v = f"Wf.USUB(q_p, sw, q_P, Sx, {v}, hs, hP)"
        elif t.startswith("{Nat.is_lt(N, P)"):
            v = f"SUBV(Sx, q_P, N2, Gu.NLTT(Nat.add(Sx, N2), N, q_P, hN, {v}))"
        elif "Nat.add(I, P)" in t:
            r = re.sub(r"(?<![\w.])(tc|ts)\(", r"R4.\1(", ren(t[t.index(" == ") + 4:t.rindex(" : ")]))
            v = f"Equal.trans({LU}, List.drop(&2, U32, z, Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx))), List.drop(&2, U32, z, Nat.add(I, q_P)), {r}, Equal.cong(Nat, {LU}, x => List.drop(&2, U32, z, x), Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx)), Nat.add(I, q_P), EVV(I, q_P, Sx, hP)), {v})"
        elif t.startswith("{m =="):
            v = "{==}"
        nv.append(v)
    L.append(f"{ind}({BUMP[name][0]}, ({BUMP[name][1]}, ({', ('.join(nv[:-1])}, {nv[-1]}{')' * (len(nv) - 1)}))")
    w("\n".join(L) + "\n")


def bysts(nm, ps, good, ty):
    L = [f"def {nm}(st: Rr.Rs, {OLD}, {NEW}, {ST}, {ps}, h: {ty(Z0, 'st', G0)}) -> {res(ty(ZN('st'), 'swst(st)', G2))}:", "  match st:"]
    for st in STS:
        L.append(f"    case Rr.{st}{{}}:")
        L.append("      " + (good(f"Rr.{st}{{}}") if not st.startswith("RBad") else "(0n, ({==}, {==}))"))
    w("\n".join(L) + "\n")


CC = "+crc: U32, +cnt: U32"
ALL = f"{OLDA}, {NEWA}, {STA}"
bysts("SW.RTS", CC, lambda st: f"SW.RT({st}, {ALL}, crc, cnt, h)", lambda zz, st, g: f"R4.RTS(K, {st}, {zz}, crc, cnt, from, {g})")
bysts("SW.RSS", "+flg: U32, +hh: Rr.Hp, " + CC, lambda st: f"SW.RS({st}, {ALL}, flg, hh, crc, cnt, h)", lambda zz, st, g: f"R4.RSS(K, {st}, {zz}, from, flg, hh, crc, cnt, {g})")
RAF = lambda zz, st, g, eof: f"R4.RA(K, at, {zz}, crc, cnt, from, {eof}, {st}, {g})"
EO = "+eof: Bool, +eof2: Bool, +he: EOK(eof, eof2, N, Sx, N2)"
w(f"""def SW.A(at: Rr.At, st: Rr.Rs, {OLD}, {NEW}, {ST}, {CC}, {EO}, h: {RAF(Z0, 'st', G0, 'eof')}) -> {res(RAF(ZN('st'), 'swst(st)', G2, 'eof2'))}:
  match at:
    case Rr.AMem{{+seen}}:
      SW.RM({ALL}, crc, cnt, eof, eof2, he, seen, st, h)
    case Rr.ATrl{{}}:
      SW.RTS(st, {ALL}, crc, cnt, h)
    case Rr.AHdr{{}}:
      SW.RH(st, {ALL}, False{{}}, h)
    case Rr.AFirst{{}}:
      SW.RH(st, {ALL}, True{{}}, h)
    case Rr.AScan{{+flg, +hp2}}:
      SW.RSS(st, {ALL}, flg, hp2, crc, cnt, h)

# the end of the input reached in the old view is so in the new one
def SOKD(eof: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat, +bp: U32, +sw: U32, +hs: {EQN('U32.to_nat(sw)', 'Sx')}, +hS: {NLT('U32.to_nat(bp)', 'Sx')}, +he: EOK(eof, eof2, N, Sx, N2), +h: {{Bool.and(eof, Nat.is_eq(U32.to_nat(bp), N)) == {T}}}) -> {{Bool.and(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2)) == {T}}}:
  match eof:
    case False{{}}:
      Arr.C1.Bool.clash.ft({{Bool.and(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2)) == {T}}}, h)
    case True{{}}:
      +e2 = Pk.eq.true(Nat.add(Sx, N2), N, Arr.BP.and.r(eof2, Nat.is_eq(Nat.add(Sx, N2), N), he))
      +e3 = Pk.eq.true(U32.to_nat(bp), N, h)
      +e4 = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), N2, Wf.USUB(bp, sw, U32.to_nat(bp), Sx, {{==}}, hs, hS),
        Equal.trans(Nat, Nat.sub(U32.to_nat(bp), Sx), Nat.sub(Nat.add(Sx, N2), Sx), N2, Equal.cong(Nat, Nat, x => Nat.sub(x, Sx), U32.to_nat(bp), Nat.add(Sx, N2), Equal.trans(Nat, U32.to_nat(bp), N, Nat.add(Sx, N2), e3, Equal.sym(Nat, Nat.add(Sx, N2), N, e2))), Arr.V.Sub.add(Sx, N2)))
      Arr.BP.and.mk(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2), Arr.BP.and.l(eof2, Nat.is_eq(Nat.add(Sx, N2), N), he), Hb.eqb(U32.to_nat((bp - sw : U32)), N2, e4))

def SOKV(+K: R4.Km, st: Rr.Rs, +eof: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat, +lim: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, -A: Array<U32>, +n2: U32, +sw: U32, +hs: {EQN('U32.to_nat(sw)', 'Sx')}, +hS: {NLT('U32.to_nat(bp)', 'Sx')}, +he: EOK(eof, eof2, N, Sx, N2), +h: {{R4.sok(K, st, eof, N, lim, Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}) == {T}}}) -> {{R4.sok(K, swst(st), eof2, N2, lim, swz(st, Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}, A, n2, sw)) == {T}}}:
  match st:
    case Rr.RGo{{}}:
      {{==}}
    case Rr.RFull{{}}:
      h
    case Rr.RIn{{}}:
      {{==}}
    case Rr.RDone{{}}:
      Arr.BP.and.mk(R4.isok(K), Bool.and(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2)), Arr.BP.and.l(R4.isok(K), Bool.and(eof, Nat.is_eq(U32.to_nat(bp), N)), h), SOKD(eof, eof2, N, Sx, N2, bp, sw, hs, hS, he, Arr.BP.and.r(R4.isok(K), Bool.and(eof, Nat.is_eq(U32.to_nat(bp), N)), h)))
    case Rr.RBadCrc{{}}:
      h
    case Rr.RBadSize{{}}:
      h
    case Rr.RBadData{{}}:
      h
""")
RIF = lambda zz, st, g, eof, eofp: f"R4.RI(K, Rr.Rd{{{zz}, crc, cnt, total, from, at, {eof}, {st}}}, {g.split(', e, ')[0]}, {eofp}, e, {g.split(', e, ')[1]})"
w(f"""def SWR.i(+N2: Nat, +Sx: Nat, +K: R4.Km, +d2: Nat, +z: {LU}, +I: Nat, +n2: U32, +e: Nat, +lim: U32, +Q: Nat, +G: {LU}, +out: {LU}, +from: U32, -zz: Wn.Wz, {CC}, +total: U32, -at: Rr.At, +eof2: Bool, -st: Rr.Rs, +hk: {{R4.sok(K, st, eof2, N2, lim, zz) == {T}}}, r: {res(RAF('zz', 'st', G2, 'eof2'))}) -> {res(RIF('zz', 'st', G2, 'eof2', 'eof2'))}:
  match r:
    case (+m2, +r1):
      match r1:
        case (+r2, +r3):
          (m2, (r2, ({{==}}, (hk, r3))))
""")


def rdn(st):
    z = f"swz({st}, {Z0}, {AA}, n2, sw)"
    return z


L = [f"def SWR.s(st: Rr.Rs, at: Rr.At, {OLD}, {NEW}, {ST}, {CC}, +total: U32, {EO}, +hk: {{R4.sok(K, st, eof, N, lim, {Z0}) == {T}}}, h: {RAF(Z0, 'st', G0, 'eof')}) -> {res(RIF(ZN('st'), 'swst(st)', G2, 'eof2', 'eof2'))}:", "  match st:"]
for st in STS:
    s = f"Rr.{st}{{}}"
    L += [f"    case {s}:", f"      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, {ZN(s)}, crc, cnt, total, at, eof2, swst({s}), SOKV(K, {s}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, {AA}, n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, {s}, {ALL}, crc, cnt, eof, eof2, he, h))"]
w("\n".join(L) + "\n")
w(f"""# Exported: the reader's invariant in the new view (the bound on its
# measure m2 is of the new view alone)
def SWR(st: Rr.Rs, at: Rr.At, {OLD}, {NEW}, {ST}, {CC}, +total: U32, {EO}, +eofr: Bool, h: {RIF(Z0, 'st', G0, 'eofr', 'eof')}) -> {res(RIF(ZN('st'), 'swst(st)', G2, 'eof2', 'eof2'))}:
  match h:
    case (+h1, +h2):
      match h2:
        case (+h3, +h4):
          SWR.s(st, at, {ALL}, crc, cnt, total, eof, eof2, he, h3, h4)

# Exported: swap is that reader (whatever array the old view's place holds)
def SWAP(st: Rr.Rs, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, {CC}, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, +em: U32, -oc: List<&1, Cn.Oc>, -A: Array<U32>, +n2: U32, +sw: U32, -eof2: Bool) -> {{Cn.swap(Cn.Ch{{Rr.Rd{{Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}, crc, cnt, total, from, at, eofr, st}}, em, oc}}, A, n2, sw, eof2) == Cn.Ch{{Rr.Rd{{swz(st, Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}, A, n2, sw), crc, cnt, total, from, at, eof2, swst(st)}}, em, oc}} : Cn.Ch}}:
  match st:
""" + "".join(f"    case Rr.{s}{{}}:\n      {{==}}\n" for s in STS) + f"""
# Exported: give takes the view's array out, no more
def GIVE(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, {CC}, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, Cn.Oc>) -> {{Cn.give(Cn.Ch{{Rr.Rd{{Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}, crc, cnt, total, from, at, eofr, st}}, em, oc}}) == (Cn.Ch{{Rr.Rd{{Wn.Wz{{D.Br{{Array.new(U32, 0n, 0), bp, n, buf, bc}}, o, pos, ph, last}}, crc, cnt, total, from, at, eofr, st}}, em, oc}}, a) : Cn.Ch & Array<U32>}}:
  {{==}}

# a region's reader without its view, and with one
def bare(x: Wn.Wz) -> Wn.Wz:
  Cn.review(x, Array.new(U32, 0n, 0))

# Exported: a region's view taken out of its reader (unview), and put back
def UNVIEW(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, -cs: List<&1, Cn.Ck>, -ms: List<&2, Cn.Mk>) -> {{Cn.unview(Cn.Ge{{Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}, cs, ms}}) == (a, Cn.Xs{{bare(Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}), Rw.blank(), cs, ms}}) : Array<U32> & Cn.Xs}}:
  {{==}}

def REVIEW(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool) -> {{Cn.review(bare(Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}}), a) == Wn.Wz{{D.Br{{a, bp, n, buf, bc}}, o, pos, ph, last}} : Wn.Wz}}:
  {{==}}
""")
write(sys.argv[1] if len(sys.argv) > 1 else "lview.bend", floor)
