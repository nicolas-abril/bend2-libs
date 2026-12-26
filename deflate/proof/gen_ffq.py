# python3 gen_ffq.py > ffq.bend
# Liveness (S6, source_ends; xgs 21): ffs's CP / DP (the checked step on any
# bits) with progress, as ffp does for ffz's step.
G = "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}"
GA = "d, hd, dE, hdE, rs, hl, n, hn, E, hEd"
T1 = "+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}"
T2 = "+dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}"
T1A = "dl1, Lt1, l1, nU1, Q, hQ, ht1"
T2A = "dl2, Lt2, l2, nU2, ht2"
H1 = "Hb.RHF(Lt1, l1, nU1, False{})"
H2 = "Hb.RHF(Lt2, l2, nU2, True{})"
LB = "List<&2, Bool>"
def VW(r): return f"Hb.rview(rs, E, {r})"
def BL(x): return f"S.blen({x})"
def isT(x): return "{" + x + " == True{} : Bool}"
def isF(x): return "{" + x + " == False{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"
def SI(L0, K, out, pos, lit, dst, last, x): return f"SRI<d, rs, n, E, {L0}, {K}, {out}, {pos}, {lit}, {dst}, {last}, {x}>"
def SQ(L0, K, out, pos, lit, dst, last, x): return f"SRQ<d, rs, n, E, {L0}, {K}, {out}, {pos}, {lit}, {dst}, {last}, {x}>"
SRP = "-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -L0: Nat, -K: Nat, -out0: Array<U32>, -pos0: U32, -lit: D.Huf, -dst: D.Huf, -last: Bool"
SRPU = SRP.replace("-L0: Nat, -K: Nat, ", "").replace("-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat", "+d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat")
OKE = eq("x", "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}", "D.Cd")
HK = "+k: U32, +hk: " + isT("Nat.is_lt(U32.to_nat(k), 767n)") + ", +hp: " + eq("pos", "(pos0 + k : U32)", "U32")
BASE = "r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +c: Nat, +hi: " + isT("Hb.rinv(r)") + ", +hc: " + isT("Nat.is_lt(c, 1n+K)") + ", +hL: " + eq(f"Nat.add(c, {BL(VW('r'))})", "L0", "Nat")
LEN = lambda A, y, j: f"(U32.and({A}, 511) + U32.and({y}, U32.sub(U32.shln(1, U32.to_nat(U32.and({j}, 7))), 1)) : U32)"
o = []
P = o.append
P('''# Liveness (S6, source_ends; xgs 21): ffs's CP / DP (the checked step on
# any bits) with progress, as ffp's FZP is ffz's FZ1's. code_stepc and
# dist_symc(huf_rdec(..)) end bad, or with a plain reader c bits on and pos
# moved by k < 767 (a literal 1, the end of block 0, a copy its length);
# c <= 48: a code (<= 15), a length's extra bits (<= 5, lvx's RL), a
# distance code and its extra bits (<= 28);
# c >= 1 since a symbol's code has a length (hblock's live: not 0).
# python3 gen_ffq.py > ffq.bend
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./hft.bend as Ft
import ./sv5.bend as V5
import ./sv6.bend as V6
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./ffs.bend as Ffs
import ./lvx.bend as Lx
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../deflate.bend as D

# Results
# -------
# ffs's SR with pos0 + k the new pos (SRI), and c >= 1 (SRQ)
type SRI<''' + SRP + ''', -x: D.Cd> is Type:
  IBad{-br: D.Br, out: Array<U32>, he: ''' + eq("x", "D.bad(br, out, pos0, lit, dst, last)", "D.Cd") + '''}
  IOk{''' + BASE + ", " + HK + ", he: " + OKE + '''}

type SRQ<''' + SRP + ''', -x: D.Cd> is Type:
  QBad{-br: D.Br, out: Array<U32>, he: ''' + eq("x", "D.bad(br, out, pos0, lit, dst, last)", "D.Cd") + '''}
  QOk{''' + BASE + ", +h1: " + isT("Nat.is_lt(0n, c)") + ", " + HK + ", he: " + OKE + '''}

def SRI.tr(''' + SRP + ''', -x: D.Cd, -y: D.Cd, +q: ''' + eq("x", "y", "D.Cd") + ''', h: SRI<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, y>) -> SRI<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, x>:
  match h:
    case IBad{br, out, he}:
      IBad{br, out, Equal.trans(D.Cd, x, y, D.bad(br, out, pos0, lit, dst, last), q, he)}
    case IOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, +k, +hk, +hp, he}:
      IOk{r, out, cap, pos, done, c, hi, hc, hL, k, hk, hp, Equal.trans(D.Cd, x, y, D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}, q, he)}

def SRQ.tr(''' + SRP + ''', -x: D.Cd, -y: D.Cd, +q: ''' + eq("x", "y", "D.Cd") + ''', h: SRQ<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, y>) -> SRQ<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, x>:
  match h:
    case QBad{br, out, he}:
      QBad{br, out, Equal.trans(D.Cd, x, y, D.bad(br, out, pos0, lit, dst, last), q, he)}
    case QOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, +h1, +k, +hk, +hp, he}:
      QOk{r, out, cap, pos, done, c, hi, hc, hL, h1, k, hk, hp, Equal.trans(D.Cd, x, y, D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}, q, he)}

# c >= 1 forgotten
def SRQ.fg(''' + SRP + ''', -x: D.Cd, h: SRQ<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, x>) -> SRI<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, x>:
  match h:
    case QBad{br, out, he}:
      IBad{br, out, he}
    case QOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, +h1, +k, +hk, +hp, he}:
      IOk{r, out, cap, pos, done, c, hi, hc, hL, k, hk, hp, he}

# Numbers
# -------
def NZ(+v: Nat, +h: ''' + isT("Bool.not(Nat.is_eq(v, 0n))") + ''') -> ''' + isT("Nat.is_lt(0n, v)") + ''':
  match v:
    case 0n:
      Nt.clash.ft(''' + isT("Nat.is_lt(0n, 0n)") + ''', h)
    case 1n+(+j):
      {==}

def ADD0(+a: Nat, +b: Nat, +h: ''' + isT("Nat.is_lt(0n, a)") + ''') -> ''' + isT("Nat.is_lt(0n, Nat.add(a, b))") + ''':
  Nt.lt.le(a, 0n, Nat.add(a, b), h, Nt.le.addr(a, b))

# x + 0 is x
def U0(+x: U32) -> ''' + eq("x", "(x + 0 : U32)", "U32") + ''':
  +e0 : ''' + eq("Nat.add(U32.to_nat(x), U32.to_nat(0))", "U32.to_nat(x)", "Nat") + ''' = Arr.C4.Nat.add_zero(U32.to_nat(x))
  +h = Nt.lt.rw(Nat.add(U32.to_nat(x), U32.to_nat(0)), U32.to_nat(x), Arr.C4.Nat.up(32n, 1n), e0, Nt.u.val(x))
  Nt.uinj(x, (x + 0 : U32), Equal.sym(Nat, U32.to_nat((x + 0 : U32)), U32.to_nat(x), Equal.trans(Nat, U32.to_nat((x + 0 : U32)), Nat.add(U32.to_nat(x), U32.to_nat(0)), U32.to_nat(x), Arr.BP.U.add(x, 0, h), e0)))

# a live symbol's code has bits
def LV1(+l: List<&2, Nat>, +s: Nat, +hs: ''' + isT("Hb.live(l, s)") + ''') -> ''' + isT("Nat.is_lt(0n, S.blen(S.hbits(l, s)))") + ''':
  +h = NZ(S.nth(l, s), Arr.BP.and.r(Nat.is_lt(s, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, s), 0n)), hs))
  Equal.trans(Bool, Nat.is_lt(0n, S.blen(S.hbits(l, s))), Nat.is_lt(0n, S.nth(l, s)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), S.blen(S.hbits(l, s)), S.nth(l, s), Fs.BHL(l, s)), h)

# a length: a base (9 bits) and <= 7 extra bits, below 767
def LNG(+A: U32, +y: U32, +j: U32) -> ''' + isT("Nat.is_lt(U32.to_nat(" + LEN("A", "y", "j") + "), 767n)") + ''':
  +a = U32.and(A, 511)
  +x = U32.and(j, 7)
  +m = U32.sub(U32.shln(1, U32.to_nat(x)), 1)
  +b = U32.and(y, m)
  +hx : ''' + isT("Nat.is_lt(U32.to_nat(x), Arr.AR.P2(3n))") + ''' = Am.UMlt(j, 7, 3n, {==})
  +hx32 = Nt.lt.le2(U32.to_nat(x), Arr.AR.P2(3n), 32n, hx, {==})
  +hm : ''' + eq("U32.to_nat(m)", "Arr.AR.M(U32.to_nat(x))", "Nat") + ''' = Arr.AR.msub(U32.to_nat(x), U32.shln(1, U32.to_nat(x)), Ft.pwv(U32.to_nat(x), hx32))
  +hb : ''' + isT("Nat.is_lt(U32.to_nat(b), Arr.AR.P2(U32.to_nat(x)))") + ''' = Am.UMlt(y, m, U32.to_nat(x), hm)
  +hb8 : ''' + isT("Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n))") + ''' = Arr.BP.lt.trans(U32.to_nat(b), Arr.AR.P2(U32.to_nat(x)), Arr.AR.P2(8n), hb, Arr.AR.p2.lt(U32.to_nat(x), 8n, hx))
  +hb9 : ''' + isT("Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n))") + ''' = Arr.BP.lt.trans(U32.to_nat(b), Arr.AR.P2(8n), Arr.AR.P2(9n), hb8, {==})
  +ha : ''' + isT("Nat.is_lt(U32.to_nat(a), Arr.AR.P2(9n))") + ''' = Am.UMlt(A, 511, 9n, {==})
  +hs : ''' + isT("Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n)") + ''' = Nt.lt.add2(U32.to_nat(a), Arr.AR.P2(9n), U32.to_nat(b), 255n, ha, hb8)
  +es = Arr.BP.U.add(a, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n, Arr.C4.Nat.up(32n, 1n), hs, {==}))
  Nt.lt.rw(U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n, es, hs)

# c1 more bits before: L1 = L0 - c1
def SRI.up(''' + SRPU + ''', +L1: Nat, +K1: Nat, +L0: Nat, +c1: Nat, +C1: Nat, +hc1: ''' + isT("Nat.is_lt(c1, 1n+C1)") + ''', +e1: ''' + eq("Nat.add(c1, L1)", "L0", "Nat") + ''', -x: D.Cd, h: SRI<d, rs, n, E, L1, K1, out0, pos0, lit, dst, last, x>) -> SRI<d, rs, n, E, L0, Nat.add(C1, K1), out0, pos0, lit, dst, last, x>:
  match h:
    case IBad{br, out, he}:
      IBad{br, out, he}
    case IOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, +k, +hk, +hp, he}:
      +Lr = ''' + BL(VW("r")) + '''
      +e2 : ''' + eq("Nat.add(Nat.add(c1, c), Lr)", "L0", "Nat") + ''' = Equal.trans(Nat, Nat.add(Nat.add(c1, c), Lr), Nat.add(c1, Nat.add(c, Lr)), L0, Fv.aas(c1, c, Lr), Equal.trans(Nat, Nat.add(c1, Nat.add(c, Lr)), Nat.add(c1, L1), L0, Equal.cong(Nat, Nat, z => Nat.add(c1, z), Nat.add(c, Lr), L1, hL), e1))
      IOk{r, out, cap, pos, done, Nat.add(c1, c), hi, Nt.add.le(c1, c, C1, K1, hc1, hc), e2, k, hk, hp, he}

# c1 >= 1 more bits before
def SRI.upq(''' + SRPU + ''', +L1: Nat, +K1: Nat, +L0: Nat, +c1: Nat, +C1: Nat, +hc1: ''' + isT("Nat.is_lt(c1, 1n+C1)") + ''', +h1c: ''' + isT("Nat.is_lt(0n, c1)") + ''', +e1: ''' + eq("Nat.add(c1, L1)", "L0", "Nat") + ''', -x: D.Cd, h: SRI<d, rs, n, E, L1, K1, out0, pos0, lit, dst, last, x>) -> SRQ<d, rs, n, E, L0, Nat.add(C1, K1), out0, pos0, lit, dst, last, x>:
  match h:
    case IBad{br, out, he}:
      QBad{br, out, he}
    case IOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, +k, +hk, +hp, he}:
      +Lr = ''' + BL(VW("r")) + '''
      +e2 : ''' + eq("Nat.add(Nat.add(c1, c), Lr)", "L0", "Nat") + ''' = Equal.trans(Nat, Nat.add(Nat.add(c1, c), Lr), Nat.add(c1, Nat.add(c, Lr)), L0, Fv.aas(c1, c, Lr), Equal.trans(Nat, Nat.add(c1, Nat.add(c, Lr)), Nat.add(c1, L1), L0, Equal.cong(Nat, Nat, z => Nat.add(c1, z), Nat.add(c, Lr), L1, hL), e1))
      QOk{r, out, cap, pos, done, Nat.add(c1, c), hi, Nt.add.le(c1, c, C1, K1, hc1, hc), e2, ADD0(c1, c, h1c), k, hk, hp, he}
''')

T1nT = T1.replace("+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, ", "").replace(", +ht1: " + isT("Hb.tbv(dl1, Lt1, l1, nU1, Q)"), "")
HLN = "+hln: " + isT("Nat.is_lt(U32.to_nat(len), 767n)")
P(f'''
# The distance
# ------------
# sv6's DSD: bad, or the copy (a code of 1 to 15 bits, <= 13 extra)
def DPa({G}, {T1nT}, {T2}, +r: Hb.RS, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, {HLN}, +last: Bool, +mb: U32, -x: D.Cd, ds: V6.DS<{VW("r")}, l2, d, rs, n, E, pos, mb, out, lit, {H2}, cap, len, last, x>) -> {SQ(BL(VW("r")), "28n", "out", "pos", "lit", H2, "last", "x")}:
  match ds:
    case V6.DBad{{br, he}}:
      QBad{{br, out, he}}
    case V6.DOk{{+dc, +dx, +R, +r4, +h30, +hlv, +hdx, +hR, +hv, +hi4, +hv4, +hmb, he}}:
      +t = U32.to_nat(dc)
      +A1 = S.hbits(l2, t)
      +A2 = S.bitsn(U32.to_nat(D.dist_extra(dc)), dx)
      +DI = (D.dist_base(dc) + dx : U32)
      +e1 = Ffs.LENR(A2, R, S.app(A2, R), {VW("r4")}, {{==}}, hv4)
      +e2 : {eq("Nat.add(Nat.add(S.blen(A1), S.blen(A2)), S.blen(" + VW("r4") + "))", "S.blen(" + VW("r") + ")", "Nat")} = Equal.trans(Nat, Nat.add(Nat.add(S.blen(A1), S.blen(A2)), S.blen({VW("r4")})), Nat.add(S.blen(A1), Nat.add(S.blen(A2), S.blen({VW("r4")}))), S.blen({VW("r")}), Fv.aas(S.blen(A1), S.blen(A2), S.blen({VW("r4")})), Equal.trans(Nat, Nat.add(S.blen(A1), Nat.add(S.blen(A2), S.blen({VW("r4")}))), Nat.add(S.blen(A1), S.blen(S.app(A2, R))), S.blen({VW("r")}), Equal.cong(Nat, Nat, z => Nat.add(S.blen(A1), z), Nat.add(S.blen(A2), S.blen({VW("r4")})), S.blen(S.app(A2, R)), e1), Equal.sym(Nat, S.blen({VW("r")}), Nat.add(S.blen(A1), S.blen(S.app(A2, R))), Ffs.LEN2(A1, S.app(A2, R), {VW("r")}, hv))))
      +b1 : {isT("Nat.is_lt(S.blen(A1), 16n)")} = Nt.lt.rw(S.blen(A1), S.nth(l2, t), 16n, Fs.BHL(l2, t), Fs.SL15(dl2, Lt2, l2, nU2, Q, hQ, ht2, t, hlv))
      +b2 : {isT("Nat.is_lt(S.blen(A2), 14n)")} = Nt.lt.rw(S.blen(A2), U32.to_nat(D.dist_extra(dc)), 14n, RB.bits.len(U32.to_nat(D.dist_extra(dc)), dx), Hb.dcok(dc, h30))
      QOk{{r4, D.cp_out(D.copy_pick(len, out, pos, DI, Bool.and(U32.is_ge(DI, 4), U32.is_ge(len, 4)))), cap, (pos + len : U32), False{{}}, Nat.add(S.blen(A1), S.blen(A2)), hi4, Nt.add.le(S.blen(A1), S.blen(A2), 15n, 13n, b1, b2), e2, ADD0(S.blen(A1), S.blen(A2), LV1(l2, t, hlv)), len, hln, {{==}}, he}}

# Exported: ffs's DP with progress: dist_symc(huf_rdec(..)) on a view of at
# least 156 bits, a length len < 767
def DPQ({G}, {T1nT}, {T2}, +r: Hb.RS, +hi: {isT("Hb.rinv(r)")}, +hV: {isF("Nat.is_lt(S.blen(" + VW("r") + "), 156n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, {HLN}, +last: Bool, +mb: U32) -> {SQ(BL(VW("r")), "28n", "out", "pos", "lit", H2, "last", "D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r), " + H2 + ", True{}), lit, out, cap, pos, len, last, mb)")}:
  DPa({GA}, Q, hQ, {T2A}, r, lit, out, cap, pos, len, hln, last, mb, D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r), {H2}, True{{}}), lit, out, cap, pos, len, last, mb), V6.DSDg(dl2, Lt2, l2, nU2, Q, hQ, ht2, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, hV, lit, out, cap, pos, len, last, mb))
''')

KX = "U32.to_nat(U32.and(U32.shrn(v, 9n), 7))"
XB = lambda k, r: f"U32.and(Rd.mbuf(Rd.mloop(4n, rs, {k}, Hb.rpos({r}), Hb.rbuf({r}), Hb.rcnt({r}), Hb.rP({r}), Hb.rC({r}))), Rd.mask({k}))"
MB = lambda k, r: f"Rd.mbuf(Rd.mloop(4n, rs, {k}, Hb.rpos({r}), Hb.rbuf({r}), Hb.rcnt({r}), Hb.rP({r}), Hb.rC({r})))"
G2 = f"{G}, +Q: Nat, +hQ: " + "{S.p2(15n) == Q : Nat}" + f", {T2}"
G2A = f"{GA}, Q, hQ, {T2A}"
R2 = f"Hb.rk(rs, k, k, r1)"
P(f"""
# The code step
# -------------
# len_okc: bad, or the distance
def CPd(ok: Bool, {G2}, +r2: Hb.RS, +hi2: {isT("Hb.rinv(r2)")}, +hV2: {isF("Nat.is_lt(S.blen(" + VW("r2") + "), 156n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, {HLN}, +last: Bool, +mb: U32) -> {SI(BL(VW("r2")), "28n", "out", "pos", "lit", H2, "last", "D.len_okc(ok, Hb.BR(d, rs, n, r2), lit, " + H2 + ", out, cap, pos, len, last, mb)")}:
  match ok:
    case False{{}}:
      IBad{{Hb.BR(d, rs, n, r2), out, {{==}}}}
    case True{{}}:
      SRQ.fg(d, rs, n, E, {BL(VW("r2"))}, 28n, out, pos, lit, {H2}, last, D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r2), {H2}, True{{}}), lit, out, cap, pos, len, last, mb), DPQ({GA}, Q, hQ, {T2A}, r2, hi2, hV2, lit, out, cap, pos, len, hln, last, mb))

# a length (payload below 2^14): its extra bits (at most 7), then len_okc
def CPc(ok: Bool, {G2}, +r1: Hb.RS, +hi1: {isT("Hb.rinv(r1)")}, +hV1: {isF("Nat.is_lt(S.blen(" + VW("r1") + "), 165n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32, +v: U32, +hpv: {isT("Lx.plen(v)")}) -> {SI(BL(VW("r1")), "Nat.add(5n, 28n)", "out", "pos", "lit", H2, "last", "D.len_symc(ok, Hb.BR(d, rs, n, r1), lit, " + H2 + ", out, cap, pos, v, last, mb)")}:
  match ok:
    case False{{}}:
      IBad{{Hb.BR(d, rs, n, r1), out, {{==}}}}
    case True{{}}:
      +k = {KX}
      +hk6 : {isT("Nat.is_lt(k, 6n)")} = hpv
      +hk : {isT("Nat.is_lt(k, 17n)")} = Nt.lt.le2(k, 6n, 17n, hk6, {{==}})
      +X = {XB("k", "r1")}
      +A = S.bitsn(k, X)
      +ev = V6.BTA.v(rs, E, r1, hi1, k, hk, V6.GE.tr(S.blen({VW("r1")}), 165n, 128n, hV1, {{==}}))
      +e1 = Ffs.LENR(A, {VW(R2)}, {VW("r1")}, {VW(R2)}, ev, {{==}})
      +hA5 : {isT("Nat.is_lt(S.blen(A), 1n+5n)")} = Nt.lt.rw(S.blen(A), k, 6n, RB.bits.len(k, X), hk6)
      +hA : {isT("Nat.is_lt(S.blen(A), 1n+7n)")} = Nt.lt.le2(S.blen(A), 6n, 8n, hA5, {{==}})
      +h158 = Ffs.GEs(S.blen(A), S.blen({VW(R2)}), S.blen({VW("r1")}), 7n, 158n, e1, hV1, hA)
      +eB = V6.BTA.eqg({GA}, r1, hi1, k, hk, V6.GE.tr(S.blen({VW("r1")}), 165n, 128n, hV1, {{==}}), V6.GE.tr(S.blen({VW(R2)}), 158n, 128n, h158, {{==}}))
      +i2 = V6.BTA.ig({GA}, r1, hi1, k, hk, V6.GE.tr(S.blen({VW("r1")}), 165n, 128n, hV1, {{==}}), V6.GE.tr(S.blen({VW(R2)}), 158n, 128n, h158, {{==}}))
      +q : {eq("D.len_finc(D.br_bits(k, Hb.BR(d, rs, n, r1)), lit, " + H2 + ", out, cap, pos, U32.and(v, 511), v, last, mb)", "D.len_okc(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), Hb.BR(d, rs, n, Hb.rk(rs, k, k, r1)), lit, Hb.RHF(Lt2, l2, nU2, True{}), out, cap, pos, (U32.and(v, 511) + X : U32), last, mb)", "D.Cd")} = Equal.cong(D.Br & U32, D.Cd, z => D.len_finc(z, lit, {H2}, out, cap, pos, U32.and(v, 511), v, last, mb), D.br_bits(k, Hb.BR(d, rs, n, r1)), (Hb.BR(d, rs, n, {R2}), X), eB)
      +hln : {isT("Nat.is_lt(U32.to_nat((U32.and(v, 511) + X : U32)), 767n)")} = LNG(v, {MB("k", "r1")}, U32.shrn(v, 9n))
      SRI.tr(d, rs, n, E, S.blen({VW("r1")}), Nat.add(5n, 28n), out, pos, lit, {H2}, last, D.len_finc(D.br_bits(k, Hb.BR(d, rs, n, r1)), lit, {H2}, out, cap, pos, U32.and(v, 511), v, last, mb), D.len_okc(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), Hb.BR(d, rs, n, {R2}), lit, {H2}, out, cap, pos, (U32.and(v, 511) + X : U32), last, mb), q, SRI.up(d, rs, n, E, out, pos, lit, {H2}, last, S.blen({VW(R2)}), 28n, S.blen({VW("r1")}), S.blen(A), 5n, hA5, e1, D.len_okc(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), Hb.BR(d, rs, n, {R2}), lit, {H2}, out, cap, pos, (U32.and(v, 511) + X : U32), last, mb), CPd(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), {G2A}, {R2}, i2, V6.GE.tr(S.blen({VW(R2)}), 158n, 156n, h158, {{==}}), lit, out, cap, pos, (U32.and(v, 511) + X : U32), hln, last, mb)))

# a literal (pos + 1), the end of block (pos + 0), or a length
def CPb(lit_: Bool, eob: Bool, {G2}, +r1: Hb.RS, +hi1: {isT("Hb.rinv(r1)")}, +hV1: {isF("Nat.is_lt(S.blen(" + VW("r1") + "), 165n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32, +v: U32, +hpv: {isT("Lx.plen(v)")}) -> {SI(BL(VW("r1")), "Nat.add(5n, 28n)", "out", "pos", "lit", H2, "last", "D.sym_runc(lit_, eob, Hb.BR(d, rs, n, r1), lit, " + H2 + ", out, cap, pos, v, last, mb)")}:
  match lit_ eob:
    case True{{}} k:
      IOk{{r1, D.inf_put(out, pos, v), cap, (pos + 1 : U32), False{{}}, 0n, hi1, {{==}}, {{==}}, 1, {{==}}, {{==}}, {{==}}}}
    case False{{}} True{{}}:
      IOk{{r1, out, cap, pos, True{{}}, 0n, hi1, {{==}}, {{==}}, 0, {{==}}, U0(pos), {{==}}}}
    case False{{}} False{{}}:
      CPc(U32.is_lt(v, 16384), {G2A}, r1, hi1, hV1, lit, out, cap, pos, last, mb, v, hpv)

# huf_rdec's result (sv6's VDH): a miss is bad (sv5's LBX), a symbol's
# payload goes on after its code's bits (>= 1)
def CPa({G}, {T1}, {T2}, +r: Hb.RS, +hi: {isT("Hb.rinv(r)")}, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32, -x: D.Hd, +hx: {eq("x", "D.huf_rdec(Hb.BR(d, rs, n, r), " + H1 + ", False{})", "D.Hd")}, vd: V6.VD<d, rs, n, E, r, Lt1, l1, nU1, False{{}}, 165n, x>) -> {SQ(BL(VW("r")), "Nat.add(15n, Nat.add(5n, 28n))", "out", "pos", H1, H2, "last", "D.sym_stepc(x, " + H2 + ", out, cap, pos, last, mb)")}:
  match vd:
    case V6.VMiss{{br, +he}}:
      QBad{{br, out, V5.LBX(x, br, {H1}, he, {H2}, out, cap, pos, last, mb)}}
    case V6.VSym{{+s, +R, +hs, +hR, +hv}}:
      +h128 = V6.GE.tr(S.blen(R), 165n, 128n, hR, {{==}})
      +r1 = Hb.rk(rs, 15n, S.nth(l1, s), r)
      +v = D.rich(False{{}}, Hb.SV(l1, s))
      +eX : {eq("x", "D.Hd{Hb.BR(d, rs, n, r1), " + H1 + ", v}", "D.Hd")} = Equal.trans(D.Hd, x, D.huf_rdec(Hb.BR(d, rs, n, r), {H1}, False{{}}), D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, hx, Hb.RSY.eqg({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, s, hs, R, h128, hv, False{{}}))
      +ev : {eq(VW("r1"), "R", LB)} = Hb.SY.vg({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, s, hs, R, h128, hv)
      +i1 = Hb.SY.ig({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, s, hs, R, h128, hv)
      +hV1 : {isF("Nat.is_lt(S.blen(" + VW("r1") + "), 165n)")} = Equal.trans(Bool, Nat.is_lt(S.blen({VW("r1")}), 165n), Nat.is_lt(S.blen(R), 165n), False{{}}, Equal.cong({LB}, Bool, z => Nat.is_lt(S.blen(z), 165n), {VW("r1")}, R, ev), hR)
      +A1 = S.hbits(l1, s)
      +e1 = Ffs.LENR(A1, R, {VW("r")}, {VW("r1")}, hv, ev)
      +b1 : {isT("Nat.is_lt(S.blen(A1), 16n)")} = Nt.lt.rw(S.blen(A1), S.nth(l1, s), 16n, Fs.BHL(l1, s), Fs.SL15({T1A}, s, hs))
      SRQ.tr(d, rs, n, E, S.blen({VW("r")}), Nat.add(15n, Nat.add(5n, 28n)), out, pos, {H1}, {H2}, last, D.sym_stepc(x, {H2}, out, cap, pos, last, mb), D.sym_stepc(D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, {H2}, out, cap, pos, last, mb), Equal.cong(D.Hd, D.Cd, z => D.sym_stepc(z, {H2}, out, cap, pos, last, mb), x, D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, eX), SRI.upq(d, rs, n, E, out, pos, {H1}, {H2}, last, S.blen({VW("r1")}), Nat.add(5n, 28n), S.blen({VW("r")}), S.blen(A1), 15n, b1, LV1(l1, s, hs), e1, D.sym_stepc(D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, {H2}, out, cap, pos, last, mb), CPb(U32.is_lt(v, 256), U32.is_eq(v, 256), {G2A}, r1, i1, hV1, {H1}, out, cap, pos, last, mb, v, Lx.RL(Hb.SV(l1, s)))))

# Exported: ffs's CP with progress: code_stepc on a plain reader of a view
# of at least 180 bits
def CPQ({G}, {T1}, {T2}, +r: Hb.RS, +hi: {isT("Hb.rinv(r)")}, +hV: {isF("Nat.is_lt(S.blen(" + VW("r") + "), 180n)")}, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32) -> {SQ(BL(VW("r")), "Nat.add(15n, Nat.add(5n, 28n))", "out", "pos", H1, H2, "last", "D.code_stepc(D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{" + H1 + ", " + H2 + "}, mb)")}:
  CPa({GA}, {T1A}, {T2A}, r, hi, out, cap, pos, last, mb, D.huf_rdec(Hb.BR(d, rs, n, r), {H1}, False{{}}), {{==}}, V6.VDHg({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, 165n, {{==}}, hV, False{{}}))
""")
print("".join(o).rstrip("\n"))
