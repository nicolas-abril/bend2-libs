# python3 gen_ffs.py > ffs.bend
# The checked step's reader on any bits (for the far induction): code_stepc
# and dist_symc(huf_rdec(..)) on a plain reader of a long enough view, with
# any output, end bad (D.bad) or with a plain reader whose view is the old
# one less at most 50 (28) bits (sv6's VDH / DSD, hblock's RSY / SY / BTA).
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
def SR(L0, K, out, pos, lit, dst, last, x): return f"SR<d, rs, n, E, {L0}, {K}, {out}, {pos}, {lit}, {dst}, {last}, {x}>"
SRP = "-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -L0: Nat, -K: Nat, -out0: Array<U32>, -pos0: U32, -lit: D.Huf, -dst: D.Huf, -last: Bool"
o = []
P = o.append
P('''# The checked step's reader on any bits (the far induction, S5): on a plain
# reader whose view has enough bits, with any output, code_stepc and
# dist_symc(huf_rdec(..)) end bad (D.bad, the reader as it was somewhere)
# or with a plain reader whose view is the old one less c bits, c at most
# 50 (a distance alone: 28). sv6's VDH / DSD, hblock's RSY / SY, sv6's BTA;
# no token is named (the payload's bits pick the branch).
# python3 gen_ffs.py > ffs.bend
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./sv5.bend as V5
import ./sv6.bend as V6
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../deflate.bend as D

# Results
# -------
# x is bad, or a plain reader r whose view has c bits less than L0 (c <= K)
type SR<''' + SRP + ''', -x: D.Cd> is Type:
  SBad{-br: D.Br, out: Array<U32>, he: ''' + eq("x", "D.bad(br, out, pos0, lit, dst, last)", "D.Cd") + '''}
  SOk{r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +c: Nat, +hi: ''' + isT("Hb.rinv(r)") + ''', +hc: ''' + isT("Nat.is_lt(c, 1n+K)") + ''', +hL: ''' + eq(f"Nat.add(c, {BL(VW('r'))})", "L0", "Nat") + ''', he: ''' + eq("x", "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}", "D.Cd") + '''}

def SR.tr(''' + SRP + ''', -x: D.Cd, -y: D.Cd, +q: ''' + eq("x", "y", "D.Cd") + ''', h: SR<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, y>) -> SR<d, rs, n, E, L0, K, out0, pos0, lit, dst, last, x>:
  match h:
    case SBad{br, out, he}:
      SBad{br, out, Equal.trans(D.Cd, x, y, D.bad(br, out, pos0, lit, dst, last), q, he)}
    case SOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, he}:
      SOk{r, out, cap, pos, done, c, hi, hc, hL, Equal.trans(D.Cd, x, y, D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}, q, he)}

# c1 more bits before: L1 = L0 - c1
def SR.up(''' + SRP.replace("-L0: Nat, -K: Nat, ", "").replace("-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat", "+d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat") + ''', +L1: Nat, +K1: Nat, +L0: Nat, +c1: Nat, +C1: Nat, +hc1: ''' + isT("Nat.is_lt(c1, 1n+C1)") + ''', +e1: ''' + eq("Nat.add(c1, L1)", "L0", "Nat") + ''', -x: D.Cd, h: SR<d, rs, n, E, L1, K1, out0, pos0, lit, dst, last, x>) -> SR<d, rs, n, E, L0, Nat.add(C1, K1), out0, pos0, lit, dst, last, x>:
  match h:
    case SBad{br, out, he}:
      SBad{br, out, he}
    case SOk{+r, out, +cap, +pos, +done, +c, +hi, +hc, +hL, he}:
      +Lr = ''' + BL(VW("r")) + '''
      +e2 : ''' + eq("Nat.add(Nat.add(c1, c), Lr)", "L0", "Nat") + ''' = Equal.trans(Nat, Nat.add(Nat.add(c1, c), Lr), Nat.add(c1, Nat.add(c, Lr)), L0, Fv.aas(c1, c, Lr), Equal.trans(Nat, Nat.add(c1, Nat.add(c, Lr)), Nat.add(c1, L1), L0, Equal.cong(Nat, Nat, z => Nat.add(c1, z), Nat.add(c, Lr), L1, hL), e1))
      SOk{r, out, cap, pos, done, Nat.add(c1, c), hi, Nt.add.le(c1, c, C1, K1, hc1, hc), e2, he}

# lengths
def LEN2(+A: ''' + LB + ''', +R: ''' + LB + ''', +V: ''' + LB + ''', +h: ''' + eq("V", "S.app(A, R)", LB) + ''') -> ''' + eq("S.blen(V)", "Nat.add(S.blen(A), S.blen(R))", "Nat") + ''':
  Equal.trans(Nat, S.blen(V), S.blen(S.app(A, R)), Nat.add(S.blen(A), S.blen(R)), Equal.cong(''' + LB + ''', Nat, z => S.blen(z), V, S.app(A, R), h), RB.app.len(A, R))

# a view A ++ R, R the new reader's view: A's bits are the c
def LENR(+A: ''' + LB + ''', +R: ''' + LB + ''', +V: ''' + LB + ''', +W: ''' + LB + ''', +h: ''' + eq("V", "S.app(A, R)", LB) + ''', +hw: ''' + eq("W", "R", LB) + ''') -> ''' + eq("Nat.add(S.blen(A), S.blen(W))", "S.blen(V)", "Nat") + ''':
  Equal.trans(Nat, Nat.add(S.blen(A), S.blen(W)), Nat.add(S.blen(A), S.blen(R)), S.blen(V), Equal.cong(''' + LB + ''', Nat, z => Nat.add(S.blen(A), S.blen(z)), W, R, hw), Equal.sym(Nat, S.blen(V), Nat.add(S.blen(A), S.blen(R)), LEN2(A, R, V, h)))
''')

# ---- the distance: DSD's result
P(f'''# The distance
# ------------
# sv6's DSD: bad, or the copy (a code of <= 15 bits, <= 13 extra)
def DPa({G}, {T1.replace("+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, ", "").replace(", +ht1: " + isT("Hb.tbv(dl1, Lt1, l1, nU1, Q)"), "")}, {T2}, +r: Hb.RS, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +mb: U32, -x: D.Cd, ds: V6.DS<{VW("r")}, l2, d, rs, n, E, pos, mb, out, lit, {H2}, cap, len, last, x>) -> {SR(BL(VW("r")), "28n", "out", "pos", "lit", H2, "last", "x")}:
  match ds:
    case V6.DBad{{br, he}}:
      SBad{{br, out, he}}
    case V6.DOk{{+dc, +dx, +R, +r4, +h30, +hlv, +hdx, +hR, +hv, +hi4, +hv4, +hmb, he}}:
      +t = U32.to_nat(dc)
      +A1 = S.hbits(l2, t)
      +A2 = S.bitsn(U32.to_nat(D.dist_extra(dc)), dx)
      +DI = (D.dist_base(dc) + dx : U32)
      +e1 = LENR(A2, R, S.app(A2, R), {VW("r4")}, {{==}}, hv4)
      +e2 : {eq("Nat.add(Nat.add(S.blen(A1), S.blen(A2)), S.blen(" + VW("r4") + "))", "S.blen(" + VW("r") + ")", "Nat")} = Equal.trans(Nat, Nat.add(Nat.add(S.blen(A1), S.blen(A2)), S.blen({VW("r4")})), Nat.add(S.blen(A1), Nat.add(S.blen(A2), S.blen({VW("r4")}))), S.blen({VW("r")}), Fv.aas(S.blen(A1), S.blen(A2), S.blen({VW("r4")})), Equal.trans(Nat, Nat.add(S.blen(A1), Nat.add(S.blen(A2), S.blen({VW("r4")}))), Nat.add(S.blen(A1), S.blen(S.app(A2, R))), S.blen({VW("r")}), Equal.cong(Nat, Nat, z => Nat.add(S.blen(A1), z), Nat.add(S.blen(A2), S.blen({VW("r4")})), S.blen(S.app(A2, R)), e1), Equal.sym(Nat, S.blen({VW("r")}), Nat.add(S.blen(A1), S.blen(S.app(A2, R))), LEN2(A1, S.app(A2, R), {VW("r")}, hv))))
      +b1 : {isT("Nat.is_lt(S.blen(A1), 16n)")} = Nt.lt.rw(S.blen(A1), S.nth(l2, t), 16n, Fs.BHL(l2, t), Fs.SL15(dl2, Lt2, l2, nU2, Q, hQ, ht2, t, hlv))
      +b2 : {isT("Nat.is_lt(S.blen(A2), 14n)")} = Nt.lt.rw(S.blen(A2), U32.to_nat(D.dist_extra(dc)), 14n, RB.bits.len(U32.to_nat(D.dist_extra(dc)), dx), Hb.dcok(dc, h30))
      SOk{{r4, D.cp_out(D.copy_pick(len, out, pos, DI, Bool.and(U32.is_ge(DI, 4), U32.is_ge(len, 4)))), cap, (pos + len : U32), False{{}}, Nat.add(S.blen(A1), S.blen(A2)), hi4, Nt.add.le(S.blen(A1), S.blen(A2), 15n, 13n, b1, b2), e2, he}}

# Exported: dist_symc(huf_rdec(..)) on a view of at least 156 bits
def DP({G}, {T1.replace("+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, ", "").replace(", +ht1: " + isT("Hb.tbv(dl1, Lt1, l1, nU1, Q)"), "")}, {T2}, +r: Hb.RS, +hi: {isT("Hb.rinv(r)")}, +hV: {isF("Nat.is_lt(S.blen(" + VW("r") + "), 156n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +mb: U32) -> {SR(BL(VW("r")), "28n", "out", "pos", "lit", H2, "last", "D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r), " + H2 + ", True{}), lit, out, cap, pos, len, last, mb)")}:
  DPa({GA}, Q, hQ, {T2A}, r, lit, out, cap, pos, len, last, mb, D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r), {H2}, True{{}}), lit, out, cap, pos, len, last, mb), V6.DSDg(dl2, Lt2, l2, nU2, Q, hQ, ht2, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, hV, lit, out, cap, pos, len, last, mb))
''')

P(r"""# Numbers
# -------
def NLS(+b: Nat, +X: Nat, +h: {Nat.is_lt(b, 1n+X) == False{} : Bool}) -> {Nat.is_lt(b, X) == False{} : Bool}:
  match b X:
    case 0n X:
      Nt.clash.ft({Nat.is_lt(0n, X) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+c) 0n:
      {==}
    case 1n+(+c) 1n+(+Y):
      NLS(c, Y, h)

def NLA(+b: Nat, +A: Nat, +M: Nat, +h: {Nat.is_lt(b, Nat.add(A, M)) == False{} : Bool}) -> {Nat.is_lt(b, M) == False{} : Bool}:
  match A:
    case 0n:
      h
    case 1n+(+B):
      NLA(b, B, M, NLS(b, Nat.add(B, M), h))

# a + b >= A + M and a <= A: b >= M
def GEsub(+a: Nat, +b: Nat, +A: Nat, +M: Nat, +h: {Nat.is_lt(Nat.add(a, b), Nat.add(A, M)) == False{} : Bool}, +ha: {Nat.is_lt(a, 1n+A) == True{} : Bool}) -> {Nat.is_lt(b, M) == False{} : Bool}:
  match a A:
    case 0n A:
      NLA(b, A, M, h)
    case 1n+(+c) 0n:
      Nt.clash.lt0({Nat.is_lt(b, M) == False{} : Bool}, c, ha)
    case 1n+(+c) 1n+(+B):
      GEsub(c, b, B, M, h, ha)

# L = a + b, L >= A + M, a <= A: b >= M
def GEs(+a: Nat, +b: Nat, +L: Nat, +A: Nat, +M: Nat, +e: {Nat.add(a, b) == L : Nat}, +h: {Nat.is_lt(L, Nat.add(A, M)) == False{} : Bool}, +ha: {Nat.is_lt(a, 1n+A) == True{} : Bool}) -> {Nat.is_lt(b, M) == False{} : Bool}:
  GEsub(a, b, A, M, Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Nat.add(A, M)), Nat.is_lt(L, Nat.add(A, M)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(A, M)), Nat.add(a, b), L, e), h), ha)

""")
KX = "U32.to_nat(U32.and(U32.shrn(v, 9n), 7))"
XB = lambda k, r: f"U32.and(Rd.mbuf(Rd.mloop(4n, rs, {k}, Hb.rpos({r}), Hb.rbuf({r}), Hb.rcnt({r}), Hb.rP({r}), Hb.rC({r}))), Rd.mask({k}))"
T2Q = T2
G2 = f"{G}, +Q: Nat, +hQ: " + "{S.p2(15n) == Q : Nat}" + f", {T2}"
G2A = f"{GA}, Q, hQ, {T2A}"
R2 = f"Hb.rk(rs, k, k, r1)"
P(f"""# The code step
# -------------
# len_okc: bad, or the distance
def CPd(ok: Bool, {G2}, +r2: Hb.RS, +hi2: {isT("Hb.rinv(r2)")}, +hV2: {isF("Nat.is_lt(S.blen(" + VW("r2") + "), 156n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +mb: U32) -> {SR(BL(VW("r2")), "28n", "out", "pos", "lit", H2, "last", "D.len_okc(ok, Hb.BR(d, rs, n, r2), lit, " + H2 + ", out, cap, pos, len, last, mb)")}:
  match ok:
    case False{{}}:
      SBad{{Hb.BR(d, rs, n, r2), out, {{==}}}}
    case True{{}}:
      DP({GA}, Q, hQ, {T2A}, r2, hi2, hV2, lit, out, cap, pos, len, last, mb)

# a length (payload below 2^14): its extra bits (at most 7), then len_okc
def CPc(ok: Bool, {G2}, +r1: Hb.RS, +hi1: {isT("Hb.rinv(r1)")}, +hV1: {isF("Nat.is_lt(S.blen(" + VW("r1") + "), 165n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32, +v: U32) -> {SR(BL(VW("r1")), "Nat.add(7n, 28n)", "out", "pos", "lit", H2, "last", "D.len_symc(ok, Hb.BR(d, rs, n, r1), lit, " + H2 + ", out, cap, pos, v, last, mb)")}:
  match ok:
    case False{{}}:
      SBad{{Hb.BR(d, rs, n, r1), out, {{==}}}}
    case True{{}}:
      +k = {KX}
      +hk8 : {isT("Nat.is_lt(k, Arr.AR.P2(3n))")} = Am.UMlt(U32.shrn(v, 9n), 7, 3n, {{==}})
      +hk : {isT("Nat.is_lt(k, 17n)")} = Nt.lt.le2(k, Arr.AR.P2(3n), 17n, hk8, {{==}})
      +X = {XB("k", "r1")}
      +A = S.bitsn(k, X)
      +ev = V6.BTA.v(rs, E, r1, hi1, k, hk, V6.GE.tr(S.blen({VW("r1")}), 165n, 128n, hV1, {{==}}))
      +e1 = LENR(A, {VW(R2)}, {VW("r1")}, {VW(R2)}, ev, {{==}})
      +hA : {isT("Nat.is_lt(S.blen(A), 1n+7n)")} = Nt.lt.rw(S.blen(A), k, 8n, RB.bits.len(k, X), hk8)
      +h158 = GEs(S.blen(A), S.blen({VW(R2)}), S.blen({VW("r1")}), 7n, 158n, e1, hV1, hA)
      +eB = V6.BTA.eqg({GA}, r1, hi1, k, hk, V6.GE.tr(S.blen({VW("r1")}), 165n, 128n, hV1, {{==}}), V6.GE.tr(S.blen({VW(R2)}), 158n, 128n, h158, {{==}}))
      +i2 = V6.BTA.ig({GA}, r1, hi1, k, hk, V6.GE.tr(S.blen({VW("r1")}), 165n, 128n, hV1, {{==}}), V6.GE.tr(S.blen({VW(R2)}), 158n, 128n, h158, {{==}}))
      +q : {eq("D.len_finc(D.br_bits(k, Hb.BR(d, rs, n, r1)), lit, " + H2 + ", out, cap, pos, U32.and(v, 511), v, last, mb)", "D.len_okc(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), Hb.BR(d, rs, n, Hb.rk(rs, k, k, r1)), lit, Hb.RHF(Lt2, l2, nU2, True{}), out, cap, pos, (U32.and(v, 511) + X : U32), last, mb)", "D.Cd")} = Equal.cong(D.Br & U32, D.Cd, z => D.len_finc(z, lit, {H2}, out, cap, pos, U32.and(v, 511), v, last, mb), D.br_bits(k, Hb.BR(d, rs, n, r1)), (Hb.BR(d, rs, n, {R2}), X), eB)
      SR.tr(d, rs, n, E, S.blen({VW("r1")}), Nat.add(7n, 28n), out, pos, lit, {H2}, last, D.len_finc(D.br_bits(k, Hb.BR(d, rs, n, r1)), lit, {H2}, out, cap, pos, U32.and(v, 511), v, last, mb), D.len_okc(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), Hb.BR(d, rs, n, {R2}), lit, {H2}, out, cap, pos, (U32.and(v, 511) + X : U32), last, mb), q, SR.up(d, rs, n, E, out, pos, lit, {H2}, last, S.blen({VW(R2)}), 28n, S.blen({VW("r1")}), S.blen(A), 7n, hA, e1, D.len_okc(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), Hb.BR(d, rs, n, {R2}), lit, {H2}, out, cap, pos, (U32.and(v, 511) + X : U32), last, mb), CPd(Bool.or(U32.is_lt(v, 8192), U32.is_lt(X, 31)), {G2A}, {R2}, i2, V6.GE.tr(S.blen({VW(R2)}), 158n, 156n, h158, {{==}}), lit, out, cap, pos, (U32.and(v, 511) + X : U32), last, mb)))

# a literal, the end of block, or a length
def CPb(lit_: Bool, eob: Bool, {G2}, +r1: Hb.RS, +hi1: {isT("Hb.rinv(r1)")}, +hV1: {isF("Nat.is_lt(S.blen(" + VW("r1") + "), 165n)")}, -lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32, +v: U32) -> {SR(BL(VW("r1")), "Nat.add(7n, 28n)", "out", "pos", "lit", H2, "last", "D.sym_runc(lit_, eob, Hb.BR(d, rs, n, r1), lit, " + H2 + ", out, cap, pos, v, last, mb)")}:
  match lit_ eob:
    case True{{}} k:
      SOk{{r1, D.inf_put(out, pos, v), cap, (pos + 1 : U32), False{{}}, 0n, hi1, {{==}}, {{==}}, {{==}}}}
    case False{{}} True{{}}:
      SOk{{r1, out, cap, pos, True{{}}, 0n, hi1, {{==}}, {{==}}, {{==}}}}
    case False{{}} False{{}}:
      CPc(U32.is_lt(v, 16384), {G2A}, r1, hi1, hV1, lit, out, cap, pos, last, mb, v)

# huf_rdec's result (sv6's VDH): a miss is bad (sv5's LBX), a symbol's payload goes on
def CPa({G}, {T1}, {T2}, +r: Hb.RS, +hi: {isT("Hb.rinv(r)")}, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32, -x: D.Hd, +hx: {eq("x", "D.huf_rdec(Hb.BR(d, rs, n, r), " + H1 + ", False{})", "D.Hd")}, vd: V6.VD<d, rs, n, E, r, Lt1, l1, nU1, False{{}}, 165n, x>) -> {SR(BL(VW("r")), "Nat.add(15n, Nat.add(7n, 28n))", "out", "pos", H1, H2, "last", "D.sym_stepc(x, " + H2 + ", out, cap, pos, last, mb)")}:
  match vd:
    case V6.VMiss{{br, +he}}:
      SBad{{br, out, V5.LBX(x, br, {H1}, he, {H2}, out, cap, pos, last, mb)}}
    case V6.VSym{{+s, +R, +hs, +hR, +hv}}:
      +h128 = V6.GE.tr(S.blen(R), 165n, 128n, hR, {{==}})
      +r1 = Hb.rk(rs, 15n, S.nth(l1, s), r)
      +v = D.rich(False{{}}, Hb.SV(l1, s))
      +eX : {eq("x", "D.Hd{Hb.BR(d, rs, n, r1), " + H1 + ", v}", "D.Hd")} = Equal.trans(D.Hd, x, D.huf_rdec(Hb.BR(d, rs, n, r), {H1}, False{{}}), D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, hx, Hb.RSY.eqg({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, s, hs, R, h128, hv, False{{}}))
      +ev : {eq(VW("r1"), "R", LB)} = Hb.SY.vg({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, s, hs, R, h128, hv)
      +i1 = Hb.SY.ig({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, s, hs, R, h128, hv)
      +hV1 : {isF("Nat.is_lt(S.blen(" + VW("r1") + "), 165n)")} = Equal.trans(Bool, Nat.is_lt(S.blen({VW("r1")}), 165n), Nat.is_lt(S.blen(R), 165n), False{{}}, Equal.cong({LB}, Bool, z => Nat.is_lt(S.blen(z), 165n), {VW("r1")}, R, ev), hR)
      +A1 = S.hbits(l1, s)
      +e1 = LENR(A1, R, {VW("r")}, {VW("r1")}, hv, ev)
      +b1 : {isT("Nat.is_lt(S.blen(A1), 16n)")} = Nt.lt.rw(S.blen(A1), S.nth(l1, s), 16n, Fs.BHL(l1, s), Fs.SL15({T1A}, s, hs))
      SR.tr(d, rs, n, E, S.blen({VW("r")}), Nat.add(15n, Nat.add(7n, 28n)), out, pos, {H1}, {H2}, last, D.sym_stepc(x, {H2}, out, cap, pos, last, mb), D.sym_stepc(D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, {H2}, out, cap, pos, last, mb), Equal.cong(D.Hd, D.Cd, z => D.sym_stepc(z, {H2}, out, cap, pos, last, mb), x, D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, eX), SR.up(d, rs, n, E, out, pos, {H1}, {H2}, last, S.blen({VW("r1")}), Nat.add(7n, 28n), S.blen({VW("r")}), S.blen(A1), 15n, b1, e1, D.sym_stepc(D.Hd{{Hb.BR(d, rs, n, r1), {H1}, v}}, {H2}, out, cap, pos, last, mb), CPb(U32.is_lt(v, 256), U32.is_eq(v, 256), {G2A}, r1, i1, hV1, {H1}, out, cap, pos, last, mb, v)))

# Exported: code_stepc on a plain reader of a view of at least 180 bits
def CP({G}, {T1}, {T2}, +r: Hb.RS, +hi: {isT("Hb.rinv(r)")}, +hV: {isF("Nat.is_lt(S.blen(" + VW("r") + "), 180n)")}, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +mb: U32) -> {SR(BL(VW("r")), "Nat.add(15n, Nat.add(7n, 28n))", "out", "pos", H1, H2, "last", "D.code_stepc(D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{" + H1 + ", " + H2 + "}, mb)")}:
  CPa({GA}, {T1A}, {T2A}, r, hi, out, cap, pos, last, mb, D.huf_rdec(Hb.BR(d, rs, n, r), {H1}, False{{}}), {{==}}, V6.VDHg({T1A}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, 165n, {{==}}, hV, False{{}}))
""")
print("".join(o).rstrip("\n"))
