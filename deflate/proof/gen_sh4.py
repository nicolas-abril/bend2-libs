#!/usr/bin/env python3
# Writes sh4.bend: soundness S3 (xsd 13), a dynamic header after its
# code-length code (sh2's DOk: wd_clk(True, ..)) on ANY reader view, and
# the S3 summary of a block header from W.sl_head.
# - Y0: sh3's RLS runs the run-length loop; bad, or tokens rle filling
#   exactly HLIT + HDIST lengths; then wdyn's RLLc.eq / RLLc.n, wko's
#   WEND, header's SPLIT and sh2's KOG (on the lengths as the program's
#   arrays hold them, mirrored, no bound needed) give wd_kk(hvalid(lit)
#   && hvalid(dst), ..): bad, or both codes valid. A leading repeat (16)
#   puts 16 first in lit (the loop starts with prev 16), which hvalid
#   rejects: so r16 holds. The result: YOk with exactly wdyn's WDH
#   hypotheses (dbw, nl < 287, r16, the view).
# - S3H: W.sl_head on a view of 81 + wm(F) bits (F >= 320): bad, a stored
#   header (sh1's HSto: SST goes on), a fixed one (HFix), or a dynamic one
#   with WDH's hypotheses (WDH then gives the slice's result).
# Run from deflate/proof: python3 gen_sh4.py > sh4.bend

out = []
w = out.append


def sub(s, **kw):
    for k, v in kw.items():
        s = s.replace("@" + k + "@", v)
    assert "@" not in s.replace("@2", ""), s[s.index("@") - 40:s.index("@") + 40]
    return s


def trans(Ty, a, b, c, p, q):
    return "Equal.trans(%s, %s, %s, %s, %s, %s)" % (Ty, a, b, c, p, q)


def cong(A, B, lam, x, y, p):
    return "Equal.cong(%s, %s, %s, %s, %s, %s)" % (A, B, lam, x, y, p)


def sym(Ty, a, b, p):
    return "Equal.sym(%s, %s, %s, %s)" % (Ty, a, b, p)


def chain(Ty, terms, proofs):
    assert len(terms) == len(proofs) + 1, (len(terms), len(proofs))
    if len(proofs) == 1:
        return proofs[0]
    return trans(Ty, terms[0], terms[1], terms[-1], proofs[0], chain(Ty, terms[1:], proofs[1:]))


def conj(xs):
    if len(xs) == 1:
        return xs[0]
    return "Bool.and(%s, %s)" % (xs[0], conj(xs[1:]))


def mkconj(xs, hs):
    if len(xs) == 1:
        return hs[0]
    return "Arr.BP.and.mk(%s, %s, %s, %s)" % (xs[0], conj(xs[1:]), hs[0], mkconj(xs[1:], hs[1:]))


LB = "List<&2, Bool>"
LU = "List<&2, U32>"
T = "True{}"
F = "False{}"

RDP = ("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, "
       "+rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, "
       "+hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}")
RDA = "d, hd, hd2, rs, hl, n, hn, E, hEd"


def BR(r):
    return "Hb.BR(d, rs, n, %s)" % r


def view(r):
    return "Hb.rview(rs, E, %s)" % r


def blen(v):
    return "S.blen(%s)" % v


def app(a, b):
    return "S.app(%s, %s)" % (a, b)


# the header's numbers, from DOk's fields
tX1, tX2, tX3 = "U32.to_nat(X1)", "U32.to_nat(X2)", "U32.to_nat(X3)"
NLU = "(X1 + 257 : U32)"
NDU = "(X2 + 1 : U32)"
NCU = "(X3 + 4 : U32)"
NL = "U32.to_nat(%s)" % NLU
ND = "U32.to_nat(%s)" % NDU
NC = "U32.to_nat(%s)" % NCU
N = "Nat.add(%s, %s)" % (NL, ND)
TOT = "(%s + %s : U32)" % (NLU, NDU)
FU = "U32.to_nat((%s + 1 : U32))" % TOT
CL = "Hl.mt(Sp.cl_lengths(cs))"
CT = "Hd.ct(%s, 0n, %s, Pk.Zt(5n))" % (NC, CL)
ACT = "Arr.AR.toArr(%s)" % CT
HFc = "Hb.HF(%s, %s, 19)" % (CT, CL)
TBAc = "5n, %s, %s, 19, Q, hQ, htc" % (CT, CL)
REST = "%s, %s, out, pos, fin" % (NLU, NDU)
A0 = "Arr.AR.toArr(Hh.Tr(9n, []))"
ST0 = "D.Dl{D.Dy{%s, %s, 0, %s, 16}, %s, True{}}" % (BR("rr"), A0, TOT, HFc)
LOOP = "W.wd_end(D.rl_loopc(%s, %s), %s)" % (FU, ST0, REST)
CLK = "W.wd_clk(True{}, %s, %s, %s, %s, out, pos, fin)" % (ACT, BR("rr"), NLU, NDU)

# the loop's tokens and lengths
AS = "Hd.ann(rle)"
A16 = "Hd.rldA(%s, 16)" % AS
S16 = "Hd.rlS(%s, [], 16)" % AS
T9 = "Hh.Tr(9n, %s)" % S16
SPF = "Hh.spf(%s, 9n, %s, [], %s)" % (ND, T9, NL)
DT = "Hh.Tr(5n, %s)" % SPF
SEGL = "Hh.seg(9n, %s, 0n, %s)" % (T9, NL)
SEGD = "Hh.seg(9n, %s, %s, %s)" % (T9, NL, ND)
LIT = "Hl.mt(%s)" % SEGL
DST = "Hl.mt(%s)" % SEGD
BRf = BR("Hd.rlR(%s, rs, %s, rr)" % (AS, CL))
HVL = "S.hvalid(%s, Q)" % LIT
HVD = "S.hvalid(%s, Q)" % DST
KK = lambda b: "W.wd_kk(%s, Arr.AR.toArr(%s), Arr.AR.toArr(%s), %s, %s)" % (b, T9, DT, BRf, REST)

B1 = "S.bitsn(5n, X1)"
B2 = "S.bitsn(5n, X2)"
B3 = "S.bitsn(4n, X3)"
FC = "Cs.fcat(cs)"


def VF(b1, b2, b3, f, r):
    return app(b1, app(b2, app(b3, app(f, r))))


# the dynamic header's hypotheses as wdyn's WDH takes them (view after the
# three block-type bits)
def WV(nl, nd, nc, cl, rle, rest):
    return VF("S.bitsn(5n, U32.from_nat(Nat.sub(%s, 257n)))" % nl, "S.bitsn(5n, U32.from_nat(Nat.sub(%s, 1n)))" % nd,
              "S.bitsn(4n, U32.from_nat(Nat.sub(%s, 4n)))" % nc, "St.enccl(%s, 0n, %s)" % (nc, cl), app("St.encr(%s, %s)" % (cl, rle), rest))


w("""# Soundness S3 (xsd 13): a dynamic header after its code-length code, on
# ANY reader view (sh2's DOk ends in W.wd_clk(True, ..)), and the S3
# summary of a block header (W.sl_head).
# - Y0: the run-length loop (sh3's RLS) is bad, or tokens rle fill exactly
#   HLIT + HDIST lengths; then the program splits them (lit, dst as its
#   arrays hold them) and checks both codes (sh2's KOG on mirrored
#   lengths): bad, or both valid. The loop starts with prev 16, so a
#   leading repeat puts 16 first in lit, which hvalid rejects: r16 holds.
#   YOk carries exactly wdyn's WDH hypotheses (dbw, nl < 287, r16, the
#   view), and WDH gives the slice's result from them.
# - S3H: W.sl_head on a view of 81 + wm(F) bits, F >= 320: bad, stored
#   (sh1's HSto; sh1's SST goes on), fixed (HFix) or dynamic with WDH's
#   hypotheses.
# Generated by gen_sh4.py.
import Base
import ./spec.bend as S
import ../SPEC.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./hufflens.bend as Hl
import ./hcnt.bend as K
import ./htab.bend as T
import ./tables.bend as Tb
import ./header.bend as Hh
import ./hblock.bend as Hb
import ./hdyn.bend as Hd
import ./wko.bend as Ko
import ./wdyn.bend as Wd
import ./cs8.bend as Cs
import ./sf1.bend as Sf1
import ./sv6.bend as V6
import ./sh1.bend as Sh1
import ./sh2.bend as Sh2
import ./sh3.bend as Sh3
import ../deflate.bend as D
import ../window.bend as W

# Small facts
# -----------

def mt.len(+xs: List<&2, U32>) -> {S.lenl(Hl.mt(xs)) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.lenl(Hl.mt(t)), Pk.lenn(t), mt.len(t))

def LU.mt(+xs: List<&2, U32>) -> {Hd.LU(Hl.mt(xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, Con{U32.from_nat(U32.to_nat(x)), Hd.LU(Hl.mt(t))}, Con{x, Hd.LU(Hl.mt(t))}, Con{x, t}, Equal.cong(U32, List<&2, U32>, u => Con{u, Hd.LU(Hl.mt(t))}, U32.from_nat(U32.to_nat(x)), x, Nt.fn.tn(x)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, Hd.LU(Hl.mt(t)), t, LU.mt(t)))

def lueq.refl(+xs: List<&2, U32>) -> {Hd.lueq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_eq(x, x), Hd.lueq(t, t), Nt.ueqr(x), lueq.refl(t))

def sub0(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+k):
      {==}

# the lengths an array holds, read back, mirror it (no bound on them)
def SMN(+d: Nat, +t: Arr.D.BT, k: Nat, +j: Nat) -> {K.mirr(d, t, Hl.mt(Hh.seg_(d, t, k, j)), j) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+m):
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(d, t, j)), U32.to_nat(Arr.AR.A.at(d, t, j))), K.mirr(d, t, Hl.mt(Hh.seg_(d, t, m, 1n+j)), 1n+j), Hb.eqb(U32.to_nat(Arr.AR.A.at(d, t, j)), U32.to_nat(Arr.AR.A.at(d, t, j)), {==}), SMN(d, t, m, 1n+j))

# the code-length table is a perfect tree
def ct.perf(j: Nat, +i: Nat, +cl: List<&2, Nat>, +Tt: Arr.D.BT, +hT: {Arr.AR.perf(5n, Tt) == True{} : Bool}) -> {Arr.AR.perf(5n, Hd.ct(j, i, cl, Tt)) == True{} : Bool}:
  match j:
    case 0n:
      hT
    case 1n+(+p):
      ct.perf(p, 1n+i, cl, Arr.AR.A.put(5n, Tt, U32.to_nat(D.cl_order(U32.from_nat(i))), U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))))), Arr.AR.perf.put(5n, Tt, U32.to_nat(D.cl_order(U32.from_nat(i))), U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i))))), hT))

# a < b <= c
def ltge(a: Nat, b: Nat, c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      Nt.nolt0({Nat.is_lt(a, c) == True{} : Bool}, a, h1)
    case 0n 1n+bp 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+bp 1n+cp:
      {==}
    case 1n+ap 1n+bp 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+ap, 0n) == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp:
      ltge(ap, bp, cp, h1, h2)

# wm grows with the fuel
def wm.le(f: Nat, g: Nat, +h: {Nat.is_lt(f, 1n+g) == True{} : Bool}) -> {Nat.is_lt(Sh3.wm(g), Sh3.wm(f)) == False{} : Bool}:
  match f g:
    case 0n g:
      Sh3.wm.ge(g)
    case 1n+(+p) 0n:
      Nt.nolt0({Nat.is_lt(Sh3.wm(0n), Sh3.wm(1n+p)) == False{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.add(7n, Nat.add(7n, Sh3.wm(q))), Nat.add(7n, Nat.add(7n, Sh3.wm(p)))), Nat.is_lt(Nat.add(7n, Sh3.wm(q)), Nat.add(7n, Sh3.wm(p))), False{}, Arr.V.Lt.sh(7n, Nat.add(7n, Sh3.wm(q)), Nat.add(7n, Sh3.wm(p))),
        Equal.trans(Bool, Nat.is_lt(Nat.add(7n, Sh3.wm(q)), Nat.add(7n, Sh3.wm(p))), Nat.is_lt(Sh3.wm(q), Sh3.wm(p)), False{}, Arr.V.Lt.sh(7n, Sh3.wm(q), Sh3.wm(p)), wm.le(p, q, h)))

# k code-length fields, then R: R keeps what is past 3 k bits
def FR(+cs: List<&2, U32>, +R: List<&2, Bool>, +M: Nat, +h: {Nat.is_lt(S.blen(S.app(Cs.fcat(cs), R)), Sh2.t3(List.length(&2, U32, cs), M)) == False{} : Bool}) -> {Nat.is_lt(S.blen(R), M) == False{} : Bool}:
  match cs:
    case Nil{}:
      h
    case Con{+c, +t}:
      +B = S.bitsn(3n, U32.from_nat(U32.to_nat(c)))
      +e1 = Equal.trans(Nat, S.blen(S.app(S.app(B, Cs.fcat(t)), R)), S.blen(S.app(B, S.app(Cs.fcat(t), R))), Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), S.app(S.app(B, Cs.fcat(t)), R), S.app(B, S.app(Cs.fcat(t), R)), RB.app.assoc(B, Cs.fcat(t), R)),
        Equal.trans(Nat, S.blen(S.app(B, S.app(Cs.fcat(t), R))), Nat.add(S.blen(B), S.blen(S.app(Cs.fcat(t), R))), Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), RB.app.len(B, S.app(Cs.fcat(t), R)), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(S.app(Cs.fcat(t), R))), S.blen(B), 3n, Sh2.blen.bitsn(3n, U32.from_nat(U32.to_nat(c))))))
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), Nat.add(3n, Sh2.t3(List.length(&2, U32, t), M))), Nat.is_lt(S.blen(S.app(S.app(B, Cs.fcat(t)), R)), Sh2.t3(1n+List.length(&2, U32, t), M)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(3n, Sh2.t3(List.length(&2, U32, t), M))), Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), S.blen(S.app(S.app(B, Cs.fcat(t)), R)), Equal.sym(Nat, S.blen(S.app(S.app(B, Cs.fcat(t)), R)), Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), e1)), h)
      FR(t, R, M, Equal.trans(Bool, Nat.is_lt(S.blen(S.app(Cs.fcat(t), R)), Sh2.t3(List.length(&2, U32, t), M)), Nat.is_lt(Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), Nat.add(3n, Sh2.t3(List.length(&2, U32, t), M))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(3n, S.blen(S.app(Cs.fcat(t), R))), Nat.add(3n, Sh2.t3(List.length(&2, U32, t), M))), Nat.is_lt(S.blen(S.app(Cs.fcat(t), R)), Sh2.t3(List.length(&2, U32, t), M)), Arr.V.Lt.sh(3n, S.blen(S.app(Cs.fcat(t), R)), Sh2.t3(List.length(&2, U32, t), M))), h1))

# the first k bits of a view of length >= k + M leave >= M (k a bitsn)
def BR1(+k: Nat, +v: U32, +X: List<&2, Bool>, +M: Nat, +h: {Nat.is_lt(S.blen(S.app(S.bitsn(k, v), X)), Nat.add(k, M)) == False{} : Bool}) -> {Nat.is_lt(S.blen(X), M) == False{} : Bool}:
  +e = Equal.trans(Nat, S.blen(S.app(S.bitsn(k, v), X)), Nat.add(S.blen(S.bitsn(k, v)), S.blen(X)), Nat.add(k, S.blen(X)), RB.app.len(S.bitsn(k, v), X), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(X)), S.blen(S.bitsn(k, v)), k, Sh2.blen.bitsn(k, v)))
  Equal.trans(Bool, Nat.is_lt(S.blen(X), M), Nat.is_lt(Nat.add(k, S.blen(X)), Nat.add(k, M)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(k, S.blen(X)), Nat.add(k, M)), Nat.is_lt(S.blen(X), M), Arr.V.Lt.sh(k, S.blen(X), M)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(k, S.blen(X)), Nat.add(k, M)), Nat.is_lt(S.blen(S.app(S.bitsn(k, v), X)), Nat.add(k, M)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(k, M)), Nat.add(k, S.blen(X)), S.blen(S.app(S.bitsn(k, v), X)), Equal.sym(Nat, S.blen(S.app(S.bitsn(k, v), X)), Nat.add(k, S.blen(X)), e)), h))

# three leading bits off two equal views
def dr3(+l: List<&2, Bool>) -> List<&2, Bool>:
  match l:
    case Con{+a, +t}:
      match t:
        case Con{+b, +u}:
          match u:
            case Con{+c, +v}:
              v
            case Nil{}:
              []
        case Nil{}:
          []
    case Nil{}:
      []

def dr3.eq(+a: Bool, +b: Bool, +c: Bool, +v: U32, +X: List<&2, Bool>, +Y: List<&2, Bool>, +h: {S.app([a, b, c], X) == S.app(S.bitsn(3n, v), Y) : List<&2, Bool>}) -> {X == Y : List<&2, Bool>}:
  Equal.cong(List<&2, Bool>, List<&2, Bool>, z => dr3(z), S.app([a, b, c], X), S.app(S.bitsn(3n, v), Y), h)
""")

# ---------------------------------------------------------------- r16
RA16 = "Hd.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}"
RWA = "Hd.rwA(cl, %s)" % RA16
RWQ = "Hd.rwL(cl, Hd.ann(q))"
P1 = "Hd.bq(U32.is_lt(s, 16), U32.is_lt(s, 16))"
P2 = "Hd.bq(U32.is_eq(s, 16), U32.is_eq(s, 16))"
P3 = "Hd.bq(U32.is_eq(s, 17), U32.is_eq(s, 17))"
LV = "Hb.live(cl, U32.to_nat(s))"
XW = lambda c1, c2: "Hd.xw(%s, %s, U32.is_eq(s, 17), s, x)" % (c1, c2)
REP = "Hh.napp(Hh.rep(U32.to_nat((3 + x : U32)), 16), Hd.rldA(Hd.ann(q), 16))"
REPA = "Hh.napp(Hh.rep(Nat.add(U32.to_nat(3), U32.to_nat(x)), 16), Hd.rldA(Hd.ann(q), 16))"
CON16 = "Con{16, Hh.napp(Hh.rep(Nat.add(2n, U32.to_nat(x)), 16), Hd.rldA(Hd.ann(q), 16))}"
w(sub("""# A leading repeat (16) is rejected: with prev 16 it puts 16 first in the
# lengths, and the literal lengths' head (a0) is at most 15
def R16c(c: Bool, +s: U32, +x: U32, +q: List<&2, St.Rt>, +cl: List<&2, Nat>, +hc: {U32.is_eq(s, 16) == c : Bool}, +hw: {Hd.rwL(cl, Con{@RA@, Hd.ann(q)}) == True{} : Bool}, +a0: U32, +B: List<&2, U32>, +he: {Con{a0, B} == Hd.rldA(Con{@RA@, Hd.ann(q)}, 16) : List<&2, U32>}, +h15: {Nat.is_le(U32.to_nat(a0), 15n) == True{} : Bool}) -> {Bool.not(c) == True{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +es = Tb.ueq(s, 16, hc)
      +h1 = Equal.trans(Bool, U32.is_lt(s, 16), U32.is_lt(16, 16), False{}, Equal.cong(U32, Bool, z => U32.is_lt(z, 16), s, 16, es), {==})
      +hwa = Arr.BP.and.l(@RWA@, @RWQ@, hw)
      +w2 = Arr.BP.and.r(@P1@, Bool.and(@P2@, Bool.and(@P3@, Bool.and(@LV@, @XW0@))), hwa)
      +w3 = Arr.BP.and.r(@P2@, Bool.and(@P3@, Bool.and(@LV@, @XW0@)), w2)
      +w4 = Arr.BP.and.r(@P3@, Bool.and(@LV@, @XW0@), w3)
      +w5 = Arr.BP.and.r(@LV@, @XW0@, w4)
      +hx = Equal.trans(Bool, @XW2@, @XW0@, True{}, Equal.trans(Bool, @XW2@, @XW1@, @XW0@, Equal.cong(Bool, Bool, z => Hd.xw(False{}, z, U32.is_eq(s, 17), s, x), True{}, U32.is_eq(s, 16), Equal.sym(Bool, U32.is_eq(s, 16), True{}, hc)), Equal.cong(Bool, Bool, z => Hd.xw(z, U32.is_eq(s, 16), U32.is_eq(s, 17), s, x), False{}, U32.is_lt(s, 16), Equal.sym(Bool, U32.is_lt(s, 16), False{}, h1))), w5)
      +ex = Hd.sm8(3, x, 4n, hx, {==})
      +er = Equal.trans(List<&2, U32>, Hd.rldA(Con{@RA@, Hd.ann(q)}, 16), @REP@, @CON16@, Sh3.rldA.c16(s, x, Hd.ann(q), 16, h1, hc), Equal.cong(Nat, List<&2, U32>, z => Hh.napp(Hh.rep(z, 16), Hd.rldA(Hd.ann(q), 16)), U32.to_nat((3 + x : U32)), Nat.add(U32.to_nat(3), U32.to_nat(x)), ex))
      +ea = Equal.cong(List<&2, U32>, U32, z => Hd.hdU(z), Con{a0, B}, @CON16@, Equal.trans(List<&2, U32>, Con{a0, B}, Hd.rldA(Con{@RA@, Hd.ann(q)}, 16), @CON16@, he, er))
      Arr.C1.Bool.clash.ft({Bool.not(True{}) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(U32.to_nat(a0), 15n), True{}, Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), 15n), 16, a0, Equal.sym(U32, a0, 16, ea)), h15))

def R16G(+cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +hw: {Hd.rwL(cl, Hd.ann(rle)) == True{} : Bool}, +a0: U32, +B: List<&2, U32>, +he: {Con{a0, B} == Hd.rldA(Hd.ann(rle), 16) : List<&2, U32>}, +h15: {Nat.is_le(U32.to_nat(a0), 15n) == True{} : Bool}) -> {St.r16(rle) == True{} : Bool}:
  match rle:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.Rt{+s, +x}:
          R16c(U32.is_eq(s, 16), s, x, q, cl, {==}, hw, a0, B, he, h15)
""", RA=RA16, RWA=RWA, RWQ=RWQ, P1=P1, P2=P2, P3=P3, LV=LV, XW0=XW("U32.is_lt(s, 16)", "U32.is_eq(s, 16)"),
         XW1=XW(F, "U32.is_eq(s, 16)"), XW2=XW(F, T), REP=REP, CON16=CON16))

# ---------------------------------------------------------------- the answer
YHT = "YH<V, Q, out, pos, %s>"
w(sub("""# A dynamic header after its code-length code: bad, or exactly wdyn's WDH
# hypotheses (V the view after the block's three bits)
type YH<-V: List<&2, Bool>, -Q: Nat, -out: Array<U32>, -pos: U32, -x: W.Wz> is Type:
  YBad{br: D.Br, he: {x == W.bad(br, out, pos) : W.Wz}}
  YOk{nl: Nat, nd: Nat, nc: Nat, cl: List<&2, Nat>, rle: List<&2, St.Rt>, lit: List<&2, Nat>, dst: List<&2, Nat>, rest: List<&2, Bool>, hR: {Nat.is_lt(S.blen(rest), 128n) == False{} : Bool}, hv: {V == @WV@ : List<&2, Bool>}, hwd: {Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}, h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, hr16: {St.r16(rle) == True{} : Bool}}

def YH.tr(-V: List<&2, Bool>, -Q: Nat, -out: Array<U32>, +pos: U32, -x: W.Wz, -y: W.Wz, +e: {x == y : W.Wz}, h: YH<V, Q, out, pos, y>) -> YH<V, Q, out, pos, x>:
  match h:
    case YBad{br, +he}:
      YBad{br, Equal.trans(W.Wz, x, y, W.bad(br, out, pos), e, he)}
    case YOk{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +rest, +hR, +hv, +hwd, +h287, +hr16}:
      YOk{nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd, h287, hr16}
""", WV=WV("nl", "nd", "nc", "cl", "rle", "rest")))

# ---------------------------------------------------------------- the facts
# parameters every step after the code-length code carries
FP = sub("""@RDP@, +rr: Hb.RS, +hi: {Hb.rinv(rr) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +X1: U32, +X2: U32, +X3: U32, +cs: List<&2, U32>, -V: List<&2, Bool>, +R: List<&2, Bool>, +hvV: {V == @VF@ : List<&2, Bool>}, +hr: {Hb.rview(rs, E, rr) == R : List<&2, Bool>}, -out: Array<U32>, +pos: U32, +fin: Bool, +htc: {Hb.tbv(5n, @CT@, @CL@, 19, Q) == True{} : Bool}, +h19: {Nat.is_eq(S.lenl(@CL@), 19n) == True{} : Bool}, +h8: {Hd.all8(@CL@) == True{} : Bool}, +hclz: {Hd.clz(Nat.sub(19n, @NC@), @NC@, @CL@) == True{} : Bool}, +hvcl: {S.hvalid(@CL@, Q) == True{} : Bool}, +ecl: {St.enccl(@NC@, 0n, @CL@) == Cs.fcat(cs) : List<&2, Bool>}, +h3c: {Nat.is_lt(3n, @NC@) == True{} : Bool}, +h20: {Nat.is_lt(@NC@, 20n) == True{} : Bool}, +eNL: {@NL@ == Nat.add(257n, U32.to_nat(X1)) : Nat}, +eND: {@ND@ == 1n+U32.to_nat(X2) : Nat}, +eNC: {@NC@ == Nat.add(4n, U32.to_nat(X3)) : Nat}, +hNL: {Nat.is_lt(@NL@, 287n) == True{} : Bool}, +hND: {Nat.is_lt(@ND@, 33n) == True{} : Bool}, +htU: {U32.to_nat(@TOT@) == @N@ : Nat}, +hN9: {Nat.is_lt(@N@, Arr.AR.P2(9n)) == True{} : Bool}, +eFU: {@FU@ == 1n+@N@ : Nat}, +hm0: {Nat.is_lt(0n, @N@) == True{} : Bool}""",
         RDP=RDP, VF=VF(B1, B2, B3, FC, "R"), CT=CT, CL=CL, NC=NC, NL=NL, ND=ND, TOT=TOT, N=N, FU=FU)
FA = "%s, rr, hi, Q, hQ, X1, X2, X3, cs, V, R, hvV, hr, out, pos, fin, htc, h19, h8, hclz, hvcl, ecl, h3c, h20, eNL, eND, eNC, hNL, hND, htU, hN9, eFU, hm0" % RDA

ROKP = "+rle: List<&2, St.Rt>, +R2: List<&2, Bool>, +hw: {Hd.rwL(%s, %s) == True{} : Bool}, +hR2: {Nat.is_lt(S.blen(R2), 128n) == False{} : Bool}, +hv2: {Hb.rview(rs, E, rr) == S.app(Hd.encA(%s, %s), R2) : List<&2, Bool>}" % (CL, AS, CL, AS)
ROKA = "rle, R2, hw, hR2, hv2"
SEGP = "+hlen: {Pk.lenn(%s) == %s : Nat}, +sAll: {Hh.seg(9n, %s, 0n, %s) == %s : List<&2, U32>}" % (A16, N, T9, N, A16)
SEGA = "hlen, sAll"

# --- the good case: WDH's hypotheses
eLL = trans("Nat", "S.lenl(%s)" % LIT, "Pk.lenn(%s)" % SEGL, NL, "mt.len(%s)" % SEGL, "Hd.seg.len(%s, 9n, %s, 0n)" % (NL, T9))
eLD = trans("Nat", "S.lenl(%s)" % DST, "Pk.lenn(%s)" % SEGD, ND, "mt.len(%s)" % SEGD, "Hd.seg.len(%s, 9n, %s, %s)" % (ND, T9, NL))
# the lengths: rld(rtks rle, 0) = lit ++ dst
SEGL0 = "Hh.seg(9n, %s, 0n, %s)" % (T9, NL)
HQ = chain(LU, ["Hh.rld(Hd.rtks(rle), 0)", "Hd.rldA(%s, 0)" % AS, A16, "Hh.seg(9n, %s, 0n, %s)" % (T9, N),
                "Hh.napp(%s, %s)" % (SEGL0, SEGD), "Hh.napp(Hd.LU(%s), %s)" % (LIT, SEGD), "Hh.napp(Hd.LU(%s), Hd.LU(%s))" % (LIT, DST)], [
    sym(LU, "Hd.rldA(%s, 0)" % AS, "Hh.rld(Hd.rtks(rle), 0)", "Hd.rldA.ann(rle, 0)"),
    sym(LU, A16, "Hd.rldA(%s, 0)" % AS, "Ko.R16A(rle, hr16)"),
    sym(LU, "Hh.seg(9n, %s, 0n, %s)" % (T9, N), A16, "sAll"),
    "Hh.seg.app(9n, %s, %s, 0n, %s)" % (T9, NL, ND),
    cong(LU, LU, "z => Hh.napp(z, %s)" % SEGD, SEGL0, "Hd.LU(%s)" % LIT, sym(LU, "Hd.LU(%s)" % LIT, SEGL0, "LU.mt(%s)" % SEGL0)),
    cong(LU, LU, "z => Hh.napp(Hd.LU(%s), z)" % LIT, SEGD, "Hd.LU(%s)" % DST, sym(LU, "Hd.LU(%s)" % DST, SEGD, "LU.mt(%s)" % SEGD))])
QL = "Hd.lueq(Hh.rld(Hd.rtks(rle), 0), Hh.napp(Hd.LU(%s), Hd.LU(%s)))" % (LIT, DST)
HQL = trans("Bool", QL, "Hd.lueq(Hh.napp(Hd.LU(%s), Hd.LU(%s)), Hh.napp(Hd.LU(%s), Hd.LU(%s)))" % (LIT, DST, LIT, DST), T,
            cong(LU, "Bool", "z => Hd.lueq(z, Hh.napp(Hd.LU(%s), Hd.LU(%s)))" % (LIT, DST), "Hh.rld(Hd.rtks(rle), 0)", "Hh.napp(Hd.LU(%s), Hd.LU(%s))" % (LIT, DST), "hq"),
            "lueq.refl(Hh.napp(Hd.LU(%s), Hd.LU(%s)))" % (LIT, DST))
DBW = ["Nat.is_lt(256n, %s)" % NL, "Nat.is_lt(%s, 289n)" % NL, "Nat.is_lt(0n, %s)" % ND, "Nat.is_lt(%s, 33n)" % ND, "Nat.is_lt(3n, %s)" % NC,
       "Nat.is_lt(%s, 20n)" % NC, "Nat.is_eq(S.lenl(%s), 19n)" % CL, "Hd.all8(%s)" % CL, "Hd.clz(Nat.sub(19n, %s), %s, %s)" % (NC, NC, CL),
       "S.hvalid(%s, Q)" % CL, "Nat.is_eq(S.lenl(%s), %s)" % (LIT, NL), "Nat.is_eq(S.lenl(%s), %s)" % (DST, ND), HVL, HVD,
       "Hd.rwL(%s, %s)" % (CL, AS), QL]
DBWP = [trans("Bool", "Nat.is_lt(256n, %s)" % NL, "Nat.is_lt(256n, Nat.add(257n, %s))" % tX1, T, cong("Nat", "Bool", "z => Nat.is_lt(256n, z)", NL, "Nat.add(257n, %s)" % tX1, "eNL"), "{==}"),
        "Arr.BP.lt.trans(%s, 287n, 289n, hNL, {==})" % NL,
        trans("Bool", "Nat.is_lt(0n, %s)" % ND, "Nat.is_lt(0n, 1n+%s)" % tX2, T, cong("Nat", "Bool", "z => Nat.is_lt(0n, z)", ND, "1n+%s" % tX2, "eND"), "{==}"),
        "hND", "h3c", "h20", "h19", "h8", "hclz", "hvcl",
        "Hb.eqb(S.lenl(%s), %s, %s)" % (LIT, NL, eLL), "Hb.eqb(S.lenl(%s), %s, %s)" % (DST, ND, eLD), "hL", "hD", "hw", HQL]
HWD = mkconj(DBW, DBWP)
# the view: V = WDH's form
WVt = WV(NL, ND, NC, CL, "rle", "R2")
fX = lambda e, k: "U32.from_nat(Nat.sub(%s, %s))" % (e, k)
V0 = VF(B1, B2, B3, FC, "R")
V1 = VF(B1, B2, B3, FC, app("St.encr(%s, rle)" % CL, "R2"))
V2 = VF(B1, B2, B3, "St.enccl(%s, 0n, %s)" % (NC, CL), app("St.encr(%s, rle)" % CL, "R2"))
V3 = VF("S.bitsn(5n, %s)" % fX(NL, "257n"), B2, B3, "St.enccl(%s, 0n, %s)" % (NC, CL), app("St.encr(%s, rle)" % CL, "R2"))
V4 = VF("S.bitsn(5n, %s)" % fX(NL, "257n"), "S.bitsn(5n, %s)" % fX(ND, "1n"), B3, "St.enccl(%s, 0n, %s)" % (NC, CL), app("St.encr(%s, rle)" % CL, "R2"))
ERR = chain(LB, ["R", view("rr"), app("Hd.encA(%s, %s)" % (CL, AS), "R2"), app("St.encr(%s, rle)" % CL, "R2")], [
    sym(LB, view("rr"), "R", "hr"), "hv2", cong(LB, LB, "z => S.app(z, R2)", "Hd.encA(%s, %s)" % (CL, AS), "St.encr(%s, rle)" % CL, "Hd.encA.ann(%s, rle)" % CL)])
def eXk(X, tX, e, k, kk, he):
    return chain("U32", [X, "U32.from_nat(%s)" % tX, "U32.from_nat(Nat.sub(%s, 0n))" % tX, fX(e, k)], [
        sym("U32", "U32.from_nat(%s)" % tX, X, "Nt.fn.tn(%s)" % X),
        cong("Nat", "U32", "z => U32.from_nat(z)", tX, "Nat.sub(%s, 0n)" % tX, sym("Nat", "Nat.sub(%s, 0n)" % tX, tX, "sub0(%s)" % tX)),
        cong("Nat", "U32", "z => U32.from_nat(Nat.sub(z, %s))" % k, kk, e, sym("Nat", e, kk, he))])


eX1 = eXk("X1", tX1, NL, "257n", "Nat.add(257n, %s)" % tX1, "eNL")
eX2 = eXk("X2", tX2, ND, "1n", "1n+%s" % tX2, "eND")
eX3 = eXk("X3", tX3, NC, "4n", "Nat.add(4n, %s)" % tX3, "eNC")
HVW = chain(LB, ["V", V0, V1, V2, V3, V4, WVt], [
    "hvV",
    cong(LB, LB, "z => %s" % VF(B1, B2, B3, FC, "z"), "R", app("St.encr(%s, rle)" % CL, "R2"), ERR),
    cong(LB, LB, "z => %s" % VF(B1, B2, B3, "z", app("St.encr(%s, rle)" % CL, "R2")), FC, "St.enccl(%s, 0n, %s)" % (NC, CL), sym(LB, "St.enccl(%s, 0n, %s)" % (NC, CL), FC, "ecl")),
    cong("U32", LB, "z => %s" % VF("S.bitsn(5n, z)", B2, B3, "St.enccl(%s, 0n, %s)" % (NC, CL), app("St.encr(%s, rle)" % CL, "R2")), "X1", fX(NL, "257n"), eX1),
    cong("U32", LB, "z => %s" % VF("S.bitsn(5n, %s)" % fX(NL, "257n"), "S.bitsn(5n, z)", B3, "St.enccl(%s, 0n, %s)" % (NC, CL), app("St.encr(%s, rle)" % CL, "R2")), "X2", fX(ND, "1n"), eX2),
    cong("U32", LB, "z => %s" % VF("S.bitsn(5n, %s)" % fX(NL, "257n"), "S.bitsn(5n, %s)" % fX(ND, "1n"), "S.bitsn(4n, z)", "St.enccl(%s, 0n, %s)" % (NC, CL), app("St.encr(%s, rle)" % CL, "R2")), "X3", fX(NC, "4n"), eX3)])
# r16: the literal lengths' head
K1 = "Nat.add(256n, %s)" % tX1
SEGK = "Hh.seg_(9n, %s, 1n+%s, 0n)" % (T9, K1)
CONA = "Con{Arr.AR.A.at(9n, %s, 0n), Hh.napp(Hh.seg_(9n, %s, %s, 1n), %s)}" % (T9, T9, K1, SEGD)
HE16 = chain(LU, [CONA, "Hh.napp(%s, %s)" % (SEGK, SEGD), "Hh.napp(%s, %s)" % (SEGL0, SEGD), "Hh.seg(9n, %s, 0n, %s)" % (T9, N), A16], [
    "{==}",
    cong("Nat", LU, "z => Hh.napp(Hh.seg(9n, %s, 0n, z), %s)" % (T9, SEGD), "1n+%s" % K1, NL, sym("Nat", NL, "1n+%s" % K1, "eNL")),
    sym(LU, "Hh.seg(9n, %s, 0n, %s)" % (T9, N), "Hh.napp(%s, %s)" % (SEGL0, SEGD), "Hh.seg.app(9n, %s, %s, 0n, %s)" % (T9, NL, ND)),
    "sAll"])
L15 = "Arr.BP.and.l(S.all_le15(%s), Nat.is_le(S.kraft_go(%s), Q), hL)" % (LIT, LIT)
L15K = trans("Bool", "S.all_le15(Hl.mt(%s))" % SEGK, "S.all_le15(%s)" % LIT, T,
             cong("Nat", "Bool", "z => S.all_le15(Hl.mt(Hh.seg(9n, %s, 0n, z)))" % T9, "1n+%s" % K1, NL, sym("Nat", NL, "1n+%s" % K1, "eNL")), L15)
H15 = "Arr.BP.and.l(Nat.is_le(U32.to_nat(Arr.AR.A.at(9n, %s, 0n)), 15n), S.all_le15(Hl.mt(Hh.seg_(9n, %s, %s, 1n))), %s)" % (T9, T9, K1, L15K)
w(sub("""# The good case: both codes valid
def YK(@FP@, @ROKP@, @SEGP@, +hL: {@HVL@ == True{} : Bool}, +hD: {@HVD@ == True{} : Bool}, -x: W.Wz) -> YH<V, Q, out, pos, x>:
  +hr16 = R16G(@CL@, rle, hw, Arr.AR.A.at(9n, @T9@, 0n), Hh.napp(Hh.seg_(9n, @T9@, @K1@, 1n), @SEGD@), @HE16@, @H15@)
  +hq = @HQ@
  YOk{@NL@, @ND@, @NC@, @CL@, rle, @LIT@, @DST@, R2, hR2, @HVW@, @HWD@, hNL, hr16}

# both codes' checks (bL, bD: hvalid of lit, dst)
def Y3(@FP@, @ROKP@, @SEGP@, bL: Bool, +hL: {@HVL@ == bL : Bool}, bD: Bool, +hD: {@HVD@ == bD : Bool}, -x: W.Wz, +ex: {x == @KK@ : W.Wz}) -> YH<V, Q, out, pos, x>:
  match bL:
    case False{}:
      YBad{@BRf@, ex}
    case True{}:
      match bD:
        case False{}:
          YBad{@BRf@, ex}
        case True{}:
          YK(@FA@, @ROKA@, @SEGA@, hL, hD, x)
""", FP=FP, FA=FA, ROKP=ROKP, ROKA=ROKA, SEGP=SEGP, SEGA=SEGA, HVL=HVL, HVD=HVD, CL=CL, T9=T9, K1=K1, SEGD=SEGD, HE16=HE16, H15=H15,
         HQ=HQ, NL=NL, ND=ND, NC=NC, LIT=LIT, DST=DST, HVW=HVW, HWD=HWD, KK=KK("Bool.and(bL, bD)"), BRf=BRf))

# --- after the loop: the program's lengths, split and checked
RLLA = "%s, %s, %s, %s, rr, hi, [], 0, %s, 16, %s, {==}, htU, hN9, %s, {==}, hlen, hm0, hw, R2, hR2, hv2, hfA" % (FU, AS, TBAc, RDA, TOT, N, A16)
HFA = trans("Bool", "Nat.is_lt(Hd.lenA(%s), %s)" % (AS, FU), "Nat.is_lt(Hd.lenA(%s), 1n+Pk.lenn(%s))" % (AS, A16), T,
            cong("Nat", "Bool", "z => Nat.is_lt(Hd.lenA(%s), z)" % AS, FU, "1n+Pk.lenn(%s)" % A16,
                 trans("Nat", FU, "1n+%s" % N, "1n+Pk.lenn(%s)" % A16, "eFU", cong("Nat", "Nat", "z => 1n+z", N, "Pk.lenn(%s)" % A16, sym("Nat", "Pk.lenn(%s)" % A16, N, "hlen")))),
            "Hd.lenA.le(%s, %s, 16, hw)" % (AS, CL))
NS = chain("Nat", ["Pk.lenn(%s)" % S16, "Nat.add(Pk.lenn(%s), 0n)" % S16, "Pk.lenn(Hh.rrev(%s, []))" % S16, "Pk.lenn(%s)" % A16, N], [
    sym("Nat", "Nat.add(Pk.lenn(%s), 0n)" % S16, "Pk.lenn(%s)" % S16, "Arr.C4.Nat.add_zero(Pk.lenn(%s))" % S16),
    sym("Nat", "Pk.lenn(Hh.rrev(%s, []))" % S16, "Nat.add(Pk.lenn(%s), 0n)" % S16, "Hd.rrev.len(%s, [])" % S16),
    cong(LU, "Nat", "z => Pk.lenn(z)", "Hh.rrev(%s, [])" % S16, A16, "rls"), "hlen"])
SALL = chain(LU, ["Hh.seg(9n, %s, 0n, %s)" % (T9, N), "Hh.seg(9n, %s, 0n, Pk.lenn(%s))" % (T9, S16), "Hh.rrev(%s, [])" % S16, A16], [
    cong("Nat", LU, "z => Hh.seg(9n, %s, 0n, z)" % T9, N, "Pk.lenn(%s)" % S16, sym("Nat", "Pk.lenn(%s)" % S16, N, "nS")),
    "Hh.TRD(9n, %s, %s)" % (S16, trans("Bool", "Nat.is_lt(Pk.lenn(%s), 1n+Arr.AR.P2(9n))" % S16, "Nat.is_lt(%s, 1n+Arr.AR.P2(9n))" % N, T,
                                        cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+Arr.AR.P2(9n))", "Pk.lenn(%s)" % S16, N, "nS"), "Hd.lt.s9(%s, hN9)" % N)),
    "rls"])
hbL = trans("Bool", "Nat.is_lt(S.lenl(%s), 1n+Arr.AR.P2(9n))" % LIT, "Nat.is_lt(%s, 1n+Arr.AR.P2(9n))" % NL, T,
            cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+Arr.AR.P2(9n))", "S.lenl(%s)" % LIT, NL, "eLL"), "Arr.BP.lt.trans(%s, 287n, 1n+Arr.AR.P2(9n), hNL, {==})" % NL)
h512L = "Sh2.ltnl(S.lenl(%s), S.p2(9n), %s)" % (LIT, trans("Bool", "Nat.is_lt(S.lenl(%s), 1n+S.p2(9n))" % LIT, "Nat.is_lt(%s, 1n+S.p2(9n))" % NL, T,
                                                         cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+S.p2(9n))", "S.lenl(%s)" % LIT, NL, "eLL"), "Arr.BP.lt.trans(%s, 287n, 1n+S.p2(9n), hNL, {==})" % NL))
hbD = trans("Bool", "Nat.is_lt(S.lenl(%s), 1n+Arr.AR.P2(5n))" % DST, "Nat.is_lt(%s, 1n+Arr.AR.P2(5n))" % ND, T,
            cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+Arr.AR.P2(5n))", "S.lenl(%s)" % DST, ND, "eLD"), "hND")
h512D = "Sh2.ltnl(S.lenl(%s), S.p2(9n), %s)" % (DST, trans("Bool", "Nat.is_lt(S.lenl(%s), 1n+S.p2(9n))" % DST, "Nat.is_lt(%s, 1n+S.p2(9n))" % ND, T,
                                                         cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+S.p2(9n))", "S.lenl(%s)" % DST, ND, "eLD"), "Arr.BP.lt.trans(%s, 33n, 1n+S.p2(9n), hND, {==})" % ND))
SEG5 = "Hh.seg(5n, %s, 0n, %s)" % (DT, ND)
MD = trans("Bool", "K.mirr(5n, %s, %s, 0n)" % (DT, DST), "K.mirr(5n, %s, Hl.mt(%s), 0n)" % (DT, SEG5), T,
           cong(LU, "Bool", "z => K.mirr(5n, %s, Hl.mt(z), 0n)" % DT, SEGD, SEG5, sym(LU, SEG5, SEGD, "Hh.DIST(9n, %s, %s, %s, hND)" % (T9, NL, ND))),
           "SMN(5n, %s, %s, 0n)" % (DT, ND))
KOGL = "Sh2.KOG(9n, {==}, %s, Hh.Tr.perf(9n, %s), %s, SMN(9n, %s, %s, 0n), Q, hQ, %s, %s, %s, %s)" % (T9, S16, LIT, T9, NL, hbL, h512L, NLU, sym("Nat", "S.lenl(%s)" % LIT, NL, "eLL"))
KOGD = "Sh2.KOG(5n, {==}, %s, Hh.Tr.perf(5n, %s), %s, %s, Q, hQ, %s, %s, %s, %s)" % (DT, SPF, DST, MD, hbD, h512D, NDU, sym("Nat", "S.lenl(%s)" % DST, ND, "eLD"))
SPLIT = "Hh.SPLIT(9n, {==}, %s, Hh.Tr.perf(9n, %s), %s, %s, Hd.lt.s9(%s, hN9), hND)" % (T9, S16, NLU, NDU, N)
A9 = "Arr.AR.toArr(%s)" % T9
A5 = "Arr.AR.toArr(%s)" % DT
EX = chain("W.Wz", [LOOP, "W.wd_tables((%s, %s), %s)" % (BRf, A9, REST),
                    "W.wd_dist(D.split_lens(%s, %s, Array.new(U32, 5n, 0), %s), %s, %s)" % (NDU, A9, NLU, BRf, REST),
                    "W.wd_dist((%s, %s), %s, %s)" % (A9, A5, BRf, REST),
                    "W.wd_kl(D.code_ok(%s, %s), D.code_ok(%s, %s), %s, %s)" % (A9, NLU, A5, NDU, BRf, REST),
                    "W.wd_kl((%s, %s), D.code_ok(%s, %s), %s, %s)" % (A9, HVL, A5, NDU, BRf, REST),
                    "W.wd_kl((%s, %s), (%s, %s), %s, %s)" % (A9, HVL, A5, HVD, BRf, REST),
                    KK("Bool.and(%s, %s)" % (HVL, HVD))], [
    "Ko.WEND(D.rl_loopc(%s, %s), %s, %s, Wd.RLLc.eq(%s, h19), Wd.RLLc.n(%s, h19), %s)" % (FU, ST0, BRf, A9, RLLA, RLLA, REST),
    "{==}",
    cong("Array<U32> & Array<U32>", "W.Wz", "z => W.wd_dist(z, %s, %s)" % (BRf, REST), "D.split_lens(%s, %s, Array.new(U32, 5n, 0), %s)" % (NDU, A9, NLU), "(%s, %s)" % (A9, A5), SPLIT),
    "{==}",
    cong("Array<U32> & Bool", "W.Wz", "z => W.wd_kl(z, D.code_ok(%s, %s), %s, %s)" % (A5, NDU, BRf, REST), "D.code_ok(%s, %s)" % (A9, NLU), "(%s, %s)" % (A9, HVL), KOGL),
    cong("Array<U32> & Bool", "W.Wz", "z => W.wd_kl((%s, %s), z, %s, %s)" % (A9, HVL, BRf, REST), "D.code_ok(%s, %s)" % (A5, NDU), "(%s, %s)" % (A5, HVD), KOGD),
    "{==}"])
w(sub("""# The loop's tokens fill exactly n lengths: the program's lengths, split
# and checked
def Y2(@FP@, @ROKP@, +hnr: {Nat.add(U32.to_nat(0), Pk.lenn(@A16@)) == @N@ : Nat}) -> YH<V, Q, out, pos, @LOOP@>:
  +hlen = Equal.trans(Nat, Pk.lenn(@A16@), Nat.add(U32.to_nat(0), Pk.lenn(@A16@)), @N@, {==}, hnr)
  +hfA = @HFA@
  +rls = Hd.RLL.s(@RLLA@)
  +nS = @NS@
  +sAll = @SALL@
  +eLL = @eLL@
  +eLD = @eLD@
  Y3(@FA@, @ROKA@, @SEGA@, @HVL@, {==}, @HVD@, {==}, @LOOP@, @EX@)

# the loop's answer
def Y1(@FP@, rl: Sh3.RL<@CL@, rs, E, rr, 0, @N@, 16, out, pos, @LOOP@>) -> YH<V, Q, out, pos, @LOOP@>:
  match rl:
    case Sh3.RBad{br, +he}:
      YBad{br, he}
    case Sh3.ROk{+rle, +R2, +hw, +hR2, +hv2, +hnr}:
      Y2(@FA@, @ROKA@, hnr)
""", FP=FP, FA=FA, ROKP=ROKP, ROKA=ROKA, SEGA=SEGA, A16=A16, N=N, LOOP=LOOP, HFA=HFA, RLLA=RLLA, NS=NS, SALL=SALL, eLL=eLL, eLD=eLD,
         HVL=HVL, HVD=HVD, EX=EX, CL=CL))

# --- from DOk's fields
TBV = ["Nat.is_lt(5n, 32n)", "Arr.AR.perf(5n, %s)" % CT, "K.mirr(5n, %s, %s, 0n)" % (CT, CL), "Nat.is_lt(S.lenl(%s), 1n+Arr.AR.P2(5n))" % CL,
       "Nat.is_lt(S.lenl(%s), 1n+Arr.AR.P2(9n))" % CL, "Nat.is_eq(U32.to_nat(19), S.lenl(%s))" % CL, "S.hvalid(%s, Q)" % CL]
H33 = trans("Bool", "Nat.is_lt(S.lenl(%s), 1n+Arr.AR.P2(5n))" % CL, "Nat.is_lt(19n, 1n+Arr.AR.P2(5n))", T, cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+Arr.AR.P2(5n))", "S.lenl(%s)" % CL, "19n", "e19"), "{==}")
H9 = trans("Bool", "Nat.is_lt(S.lenl(%s), 1n+Arr.AR.P2(9n))" % CL, "Nat.is_lt(19n, 1n+Arr.AR.P2(9n))", T, cong("Nat", "Bool", "z => Nat.is_lt(z, 1n+Arr.AR.P2(9n))", "S.lenl(%s)" % CL, "19n", "e19"), "{==}")
EN19 = trans("Nat", "U32.to_nat(19)", "19n", "S.lenl(%s)" % CL, "{==}", sym("Nat", "S.lenl(%s)" % CL, "19n", "e19"))
TBVP = ["{==}", "clp", "hmc", H33, H9, "Hb.eqb(U32.to_nat(19), S.lenl(%s), %s)" % (CL, EN19), "hvcl"]
HTC = mkconj(TBV, TBVP)
EHF = "T.HB(D.KP{}, 5n, {==}, %s, clp, %s, hmc, Arr.BP.and.l(S.all_le15(%s), Nat.is_le(S.kraft_go(%s), Q), hvcl), %s, %s, 19, %s)" % (CT, CL, CL, CL, H33, H9, EN19)
KVD = "Sh3.KVD(%s, h19, h8, %s, rr, hi, Sh3.wm(%s), Sh3.wm.ge(%s), hVF)" % (TBAc, RDA, FU, FU)
HMO = chain("Bool", ["U32.is_lt(0, %s)" % TOT, "Nat.is_lt(U32.to_nat(0), U32.to_nat(%s))" % TOT, "Nat.is_lt(0n, %s)" % N, T], [
    "Arr.AR.u32.lt(0, %s)" % TOT, cong("Nat", "Bool", "z => Nat.is_lt(0n, z)", "U32.to_nat(%s)" % TOT, N, "htU"), "hm0"])
RLS = "Sh3.RLS(%s, h19, h8, %s, %s, %s, htU, hN9, %s, %s, rr, hi, %s, 0, 16, True{}, False{}, %s, hmo, Sh3.ltne(0, %s, hmo), hVF)" % (TBAc, RDA, TOT, N, REST, FU, A0, KVD, TOT)
NEW9 = "D.Dl{D.Dy{%s, Array.new(U32, 9n, 0), 0, %s, 16}, D.huf_build(%s, 19, D.KP{}), True{}}" % (BR("rr"), TOT, ACT)
NEW9b = "D.Dl{D.Dy{%s, %s, 0, %s, 16}, D.huf_build(%s, 19, D.KP{}), True{}}" % (BR("rr"), A0, TOT, ACT)
EXC = chain("W.Wz", [CLK, "W.wd_end(D.rl_loopc(%s, %s), %s)" % (FU, NEW9, REST), "W.wd_end(D.rl_loopc(%s, %s), %s)" % (FU, NEW9b, REST), LOOP], [
    "{==}",
    cong("Array<U32>", "W.Wz", "z => W.wd_end(D.rl_loopc(%s, D.Dl{D.Dy{%s, z, 0, %s, 16}, D.huf_build(%s, 19, D.KP{}), True{}}), %s)" % (FU, BR("rr"), TOT, ACT, REST), "Array.new(U32, 9n, 0)", A0, "Pk.Zt.new(9n)"),
    cong("D.Huf", "W.Wz", "z => W.wd_end(D.rl_loopc(%s, D.Dl{D.Dy{%s, %s, 0, %s, 16}, z, True{}}), %s)" % (FU, BR("rr"), A0, TOT, REST), "D.huf_build(%s, 19, D.KP{})" % ACT, HFc, "ehf")])
w(sub("""# the code-length code's table, the numbers, then the loop
def Y0b(@RDP@, +rr: Hb.RS, +hi: {Hb.rinv(rr) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +X1: U32, +X2: U32, +X3: U32, +cs: List<&2, U32>, -V: List<&2, Bool>, +R: List<&2, Bool>, +hvV: {V == @V0@ : List<&2, Bool>}, +hr: {Hb.rview(rs, E, rr) == R : List<&2, Bool>}, -out: Array<U32>, +pos: U32, +fin: Bool, +h8s: {Cs.lt8s(cs) == True{} : Bool}, +hk: {Sp.code_ok(Sp.cl_lengths(cs)) == True{} : Bool}, +h3c: {Nat.is_lt(3n, @NC@) == True{} : Bool}, +h20: {Nat.is_lt(@NC@, 20n) == True{} : Bool}, +eNL: {@NL@ == Nat.add(257n, U32.to_nat(X1)) : Nat}, +eND: {@ND@ == 1n+U32.to_nat(X2) : Nat}, +eNC: {@NC@ == Nat.add(4n, U32.to_nat(X3)) : Nat}, +hNL: {Nat.is_lt(@NL@, 287n) == True{} : Bool}, +hND: {Nat.is_lt(@ND@, 33n) == True{} : Bool}, +htU: {U32.to_nat(@TOT@) == @N@ : Nat}, +hN9: {Nat.is_lt(@N@, Arr.AR.P2(9n)) == True{} : Bool}, +eFU: {@FU@ == 1n+@N@ : Nat}, +hm0: {Nat.is_lt(0n, @N@) == True{} : Bool}, +F: Nat, +hF: {Nat.is_lt(F, 320n) == False{} : Bool}, +hV: {Nat.is_lt(S.blen(Hb.rview(rs, E, rr)), Nat.add(7n, Sh3.wm(F))) == False{} : Bool}, hdv: Cs.HD(@NC@, cs)) -> YH<V, Q, out, pos, @CLK@>:
  match hdv:
    case (+ecl, r1):
      match r1:
        case (+hclz, +h19):
          +e19 = Pk.eq.true(S.lenl(@CL@), 19n, h19)
          +h8 = Cs.all8.cl(cs, h8s)
          +hn0 = Equal.trans(Bool, Nat.is_lt(512n, S.lenl(@CL@)), Nat.is_lt(512n, 19n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(512n, z), S.lenl(@CL@), 19n, e19), {==})
          +hvcl = Equal.trans(Bool, S.hvalid(@CL@, Q), Sp.code_ok(Sp.cl_lengths(cs)), True{}, Equal.sym(Bool, Sp.code_ok(Sp.cl_lengths(cs)), S.hvalid(@CL@, Q), Sh2.SCO(Sp.cl_lengths(cs), Q, hQ, hn0)), hk)
          +clp = ct.perf(@NC@, 0n, @CL@, Pk.Zt(5n), Pk.Zt.perf(5n))
          +hmc = Hd.MC(@NC@, @CL@, h19, h8, hclz, h20)
          +htc = @HTC@
          +ehf = @EHF@
          +hmo = @HMO@
          +hlt = Equal.trans(Bool, Nat.is_lt(@FU@, 1n+F), Nat.is_lt(1n+@N@, 1n+F), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+F), @FU@, 1n+@N@, eFU), ltge(@N@, 320n, F, Hd.lt.add2(@NL@, @ND@, 287n, 33n, hNL, hND), hF))
          +hVF = V6.GE.tr(S.blen(Hb.rview(rs, E, rr)), Nat.add(7n, Sh3.wm(F)), Nat.add(7n, Sh3.wm(@FU@)), hV, Equal.trans(Bool, Nat.is_lt(Nat.add(7n, Sh3.wm(F)), Nat.add(7n, Sh3.wm(@FU@))), Nat.is_lt(Sh3.wm(F), Sh3.wm(@FU@)), False{}, Arr.V.Lt.sh(7n, Sh3.wm(F), Sh3.wm(@FU@)), wm.le(@FU@, F, hlt)))
          YH.tr(V, Q, out, pos, @CLK@, @LOOP@, @EXC@, Y1(@FA@, @RLS@))
""", RDP=RDP, V0=VF(B1, B2, B3, FC, "R"), NC=NC, NL=NL, ND=ND, TOT=TOT, N=N, FU=FU, CLK=CLK, CL=CL, HTC=HTC, EHF=EHF, HMO=HMO, LOOP=LOOP, EXC=EXC, FA=FA, RLS=RLS))

# Y0: the numbers from DOk's bounds
U29 = trans("Bool", "Nat.is_lt(%s, 30n)" % tX1, "U32.is_lt(X1, 30)", T, sym("Bool", "U32.is_lt(X1, 30)", "Nat.is_lt(%s, 30n)" % tX1, "Arr.AR.u32.lt(X1, 30)"),
            trans("Bool", "U32.is_lt(X1, 30)", "U32.is_le(X1, 29)", T, sym("Bool", "U32.is_le(X1, 29)", "U32.is_lt(X1, 30)", "Sh2.le29(X1)"), "hb"))
w(sub("""# Exported: sh2's DOk fields (the reader rr past the code-length fields;
# V the view after the block's three bits) and a view at rr of 7 + wm(fuel)
# bits (F >= 320 bounds the loop's fuel): bad, or WDH's hypotheses
def Y0(@RDP@, +rr: Hb.RS, +hi: {Hb.rinv(rr) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +X1: U32, +X2: U32, +X3: U32, +cs: List<&2, U32>, -V: List<&2, Bool>, +R: List<&2, Bool>, +hvV: {V == @V0@ : List<&2, Bool>}, +hr: {Hb.rview(rs, E, rr) == R : List<&2, Bool>}, -out: Array<U32>, +pos: U32, +fin: Bool, +hb: {U32.is_le(X1, 29) == True{} : Bool}, +hc: {List.length(&2, U32, cs) == @NC@ : Nat}, +h8s: {Cs.lt8s(cs) == True{} : Bool}, +hk: {Sp.code_ok(Sp.cl_lengths(cs)) == True{} : Bool}, +hx2: {Nat.is_lt(U32.to_nat(X2), 32n) == True{} : Bool}, +hx3: {Nat.is_lt(U32.to_nat(X3), 16n) == True{} : Bool}, +F: Nat, +hF: {Nat.is_lt(F, 320n) == False{} : Bool}, +hV: {Nat.is_lt(S.blen(Hb.rview(rs, E, rr)), Nat.add(7n, Sh3.wm(F))) == False{} : Bool}) -> YH<V, Q, out, pos, @CLK@>:
  +h30 = @U29@
  +eNL = Equal.trans(Nat, @NL@, Nat.add(U32.to_nat(X1), U32.to_nat(257)), Nat.add(257n, U32.to_nat(X1)), Hd.smk(257, X1, 30n, h30, {==}), Arr.C4.Nat.add_comm(U32.to_nat(X1), 257n))
  +eND = Equal.trans(Nat, @ND@, Nat.add(U32.to_nat(X2), U32.to_nat(1)), 1n+U32.to_nat(X2), Hd.smk(1, X2, 32n, hx2, {==}), Arr.C4.Nat.add_comm(U32.to_nat(X2), 1n))
  +eNC = Equal.trans(Nat, @NC@, Nat.add(U32.to_nat(X3), U32.to_nat(4)), Nat.add(4n, U32.to_nat(X3)), Hd.smk(4, X3, 16n, hx3, {==}), Arr.C4.Nat.add_comm(U32.to_nat(X3), 4n))
  +h3c = Equal.trans(Bool, Nat.is_lt(3n, @NC@), Nat.is_lt(3n, Nat.add(4n, U32.to_nat(X3))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(3n, z), @NC@, Nat.add(4n, U32.to_nat(X3)), eNC), {==})
  +h20 = Equal.trans(Bool, Nat.is_lt(@NC@, 20n), Nat.is_lt(Nat.add(4n, U32.to_nat(X3)), 20n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 20n), @NC@, Nat.add(4n, U32.to_nat(X3)), eNC), hx3)
  +hNL = Equal.trans(Bool, Nat.is_lt(@NL@, 287n), Nat.is_lt(Nat.add(257n, U32.to_nat(X1)), Nat.add(257n, 30n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 287n), @NL@, Nat.add(257n, U32.to_nat(X1)), eNL), Equal.trans(Bool, Nat.is_lt(Nat.add(257n, U32.to_nat(X1)), Nat.add(257n, 30n)), Nat.is_lt(U32.to_nat(X1), 30n), True{}, Arr.V.Lt.sh(257n, U32.to_nat(X1), 30n), h30))
  +hND = Equal.trans(Bool, Nat.is_lt(@ND@, 33n), Nat.is_lt(1n+U32.to_nat(X2), 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), @ND@, 1n+U32.to_nat(X2), eND), hx2)
  +hN9 = Arr.BP.lt.trans(@N@, Nat.add(287n, 33n), Arr.AR.P2(9n), Hd.lt.add2(@NL@, @ND@, 287n, 33n, hNL, hND), {==})
  +htU = Sh3.addnw(@NLU@, @NDU@, Arr.BP.lt.trans(@NL@, 287n, Arr.AR.P2(9n), hNL, {==}), Arr.BP.lt.trans(@ND@, 33n, Arr.AR.P2(9n), hND, {==}))
  +hT9 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(@TOT@), Arr.AR.P2(9n)), Nat.is_lt(@N@, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(@TOT@), @N@, htU), hN9)
  +eFU = Equal.trans(Nat, @FU@, 1n+U32.to_nat(@TOT@), 1n+@N@, Sh3.inc9(@TOT@, hT9), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(@TOT@), @N@, htU))
  +h0L = Equal.trans(Bool, Nat.is_lt(0n, @NL@), Nat.is_lt(0n, Nat.add(257n, U32.to_nat(X1))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), @NL@, Nat.add(257n, U32.to_nat(X1)), eNL), {==})
  +hm0 = Hb.pos.add(@NL@, @ND@, h0L)
  Y0b(@RDA@, rr, hi, Q, hQ, X1, X2, X3, cs, V, R, hvV, hr, out, pos, fin, h8s, hk, h3c, h20, eNL, eND, eNC, hNL, hND, htU, hN9, eFU, hm0, F, hF, hV, Cs.hd.dis(cs, @NC@, hc, h3c, h20))
""", RDP=RDP, RDA=RDA, V0=VF(B1, B2, B3, FC, "R"), NC=NC, NL=NL, ND=ND, NLU=NLU, NDU=NDU, TOT=TOT, N=N, FU=FU, CLK=CLK, U29=U29))

# ---------------------------------------------------------------- the summary
R3 = "Hb.rk(rs, 3n, 3n, r)"
XB3 = "U32.and(Rd.mbuf(Rd.mloop(4n, rs, 3n, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))), Rd.mask(3n))"
V3v = view(R3)
M = "Nat.add(7n, Sh3.wm(F))"
SLH = "W.sl_head(True{}, %s, out, pos)" % BR("r")
WH = "W.wd_hlit(D.br_bits(5n, %s), out, pos, fin)" % BR(R3)
w(sub("""# The S3 summary of a block header (r the reader at the header): bad, a
# stored header (sh1's SST goes on from the reader after the three bits), a
# fixed one, or a dynamic one with exactly wdyn's WDH hypotheses
type S3T<-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -r: Hb.RS, -Q: Nat, -out: Array<U32>, -pos: U32, -x: W.Wz> is Type:
  TBad{br: D.Br, he: {x == W.bad(br, out, pos) : W.Wz}}
  TSto{fin: Bool, R: List<&2, Bool>, hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, D.b2u(fin)), R) : List<&2, Bool>}, he: {x == W.wh_stored(D.br_bitsx(16n, D.br_align(@BR3@)), out, pos, fin) : W.Wz}}
  TFix{fin: Bool, R: List<&2, Bool>, hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}}
  TDyn{fin: Bool, nl: Nat, nd: Nat, nc: Nat, cl: List<&2, Nat>, rle: List<&2, St.Rt>, lit: List<&2, Nat>, dst: List<&2, Nat>, rest: List<&2, Bool>, hR: {Nat.is_lt(S.blen(rest), 128n) == False{} : Bool}, hv: {Hb.rview(rs, E, r) == S.app([fin, False{}, True{}], @WV@) : List<&2, Bool>}, hwd: {Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}, h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, hr16: {St.r16(rle) == True{} : Bool}}

# a dynamic header's answer
def S3c(@RDP@, +r: Hb.RS, +Q: Nat, -out: Array<U32>, +pos: U32, +fin: Bool, +R: List<&2, Bool>, +hv: {Hb.rview(rs, E, r) == S.app([fin, False{}, True{}], R) : List<&2, Bool>}, +ev3: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, @XB3@), @V3@) : List<&2, Bool>}, -x: W.Wz, -y: W.Wz, +ex: {x == y : W.Wz}, h: YH<@V3@, Q, out, pos, y>) -> S3T<d, rs, n, E, r, Q, out, pos, x>:
  match h:
    case YBad{br, +he}:
      TBad{br, Equal.trans(W.Wz, x, y, W.bad(br, out, pos), ex, he)}
    case YOk{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +rest, +hR, +hv2, +hwd, +h287, +hr16}:
      +eR = dr3.eq(fin, False{}, True{}, @XB3@, R, @V3@, Equal.trans(List<&2, Bool>, S.app([fin, False{}, True{}], R), Hb.rview(rs, E, r), S.app(S.bitsn(3n, @XB3@), @V3@), Equal.sym(List<&2, Bool>, Hb.rview(rs, E, r), S.app([fin, False{}, True{}], R), hv), ev3))
      TDyn{fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, Equal.trans(List<&2, Bool>, Hb.rview(rs, E, r), S.app([fin, False{}, True{}], R), S.app([fin, False{}, True{}], @WV@), hv, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app([fin, False{}, True{}], z), R, @WV@, Equal.trans(List<&2, Bool>, R, @V3@, @WV@, eR, hv2))), hwd, h287, hr16}

# the header up to the code-length code (sh2's SDH), then Y0
def S3b(@RDP@, +r: Hb.RS, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +F: Nat, +hF: {Nat.is_lt(F, 320n) == False{} : Bool}, +hV3: {Nat.is_lt(S.blen(@V3@), Nat.add(71n, @M@)) == False{} : Bool}, -out: Array<U32>, +pos: U32, +fin: Bool, +R: List<&2, Bool>, +hv: {Hb.rview(rs, E, r) == S.app([fin, False{}, True{}], R) : List<&2, Bool>}, +ev3: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, @XB3@), @V3@) : List<&2, Bool>}, -x: W.Wz, +ex: {x == @WH@ : W.Wz}, dh: Sh2.DH<d, rs, n, E, @V3@, out, pos, fin, @WH@>) -> S3T<d, rs, n, E, r, Q, out, pos, x>:
  match dh:
    case Sh2.DBad{+X, +R1, +hv1, +hb1, +rr, +he1}:
      TBad{@BRrr@, Equal.trans(W.Wz, x, @WH@, W.bad(@BRrr@, out, pos), ex, he1)}
    case Sh2.DKb{+X1, +X2, +X3, +cs, +R1, +hv1, +hb1, +hc, +h8, +hk, +rr, +he1}:
      TBad{@BRrr@, Equal.trans(W.Wz, x, @WH@, W.bad(@BRrr@, out, pos), ex, he1)}
    case Sh2.DOk{+X1, +X2, +X3, +cs, +R1, +hv1, +hb1, +hc, +h8, +hk, +hx2, +hx3, +rr, +hi1, +hr, +hR1, +he1}:
      +eNC = Equal.trans(Nat, @NC@, Nat.add(U32.to_nat(X3), U32.to_nat(4)), Nat.add(4n, U32.to_nat(X3)), Hd.smk(4, X3, 16n, hx3, {==}), Arr.C4.Nat.add_comm(U32.to_nat(X3), 4n))
      +hlc = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, cs), 20n), Nat.is_lt(Nat.add(4n, U32.to_nat(X3)), 20n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 20n), List.length(&2, U32, cs), Nat.add(4n, U32.to_nat(X3)), Equal.trans(Nat, List.length(&2, U32, cs), @NC@, Nat.add(4n, U32.to_nat(X3)), hc, eNC)), hx3)
      +L2 = BR1(5n, X1, @T1@, Nat.add(66n, @M@), Equal.trans(Bool, Nat.is_lt(S.blen(S.app(S.bitsn(5n, X1), @T1@)), Nat.add(71n, @M@)), Nat.is_lt(S.blen(@V3@), Nat.add(71n, @M@)), False{}, Equal.cong(List<&2, Bool>, Bool, z => Nat.is_lt(S.blen(z), Nat.add(71n, @M@)), S.app(S.bitsn(5n, X1), @T1@), @V3@, Equal.sym(List<&2, Bool>, @V3@, S.app(S.bitsn(5n, X1), @T1@), hv1)), hV3))
      +L3 = BR1(5n, X2, @T2@, Nat.add(61n, @M@), L2)
      +L4 = BR1(4n, X3, @T3@, Nat.add(57n, @M@), L3)
      +L5 = FR(cs, R1, @M@, Hl.nl.trans(Sh2.t3(List.length(&2, U32, cs), @M@), Sh2.t3(19n, @M@), S.blen(@T3@), Sh2.T3M(List.length(&2, U32, cs), 19n, @M@, Sh2.ltnl(List.length(&2, U32, cs), 19n, hlc)), L4))
      +hVr = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, rr)), @M@), Nat.is_lt(S.blen(R1), @M@), False{}, Equal.cong(List<&2, Bool>, Bool, z => Nat.is_lt(S.blen(z), @M@), Hb.rview(rs, E, rr), R1, hr), L5)
      S3c(@RDA@, r, Q, out, pos, fin, R, hv, ev3, x, @CLKX@, Equal.trans(W.Wz, x, @WH@, @CLKX@, ex, he1), Y0(@RDA@, rr, hi1, Q, hQ, X1, X2, X3, cs, @V3@, R1, hv1, hr, out, pos, fin, hb1, hc, h8, hk, hx2, hx3, F, hF, hVr))

# the block's three bits (sh1's SHB)
def S3a(@RDP@, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +F: Nat, +hF: {Nat.is_lt(F, 320n) == False{} : Bool}, +i3: {Hb.rinv(@R3@) == True{} : Bool}, +hV3: {Nat.is_lt(S.blen(@V3@), Nat.add(71n, @M@)) == False{} : Bool}, +h199: {Nat.is_lt(S.blen(@V3@), 199n) == False{} : Bool}, +ev3: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, @XB3@), @V3@) : List<&2, Bool>}, -out: Array<U32>, +pos: U32, -x: W.Wz, hb: Sh1.HB<Hb.rview(rs, E, r), @BR3@, out, pos, x>) -> S3T<d, rs, n, E, r, Q, out, pos, x>:
  match hb:
    case Sh1.HBad{+he}:
      TBad{@BR3@, he}
    case Sh1.HSto{+fin, +R, +hR, +hv, +he}:
      TSto{fin, R, hR, hv, he}
    case Sh1.HFix{+fin, +R, +hR, +hv}:
      TFix{fin, R, hR, hv}
    case Sh1.HDyn{+fin, +R, +hR, +hv, +he}:
      S3b(@RDA@, r, Q, hQ, F, hF, hV3, out, pos, fin, R, hv, ev3, x, he, Sh2.SDH(@RDA@, @R3@, i3, h199, out, pos, fin, Q, hQ))

# Exported: a block header on any view of 81 + wm(F) bits, F >= 320 (the
# run-length loop's fuel is at most 320; wm(F) = 128 + 14 F)
def S3H(@RDP@, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +F: Nat, +hF: {Nat.is_lt(F, 320n) == False{} : Bool}, +hV: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), Nat.add(3n, Nat.add(71n, @M@))) == False{} : Bool}, -out: Array<U32>, +pos: U32) -> S3T<d, rs, n, E, r, Q, out, pos, @SLH@>:
  +hM = Hb.ge.add(7n, Sh3.wm(F), 128n, Sh3.wm.ge(F))
  +h131 = V6.GE.tr(S.blen(Hb.rview(rs, E, r)), Nat.add(3n, Nat.add(71n, @M@)), 131n, hV, Equal.trans(Bool, Nat.is_lt(Nat.add(3n, Nat.add(71n, @M@)), Nat.add(3n, Nat.add(71n, 57n))), Nat.is_lt(@M@, 57n), False{}, Equal.trans(Bool, Nat.is_lt(Nat.add(3n, Nat.add(71n, @M@)), Nat.add(3n, Nat.add(71n, 57n))), Nat.is_lt(Nat.add(71n, @M@), Nat.add(71n, 57n)), Nat.is_lt(@M@, 57n), Arr.V.Lt.sh(3n, Nat.add(71n, @M@), Nat.add(71n, 57n)), Arr.V.Lt.sh(71n, @M@, 57n)), V6.GE.tr(@M@, 128n, 57n, hM, {==})))
  +h128 = V6.GE.tr(S.blen(Hb.rview(rs, E, r)), 131n, 128n, h131, {==})
  +i3 = Sh1.SHB.i(@RDA@, r, hi, h131)
  +hV3 = V6.BTA.r(rs, E, r, hi, 3n, {==}, h128, 3n, Nat.add(71n, @M@), {==}, hV)
  +h199 = V6.GE.tr(S.blen(@V3@), Nat.add(71n, @M@), 199n, hV3, Equal.trans(Bool, Nat.is_lt(Nat.add(71n, @M@), Nat.add(71n, 128n)), Nat.is_lt(@M@, 128n), False{}, Arr.V.Lt.sh(71n, @M@, 128n), hM))
  +ev3 = V6.BTA.v(rs, E, r, hi, 3n, {==}, h128)
  S3a(@RDA@, r, hi, Q, hQ, F, hF, i3, hV3, h199, ev3, out, pos, @SLH@, Sh1.SHB(@RDA@, r, hi, h131, out, pos))
""", RDP=RDP, RDA=RDA, BR3=BR(R3), WV=WV("nl", "nd", "nc", "cl", "rle", "rest"), XB3=XB3, V3=V3v, M=M, WH=WH, BRrr=BR("rr"), NC=NC,
      T1=app(B2, app(B3, app(FC, "R1"))), T2=app(B3, app(FC, "R1")), T3=app(FC, "R1"),
      CLKX=CLK, SLH=SLH, R3=R3))

import vgen
txt = "".join(out)
print(vgen.run(txt, vgen.targets(txt), vgen.file_targets("sh1.bend", "Sh1") + vgen.file_targets("sh2.bend", "Sh2") + vgen.file_targets("sh3.bend", "Sh3") + vgen.file_targets("wdyn.bend", "Wd") + vgen.file_targets("hdyn.bend", "Hd") + vgen.file_targets("hblock.bend", "Hb") + vgen.file_targets("sv6.bend", "V6") + vgen.RD), end="")
