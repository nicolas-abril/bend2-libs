#!/usr/bin/env python3
# Writes lrnd.bend: one round's adv (fuel few() = 1) and ch_end (PAR-PLAN.md 10).
import os

PQ = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32"
AQA = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop"
PV = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)"
AV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy"
SP = "(stop - (base << 3n) : U32)"
CH = "Ladvn.chd(cd, d, z, I, N, n, e)"
CP = f"C.on(C.rebase({CH}, e), lim, {SP})"
PCP = f"C.Pp{{{CP}, Ladvn.pq({CP}, base), Ladvn.pat({CP}), Ladvn.pgo({CP})}}"

def cia(G, m):
    return f"K, d, z, I, N, n, eof, e, lim, Q, out, Wb, {G}, {m}"

def ci(c, G="G", m="m"):
    return f"Lr.CI({c}, {c}, {c}, {cia(G, m)})"

def advx(f, c):
    return f"C.adv({f}, C.adv_go(C.place({c}, base), stop), lim, e, stop, base)"

def L(c, G="G"):
    return f"Nat.add(Lr.cps({c}), Pk.lenn({G}))"

def aq(t):
    return "Ladvn.AQ(" + ", ".join([t] * 7) + f", {AQA})"

def aq1(t, c):
    return "AQ1(" + ", ".join([t] * 8) + f", {c}, {AQA}, G, m)"

def ppt(c):
    return f"C.Pp{{{c}, Ladvn.pq({c}, base), Ladvn.pat({c}), True{{}}}}"

def dd(c):
    return f"Bool.and(Ladvn.pat({c}), U32.is_le(stop, Ladvn.pq({c}, base)))"

out = []
w = out.append

w(f"""# One round's adv (fuel few() = 1) and ch_end (PAR-PLAN.md 10). Written by
# gen_lrnd.py.
# ONE: from a chain c with CI that is not stk, adv with fuel 1 gives
# place(c', base) for a chain c' with CI (some G2, m2), not stk, that is done
# at stop or has made progress: m2 + L(c) < m + L(c') (L = the reader's place
# in its window plus |G|; ONQ's measure).
# CEND: ch_end is ch_if on lplace's dn. RSON: a round at SOn{{stop}}.
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladv.bend as Ladv
import ./lons.bend as On
import ./ladvn.bend as Ladvn

# Statements
# ----------

# Exported: p is the place of its chain, with CI and not stk; it is done at
# stop, or has made progress from c with G and m
def AQ1(p: C.Pp, p2: C.Pp, p3: C.Pp, p4: C.Pp, p5: C.Pp, p6: C.Pp, p7: C.Pp, p8: C.Pp, c: C.Ch, {PQ}, +G: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Lr.CI(Lp.pc(p), Lp.pc(p2), Lp.pc(p3), {cia("G2", "m2")}), _ => Sigma<&2, &2, {{Lp.stk(Lp.pc(p4)) == False{{}} : Bool}}, _ => Sigma<&2, &2, {{p5 == C.place(Lp.pc(p6), base) : C.Pp}}, _ => {{Bool.or(Lp.dn(p8, stop), Nat.is_lt(Nat.add(m2, {L("c")}), Nat.add(m, {L("Lp.pc(p7)", "G2")}))) == True{{}} : Bool}}>>>>>

# Bool
# ----

def ORC(+a: Bool, +b: Bool, +h: {{Bool.or(a, b) == True{{}} : Bool}}) -> {{Bool.or(b, a) == True{{}} : Bool}}:
  match a, b:
    case True{{}}, True{{}}:
      {{==}}
    case True{{}}, False{{}}:
      {{==}}
    case False{{}}, True{{}}:
      {{==}}
    case False{{}}, False{{}}:
      h

# AQ gives AQ1 (done)
def AQT(-p: C.Pp, -c: C.Ch, {PQ}, +G: List<&2, U32>, +m: Nat, +h: {aq("p")}) -> {aq1("p", "c")}:
  match h:
    case (+G2, +h1):
      match h1:
        case (+m2, +h2):
          match h2:
            case (+hci, +h3):
              match h3:
                case (+hd, +h4):
                  match h4:
                    case (+hk, +ep):
                      (G2, (m2, (hci, (hk, (ep, (%Equal.sym(Bool, Lp.dn(p, stop), True{{}}, hd) : {{Bool.or(_, Nat.is_lt(Nat.add(m2, {L("c")}), Nat.add(m, {L("Lp.pc(p)", "G2")}))) == True{{}} : Bool}}; {{==}}))))))

# One step
# --------

# the step taken: adv with no fuel left gives the place of the stepped chain
def ONF1(+cd: Cd2, {PQ}, +G: List<&2, U32>, +m: Nat, +G2: List<&2, U32>, +m2: Nat, +ci2: {ci(CP, "G2", "m2")}, +hk2: {{Lp.stk({CP}) == False{{}} : Bool}}, +hor: {{Bool.or(Nat.is_lt(Nat.add(m2, {L(CH)}), Nat.add(m, {L(CP, "G2")})), Lp.dn(C.place({CP}, base), stop)) == True{{}} : Bool}}) -> {aq1(advx("0n", CP), CH)}:
  +ep = Ladvn.PLG({CP}, base)
  %Equal.sym(C.Pp, C.place({CP}, base), {PCP}, ep) : {aq1("C.adv(0n, C.adv_go(_, stop), lim, e, stop, base)", CH)}
  (G2, (m2, (ci2, (hk2, (Equal.sym(C.Pp, C.place({CP}, base), {PCP}, ep), (%ep : {{Bool.or(Lp.dn(_, stop), Nat.is_lt(Nat.add(m2, {L(CH)}), Nat.add(m, {L(CP, "G2")}))) == True{{}} : Bool}}; ORC(Nat.is_lt(Nat.add(m2, {L(CH)}), Nat.add(m, {L(CP, "G2")})), Lp.dn(C.place({CP}, base), stop), hor)))))))

def ONF(+cd: Cd2, {PV}, +G: List<&2, U32>, +m: Nat, +e1: {{C.place({CH}, base) == {ppt(CH)} : C.Pp}}, +eb: {{{dd(CH)} == False{{}} : Bool}}, r: Sigma<&2, &2, List<&2, U32>, G2 => Ladv.ONP({", ".join([CP]*6)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G2, {L(CH)}, m)>) -> {aq1(advx("1n", CH), CH)}:
  match r:
    case (+G2, +r1):
      match r1:
        case (+onq, +hk2):
          match onq:
            case (+m2, +q1):
              match q1:
                case (+ci2, +hor):
                  %Equal.sym(C.Pp, {advx("1n", CH)}, {advx("0n", CP)}, Ladvn.STEPEQ(0n, cd, {AQA}, e1, eb)) : {aq1("_", CH)}
                  ONF1(cd, {AQA}, G, m, G2, m2, ci2, hk2, hor)

def OND(+cd: Cd2, {PV}, +G: List<&2, U32>, +m: Nat, +hci: {ci(CH)}, +hk: {{Lp.stk({CH}) == False{{}} : Bool}}, +e1: {{C.place({CH}, base) == {ppt(CH)} : C.Pp}}, b: Bool, +eb: {{{dd(CH)} == b : Bool}}) -> {aq1(advx("1n", CH), CH)}:
  match b:
    case True{{}}:
      AQT({advx("1n", CH)}, {CH}, {AQA}, G, m, Ladvn.ADVDT(0n, cd, {AQA}, G, m, hci, hk, e1, eb))
    case False{{}}:
      ONF(cd, {AV}, G, m, e1, eb, On.ONS({AV}, G, m, {CH}, hci, Ladvn.CGO(cd, d, z, I, N, n, e), hk))

def ONE1(-c: C.Ch, {PV}, +G: List<&2, U32>, +m: Nat, +hci: {ci("c")}, +hk: {{Lp.stk(c) == False{{}} : Bool}}, r: Sigma<&2, &2, Bool, t => Ladvn.R2T(t, c, c, c, c, c, c, base, d, z, I, N, n, e)>) -> {aq1(advx("1n", "c"), "c")}:
  match r:
    case (+t, +h):
      match t:
        case True{{}}:
          match h:
            case (+e1, +hg):
              AQT({advx("1n", "c")}, c, {AQA}, G, m, Ladvn.ADVN(1n, c, {AQA}, G, m, hci, hk, e1, hg))
        case False{{}}:
          match h:
            case (+cd, +ec):
              %Equal.sym(C.Ch, c, {CH}, ec) : {aq1(advx("1n", "_"), "_")}
              OND(cd, {AV}, G, m, (%ec : Lr.CI(_, _, _, {cia("G", "m")}); hci), (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hk), Ladvn.PLD(cd, d, z, I, N, n, e, base), {dd(CH)}, {{==}})

# Exported: adv with fuel 1 (few()) from a chain with CI that is not stk
def ONE(c: C.Ch, {PV}, +G: List<&2, U32>, +m: Nat, +hci: {ci("c")}, +hk: {{Lp.stk(c) == False{{}} : Bool}}) -> {aq1(advx("1n", "c"), "c")}:
  ONE1(c, {AV}, G, m, hci, hk, Ladvn.ADVS(c, {AQA}, G, m, hci))

# The round's end
# ---------------

# Exported: ch_end is ch_if on dn
def CEND(p: C.Pp, +base: U32, +stop: U32, t: List<&1, C.Sx>) -> {{C.ch_end(p, base, stop, t) == C.ch_if(Lp.dn(p, stop), Lp.pc(p), base, stop, t) : C.Cr}}:
  match p:
    case C.Pp{{c, +q, +at, +go}}:
      {{==}}

# Exported: a round at SOn{{stop}}: the chain one step on (ONE), then ch_if
def RSON(c: C.Ch, +base: U32, +stop: U32, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat) -> {{C.ch_round(C.Cr{{c, base, Con{{C.SOn{{stop}}, t}}, h}}, fuel, lim, e) == C.ch_if(Lp.dn({advx("1n", "c")}, stop), Lp.pc({advx("1n", "c")}), base, stop, t) : C.Cr}}:
  CEND({advx("1n", "c")}, base, stop, t)
""")

text = "".join(out).replace("Cd2", "Ladvn.Cd")
here = os.path.dirname(os.path.abspath(__file__))
open(os.path.join(here, "lrnd.bend"), "w").write(text)
