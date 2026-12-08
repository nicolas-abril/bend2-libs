#!/usr/bin/env python3
# Generates proof/bln2.bend: the output bound of a nonempty batch at level
# != 0. The chunks of compress(w, dict, n, level, final) are summed as hb6's
# ALBY does (ALBY / TRLd for a batch), except that the last chunk is
# bounded by its length (bln1's LKKL) and the others by Hc + 11 (bln1's
# LKKG); bln0's SUMB / SUBL / FIN close it: 2 out <= 3 N + Cb for Cb > 182
# (BTOT), then on batch_parts (BLNZ).
# usage: python3 proof/gen_bln2.py proof/bln2.bend
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
def src(f):
    return open(os.path.join(HERE, f)).read()

def get(text, name):
    i = text.index("\ndef " + name + "(") + 1
    j = text.find("\n\n", i)
    if j < 0:
        j = len(text.rstrip())
    return text[i:j]

HDN = "+hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}"
kC = "Nat.mul(U32.to_nat(k), U32.to_nat(253952))"
HS = "+hS: {Nat.is_lt(" + kC + ", U32.to_nat(n)) == True{} : Bool}"

def base(s):
    s = s.replace("C.cs(0, k)", "C.cs(dict, k)").replace("C.ce(0, n, k)", "C.ce(dict, n, k)")
    s = s.replace("C.cd(0, k)", "C.cd(dict, k)").replace("C.cb(0, k)", "C.cb(dict, k)")
    s = s.replace("(True{} && U32.is_eq(", "(final && U32.is_eq(")
    s = s.replace("+k: U32, +n: U32, +count: U32, +S", "+k: U32, +dict: U32, +n: U32, +count: U32, +final: Bool, +S")
    s = s.replace("(k, n, count, S,", "(k, dict, n, count, final, S,")
    s = s.replace("U32), n, count, S,", "U32), dict, n, count, final, S,")
    s = s.replace(", k, n, count, S,", ", k, dict, n, count, final, S,")
    s = s.replace("C2.ckL(1n+p, acc, k, count, 0, n, True{}, 23n, S)", "C2.ckL(1n+p, acc, k, count, dict, n, final, 23n, S)")
    s = s.replace("C2.ckL(1n+Pm, [], k, count, 0, n, True{}, 23n, S)", "C2.ckL(1n+Pm, [], k, count, dict, n, final, 23n, S)")
    s = s.replace("C2.ckL(m, [], k, count, 0, n, True{}, 23n, S)", "C2.ckL(m, [], k, count, dict, n, final, 23n, S)")
    s = s.replace("C2.ckL(_, [], k, count, 0, n, True{}, 23n, S)", "C2.ckL(_, [], k, count, dict, n, final, 23n, S)")
    s = s.replace(", count, 0, n, True{}, 23n, S)", ", count, dict, n, final, 23n, S)")
    s = s.replace(HS + ",", HS + ", " + HDN + ",")
    s = s.replace(", good, hS, hdm", ", good, hS, hDN, hdm")
    s = s.replace("E8.HS1(k, n, q, hk, hS),\n", "E8.HS1(k, n, q, hk, hS), hDN,\n")
    s = s.replace("H5.LKKG(", "B1.LKKG(")
    return s

def check(s, name):
    for bad in ["(0, k)", "(0, n, k)", "True{} &&", "E6.", "H5.", ", 0, n, True{}"]:
        assert bad not in s, (name, bad, [l[:200] for l in s.split("\n") if bad in l][:2])
    m = re.search(r"(?<!dict, )k, n, hS[,)]", s)
    assert not m, (name, s[max(0, m.start() - 150):m.end() + 20])

HB3 = src("hb3.bend")
HB6 = src("hb6.bend")
trl = base(get(HB3, "TRL")).replace("def TRL(", "def TRLd(").replace("LB(", "H3b.LB(")
check(trl, "TRL")
alby = base(get(HB6, "ALBY"))
check(alby, "ALBY")
assert "hS), hDN,\n" in alby

CNT = "D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))"
KL = "(" + CNT + " - 1 : U32)"
CF = "D.Cf{good, lazy, nice, ch, slow}"
def CK(k, cnt="count"):
    return ("C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}").replace("k)", k + ")").replace("(k + 1", "(" + k + " + 1").replace("U32), count))}", "U32), " + cnt + "))}")
def SINK(k, cnt="count"):
    return "Pk.lenn(BL.sink_onto(D.ck_run(C.rk(" + CK(k, cnt) + "), " + CF + "), []))"
def LEN(k):
    return "Nat.sub(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), U32.to_nat((C.cs(dict, k) - C.cb(dict, k) : U32)))".replace("k)", k + ")")
def R22(k):
    return "Nat.add(Nat.add(160n, B0n.t3(" + LEN(k) + ")), 22n)"
B = "Nat.add(Hcv, 11n)"
CC = "U32.to_nat(253952)"
GOOD = "good, lazy, nice, ch, slow"
P18 = "18n, {==}, {==}, H6.cH36(), hD, Hcv, eH, {==}, hQ, {==}"  # dm, hdm, hdm4, h36, hD, Hcv, eH, hdm30, hQ, hdm7
X0 = "Nat.add(" + SINK("k") + ", 0n)"
COMMON = "+k: U32, +dict: U32, +n: U32, +count: U32, +final: Bool, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Hcv: Nat, +eH: {U32.to_nat(317520) == Hcv : Nat}"
CARGS = "k, dict, n, count, final, S, " + GOOD + ", Q, hQ, hD, Hcv, eH"
ST1 = "H3b.ST(" + CK("k") + ", [], " + GOOD + ", " + SINK("k") + ", 0n, Nt.le.refl(" + SINK("k") + "), {==})"

totl = ("# chunks k, k - 1, .., 0 (k = Pm): chunk k first (X0 its bytes), then ALBY\n"
  "def TOTL(Pm: Nat, " + COMMON + ", +hk: {U32.to_nat(k) == Pm : Nat}, " + HS + ", " + HDN + ",\n"
  "    pc: W4.HRP(1n+Pm, k, dict, n, count, final, S, lazy, nice, ch, slow, 18n))\n"
  "    -> H3b.LB(C2.ckL(1n+Pm, [], k, count, dict, n, final, 23n, S), " + GOOD + ", H3b.bnd(Pm, " + X0 + ", " + B + ")):\n"
  "  match Pm:\n"
  "    case 0n:\n"
  "      " + ST1 + "\n"
  "    case 1n+(+q):\n"
  "      match pc:\n"
  "        case (+w, +pr):\n"
  "          ALBY(q, [" + CK("k") + "], (k - 1 : U32), dict, n, count, final, S, " + GOOD + ", Q, " + P18 + ", " + X0 + ", C2.dec1(k, q, hk), E8.HS1(k, n, q, hk, hS), hDN,\n"
  "            " + ST1 + ", pr)\n")

# TOTL through H3b.LBR / CKL1 / CKLS / BND0 / BND1 / BNDS (rigid steps, no deep unfolding)
totl = '# chunks k, k - 1, .., 0 (k = Pm): chunk k first (X0 its bytes), then ALBY\ndef TOTL(Pm: Nat, +k: U32, +dict: U32, +n: U32, +count: U32, +final: Bool, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Hcv: Nat, +eH: {U32.to_nat(317520) == Hcv : Nat}, +hk: {U32.to_nat(k) == Pm : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool},\n    pc: W4.HRP(1n+Pm, k, dict, n, count, final, S, lazy, nice, ch, slow, 18n))\n    -> H3b.LB(C2.ckL(1n+Pm, [], k, count, dict, n, final, 23n, S), good, lazy, nice, ch, slow, H3b.bnd(Pm, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), Nat.add(Hcv, 11n))):\n  match Pm:\n    case 0n:\n      H3b.LBR(Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}, []}, C2.ckL(1n, [], k, count, dict, n, final, 23n, S), good, lazy, nice, ch, slow, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), H3b.bnd(0n, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), Nat.add(Hcv, 11n)), Equal.sym(List<&2, C.CkD>, C2.ckL(1n, [], k, count, dict, n, final, 23n, S), Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}, []}, H3b.CKL1([], k, count, dict, n, final, 23n, S)), Equal.sym(Nat, H3b.bnd(0n, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), Nat.add(Hcv, 11n)), Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), H3b.BND0(Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), Nat.add(Hcv, 11n))), H3b.ST(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}, [], good, lazy, nice, ch, slow, Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n, Nt.le.refl(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), []))), {==}))\n    case 1n+(+q):\n      match pc:\n        case (+w, +pr):\n          H3b.LBR(C2.ckL(1n+q, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}, []}, (k - 1 : U32), count, dict, n, final, 23n, S), C2.ckL(2n+q, [], k, count, dict, n, final, 23n, S), good, lazy, nice, ch, slow, H3b.bnd(1n+q, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), Nat.add(Hcv, 11n)), H3b.bnd(1n+q, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), Nat.add(Hcv, 11n)), Equal.sym(List<&2, C.CkD>, C2.ckL(2n+q, [], k, count, dict, n, final, 23n, S), C2.ckL(1n+q, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}, []}, (k - 1 : U32), count, dict, n, final, 23n, S), H3b.CKLS(1n+q, [], k, count, dict, n, final, 23n, S)), {==}, ALBY(q, [C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}], (k - 1 : U32), dict, n, count, final, S, good, lazy, nice, ch, slow, Q, 18n, {==}, {==}, H6.cH36(), hD, Hcv, eH, {==}, hQ, {==}, Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n), C2.dec1(k, q, hk), E8.HS1(k, n, q, hk, hS), hDN,\n            H3b.ST(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}, [], good, lazy, nice, ch, slow, Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), 0n, Nt.le.refl(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), (final && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), []))), {==}), pr))\n'

cb = ("# the closed fact: 2 (Hc + 11) <= 3 C\n"
  "def cB() -> {Nat.is_lt(Nat.double(Nat.add(U32.to_nat(317520), 11n)), 1n+B0n.t3(U32.to_nat(253952))) == True{} : Bool}:\n"
  "  {==}\n\n"
  "def cBv(+Hcv: Nat, +eH: {U32.to_nat(317520) == Hcv : Nat}) -> {Nat.is_lt(Nat.double(Nat.add(Hcv, 11n)), 1n+B0n.t3(U32.to_nat(253952))) == True{} : Bool}:\n"
  "  %eH : {Nat.is_lt(Nat.double(Nat.add(_, 11n)), 1n+B0n.t3(U32.to_nat(253952))) == True{} : Bool}\n"
  "  cB()\n")

T = "Pk.lenn(Lk.catb(C.runs(C.rlk(Bc.cksLd(23n, S, dict, n, final)), " + CF + ", []), []))"
Pm = "Pm"
SK = SINK(KL, CNT)
LL = LEN(KL)
M = "Nat.mul(Pm, " + CC + ")"
btot = ("# Exported: a nonempty batch's chunks at level != 0 write T bytes, 2 T <= 3 N + Cb (Cb > 182)\n"
  "def BTOT(+dict: U32, +n: U32, +final: Bool, +hz: {U32.is_eq(n, 0) == False{} : Bool}, " + HDN + ", +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Hcv: Nat, +eH: {U32.to_nat(317520) == Hcv : Nat}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool})\n"
  "    -> {Nat.is_lt(Nat.double(" + T + "), 1n+Nat.add(B0n.t3(U32.to_nat(n)), Cb)) == True{} : Bool}:\n"
  "  +hN = Bc.hN.d(dict, n, hDN)\n"
  "  +Qn = U32.to_nat(((n + 253951) / 253952 : U32))\n"
  "  +Pm = Nat.sub(Qn, 1n)\n"
  "  +sp = C2.succ.pred(Qn, C2.OKT.p(n, hz, hN))\n"
  "  +ec = Equal.trans(Nat, U32.to_nat(" + CNT + "), Qn, 1n+Pm, C.cnt.q(n, hz), sp)\n"
  "  +hk = C2.dec1(" + CNT + ", Pm, ec)\n"
  "  +K0 = U32.to_nat(" + KL + ")\n"
  "  +hS = C2.mlt.rw(K0, Pm, " + CC + ", U32.to_nat(n), hk, C2.OKT.d(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))\n"
  "  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(K0, " + CC + "), " + CC + ")), Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(Pm, " + CC + "), " + CC + ")), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(z, " + CC + "), " + CC + ")), K0, Pm, hk), E9.NLE(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))\n"
  "  +ev0 = Bk.ELc(dict, " + KL + ", n, hS, hDN, Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(K0, " + CC + ")), " + CC + "), {==}, hle)\n"
  "  +lb = TRLd(U32.to_nat(" + CNT + "), Pm, ec, " + KL + ", dict, n, " + CNT + ", final, S, " + GOOD + ", H3b.bnd(Pm, Nat.add(" + SK + ", 0n), " + B + "),\n"
  "    TOTL(Pm, " + KL + ", dict, n, " + CNT + ", final, S, " + GOOD + ", Q, hQ, hD, Hcv, eH, hk, hS, hDN, W4.HTR(U32.to_nat(" + CNT + "), Pm, ec, " + KL + ", dict, n, " + CNT + ", final, S, lazy, nice, ch, slow, 18n, Br.HRN(dict, n, final, hz, hDN, S, lazy, nice, ch, slow))))\n"
  "  +hr = Br.HRKG(" + KL + ", dict, n, " + CNT + ", final, S, lazy, nice, ch, slow, hS, hDN, 18n, R18.cR18())\n"
  "  +hX = Nt.le.rw(Nat.double(Nat.add(" + SK + ", 0n)), Nat.double(" + SK + "), " + R22(KL) + ", Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(" + SK + ", 0n), " + SK + ", Arr.C4.Nat.add_zero(" + SK + ")),\n"
  "    B1.LKKL(" + KL + ", dict, n, " + CNT + ", final, S, lazy, nice, ch, slow, 18n, Q, good, hS, hDN, {==}, {==}, hD, hQ, {==}, {==}, H6.cH36(), hr))\n"
  "  +bs = B0n.SUMB(Pm, Nat.add(" + SK + ", 0n), " + B + ", " + CC + ", " + R22(KL) + ", cBv(Hcv, eH), hX)\n"
  "  +h = Nt.le.trans(Nat.double(" + T + "), Nat.double(H3b.bnd(Pm, Nat.add(" + SK + ", 0n), " + B + ")), Nat.add(B0n.t3(" + M + "), " + R22(KL) + "), Lz.dbl.le(" + T + ", H3b.bnd(Pm, Nat.add(" + SK + ", 0n), " + B + "), lb), bs)\n"
  "  +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(C.cb(dict, " + KL + ")), U32.to_nat((C.cs(dict, " + KL + ") - C.cb(dict, " + KL + ") : U32))), U32.to_nat(C.cs(dict, " + KL + ")), Nat.add(U32.to_nat(dict), " + M + "), Bk.eAS(dict, " + KL + ", n, hS, hDN),\n"
  "    Equal.trans(Nat, U32.to_nat(C.cs(dict, " + KL + ")), Nat.add(U32.to_nat(dict), Nat.mul(K0, " + CC + ")), Nat.add(U32.to_nat(dict), " + M + "), Bk.es(dict, " + KL + ", n, hS, hDN), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(dict), Nat.mul(z, " + CC + ")), K0, Pm, hk)))\n"
  "  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(C.cb(dict, " + KL + ")), U32.to_nat((C.ce(dict, n, " + KL + ") - C.cb(dict, " + KL + ") : U32))), U32.to_nat(C.ce(dict, n, " + KL + ")), Nat.add(U32.to_nat(dict), U32.to_nat(n)), Bk.eAE(dict, " + KL + ", n, hS, hDN), ev0)\n"
  "  +eN = B0n.SUBL(U32.to_nat(C.cb(dict, " + KL + ")), U32.to_nat((C.ce(dict, n, " + KL + ") - C.cb(dict, " + KL + ") : U32)), U32.to_nat((C.cs(dict, " + KL + ") - C.cb(dict, " + KL + ") : U32)), U32.to_nat(dict), U32.to_nat(n), " + M + ", e1, e2, Bk.SLN(dict, " + KL + ", n, hS, hDN))\n"
  "  B0n.FIN(" + T + ", " + M + ", " + LL + ", U32.to_nat(n), Cb, eN, hCb, h)\n")

head = """# The batch output bound (BLEN, PROOF-PLAN.md "Final"), part 2: a nonempty
# batch at level != 0. Over compress's chunk list (hb6's ALBY for a batch)
# the last chunk (k = count - 1, L = N - (count - 1) C bytes) is bounded by
# its length (bln1's LKKL: 2 x <= (160 + 3 L) + 22) and every other by
# Hc + 11 (bln1's LKKG), 2 (Hc + 11) <= 3 C (cB); bln0's SUMB / SUBL / FIN
# give 2 T <= 3 N + Cb for any Cb > 182 (BTOT), and BLNZ states it for
# roundtrip.bend's batch_parts. Generated by `python3 proof/gen_bln2.py
# proof/bln2.bend`.
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./tables.bend as Tb
import ../../proof-kit/divmod.bend as DM
import ./topa.bend as Ta
import ./lz77.bend as Lz
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./entile4.bend as E4
import ./entile8.bend as E8
import ./entile9.bend as E9
import ./hb3.bend as H3b
import ./hb6.bend as H6
import ./sharp0.bend as Sz
import ./room18.bend as R18
import ./bgeok.bend as Bk
import ./bchunk.bend as Bc
import ./bdfh.bend as W4
import ./broom.bend as Br
import ./bbtop.bend as Btp
import ./bbatch.bend as Bba
import ./bln0.bend as B0n
import ./bln1.bend as B1
import ../roundtrip.bend as R
import ../deflate.bend as D
"""

# BLNZ: batch_parts(level, d, Con{x0, xt}, final)
b = "Con{x0, xt}"
RS = "Lk.rev_onto(R.cat_bytes(d, " + b + "), [])"
SS = "Pk.packr(23n, " + RS + ")"
PL = "D.parts_list(R.batch_parts(level, d, " + b + ", final), [])"
PC = "D.parts_list(D.compress(Arr.AR.toArr(" + SS + "), BL.len(d), BL.len(" + b + "), level, final), [])"
CFL = "E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)"
TL = "Pk.lenn(Lk.catb(C.runs(C.rlk(Bc.cksLd(23n, " + SS + ", BL.len(d), BL.len(" + b + "), final)), D.Cf{" + CFL + "}, []), []))"
XB = "Pk.lenn(BL.sinks_bytes(" + PL + "))"
XC = "Pk.lenn(BL.sinks_bytes(" + PC + "))"
BG = "Nat.add(Nat.add(Pk.lenn(" + b + "), Nat.double(Pk.lenn(" + b + "))), Cb)"
blnz = ("# Exported: twice a nonempty batch's bytes at level != 0 are at most 3 N + Cb\n"
  "def BLNZ(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +d: List<&2, U32>, +x0: U32, +xt: List<&2, U32>, +final: Bool, +hb24: {Nat.is_lt(Pk.lenn(" + RS + "), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool})\n"
  "    -> {Nat.is_lt(Nat.double(" + XB + "), 1n+" + BG + ") == True{} : Bool}:\n"
  "  +eN = Bba.eN(d, x0, xt, hb24)\n"
  "  +hDN = Bba.hDN(d, x0, xt, hb24)\n"
  "  +e0 = Equal.cong(List<&1, Words.Sink>, Nat, l => Pk.lenn(BL.sinks_bytes(l)), " + PL + ", " + PC + ", Bba.eP(level, d, x0, xt, final, hb24))\n"
  "  +e1 = Equal.trans(Nat, Ta.d8(" + XC + "), Sp.blen(Sp.bbits(BL.sinks_bytes(" + PC + "))), Ta.d8(" + TL + "), Equal.sym(Nat, Sp.blen(Sp.bbits(BL.sinks_bytes(" + PC + "))), Ta.d8(" + XC + "), Ta.blen.bb(BL.sinks_bytes(" + PC + "))),\n"
  "    Equal.trans(Nat, Sp.blen(Sp.bbits(BL.sinks_bytes(" + PC + "))), Sp.blen(Sp.bbits(Lk.catb(C.runs(C.rlk(Bc.cksLd(23n, " + SS + ", BL.len(d), BL.len(" + b + "), final)), D.Cf{" + CFL + "}, []), []))), Ta.d8(" + TL + "),\n"
  "      Equal.cong(List<&2, Bool>, Nat, l => Sp.blen(l), Sp.bbits(BL.sinks_bytes(" + PC + ")), Sp.bbits(Lk.catb(C.runs(C.rlk(Bc.cksLd(23n, " + SS + ", BL.len(d), BL.len(" + b + "), final)), D.Cf{" + CFL + "}, []), [])), Btp.DB2(level, hl, " + SS + ", Pk.packr.perf(23n, " + RS + "), BL.len(d), BL.len(" + b + "), final, E4.nz(x0, xt, BL.len(" + b + "), eN), hDN)),\n"
  "      Ta.blen.bb(Lk.catb(C.runs(C.rlk(Bc.cksLd(23n, " + SS + ", BL.len(d), BL.len(" + b + "), final)), D.Cf{" + CFL + "}, []), []))))\n"
  "  +l1 = Sz.D8L(" + XC + ", " + TL + ", Nt.le.rw(Ta.d8(" + XC + "), Ta.d8(" + TL + "), Ta.d8(" + TL + "), e1, Nt.le.refl(Ta.d8(" + TL + "))))\n"
  "  +l2 = Nt.le.rw(" + XB + ", " + XC + ", " + TL + ", e0, l1)\n"
  "  +ht = BTOT(BL.len(d), BL.len(" + b + "), final, E4.nz(x0, xt, BL.len(" + b + "), eN), hDN, " + SS + ", " + CFL + ", Q, hQ, hD, U32.to_nat(317520), Sz.rfl(U32.to_nat(317520)), Cb, hCb)\n"
  "  +eB = Equal.cong(Nat, Nat, z => Nat.add(B0n.t3(z), Cb), U32.to_nat(BL.len(" + b + ")), Pk.lenn(" + b + "), Equal.trans(Nat, U32.to_nat(BL.len(" + b + ")), Pk.lenn(Lk.rev_onto(" + b + ", [])), Pk.lenn(" + b + "), eN, Lk.ro.len0(" + b + ")))\n"
  "  Nt.le.rwb(Nat.double(" + XB + "), Nat.add(B0n.t3(U32.to_nat(BL.len(" + b + "))), Cb), " + BG + ", eB, Nt.le.trans(Nat.double(" + XB + "), Nat.double(" + TL + "), Nat.add(B0n.t3(U32.to_nat(BL.len(" + b + "))), Cb), Lz.dbl.le(" + XB + ", " + TL + ", l2), ht))\n")

out = [head, trl + "\n", alby + "\n", totl, cb, btot, blnz]
txt = "\n".join(out).rstrip() + "\n"
txt = txt.replace("import ../deflate.bend as D\n", "import ../deflate.bend as D\nimport ../../byte-words/words.bend as Words\nimport ../../byte-words/lists.bend as BL\nimport ../../proof-kit/nat.bend as Nt\n", 1)
open(sys.argv[1], "w").write(txt)
