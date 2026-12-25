#!/usr/bin/env python3
# Generates gw1, gw3, gw5, gw6, gw7.bend (soundness S6, xgs 4): gq1, gq3,
# gq5, gq6 and gq7's JF (law source_rejected_any's invariant JS and its
# steps) with gwp's PT in place of gp1's: no base, no moves, no |out| <
# 2^64; instead eof or inputs_ok's second mode (gwp.bend). PT's lemmas
# take cin and d first. The window step and JS's ends (gw1's JND, JNG,
# gw3's JW) take d < 29 (inputs_ok's first mode allows d = 28), not d < 28:
# they only used d < 29. JSE (gq2's) is appended to gw1.
#   python3 gen_gw.py   (run from gzip-frame/proof; reads gq*.bend)
import re

def common(t):
    t = t.replace("import ./gp1.bend as Gp\n", "import ./gwp.bend as Gp\n")
    t = t.replace("Gp.PT(", "Gp.PT(cin, d, ").replace("Gp.PW(", "Gp.PW(cin, d, ").replace("Gp.PF.f(", "Gp.PF.f(cin, d, ")
    t = t.replace("import ./gq1.bend as Gq1\n", "import ./gw1.bend as Gq1\n")
    t = t.replace("import ./gq3.bend as Gq3\n", "import ./gw3.bend as Gq3\n")
    t = t.replace("import ./gq5.bend as Gq5\n", "import ./gw5.bend as Gq5\n")
    t = t.replace("import ./gq6.bend as G6\n", "import ./gw6.bend as G6\n")
    t = t.replace("Gq2.JSE(", "Gq1.JSE(")
    return t

def d29(t):
    a = "+h28: {Nat.is_lt(d, 28n) == True{} : Bool}"
    n = t.count(a)
    assert n > 0
    t = t.replace(a, "+h28: {Nat.is_lt(d, 29n) == True{} : Bool}")
    assert t.count("Nt.lt.succ(d, 28n, h28)") == n
    return t.replace("Nt.lt.succ(d, 28n, h28)", "h28")

def body(t):
    # drop the leading comment block (up to "import Base")
    return t[t.index("import Base\n"):]

def head(name, src, what):
    return (f"# Soundness (S6, xgs 4): {src} with gwp's PT (gen_gw.py; do not edit).\n"
            f"# {what}\n")

gq1 = open("gq1.bend").read()
gq2 = open("gq2.bend").read()
m = re.search(r"# Exported: JS moved along an equation of states\ndef JSE\(.*?\n  h\n", gq2, re.S)
jse = m.group(0).replace("Gq1.JS(", "JS(")
g1 = d29(common(body(gq1)))
# JNI: JNG's text for RIn where PT says eof (M1 False): sok's RIn needs
# not eof
m = re.search(r"# Exported: a state J holds of never asks to yield.*?\n\n", g1 + "\n\n", re.S)
jng = m.group(0)
jni = jng.replace("# Exported: a state J holds of never asks to yield (go ran to a stop)",
                  "# Exported: nor asks for input at the input's end (PT: eof, not the\n# second mode)")
jni = jni.replace("def JNG(", "def JNI(")
jni = jni.replace("+hf: {Sc.status(v) == Rr.RGo{} : Rr.Rs})", "+hf: {Sc.status(v) == Rr.RIn{} : Rr.Rs}, +hM: {Gp.M1(cin, d) == False{} : Bool})")
a = "Sc.status(Sc.Sv{r, g}), Rr.RGo{}, Equal.cong"
assert jni.count(a) == 1
jni = jni.replace(a, "Sc.status(Sc.Sv{r, g}), Rr.RIn{}, Equal.cong")
a = "NG(T, K, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, d, z, I, N, n, eof, 18n, lim, Q, G, out, gr, hf2)"
assert jni.count(a) == 1
jni = jni.replace(a, "NI(T, K, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, d, z, I, N, n, eof, 18n, lim, Q, G, out, gr, hf2, EOFM(eof, Gp.M1(cin, d), hP, hM))")
ni = """# PT's eof when the second mode does not hold
def EOFM(eof: Bool, -M: Bool, +hP: {Bool.or(eof, M) == True{} : Bool}, +hM: {M == False{} : Bool}) -> {eof == True{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, M, True{}, Equal.sym(Bool, M, False{}, hM), hP))

# a stop asking for input is not at the input's end
def NIS(-T: Type, +K: R4.Km, -st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: Wn.Wz, +hs: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}, +hf: {st == Rr.RIn{} : Rr.Rs}, +he: {eof == True{} : Bool}) -> T:
  +h1 = Equal.trans(Bool, R4.sok(K, Rr.RIn{}, eof, N, lim, zz), R4.sok(K, st, eof, N, lim, zz), True{}, Equal.cong(Rr.Rs, Bool, s => R4.sok(K, s, eof, N, lim, zz), Rr.RIn{}, st, Equal.sym(Rr.Rs, st, Rr.RIn{}, hf)), hs)
  +h2 = Equal.trans(Bool, R4.sok(K, Rr.RIn{}, True{}, N, lim, zz), R4.sok(K, Rr.RIn{}, eof, N, lim, zz), True{}, Equal.cong(Bool, Bool, e => R4.sok(K, Rr.RIn{}, e, N, lim, zz), True{}, eof, Equal.sym(Bool, eof, True{}, he)), h1)
  Arr.C1.Bool.clash.ft(T, h2)

# go's stop (gs0's GR) asking for input: not at the input's end
def NI(-T: Type, +K: R4.Km, r: Rr.Rd, +g: Rr.Gi, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, h: G0.GR(K, r, d, z, I, N, n, eof, e, lim, Q, G, out), +hf: {Sc.status(Sc.Sv{r, g}) == Rr.RIn{} : Rr.Rs}, +he: {eof == True{} : Bool}) -> T:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match h:
        case (+m2, q):
          match q:
            case (ri, +hng):
              match ri:
                case (+he2, q2):
                  match q2:
                    case (+hs, +ra):
                      NIS(T, K, st, eof, N, lim, zz, hs, hf, he)

"""
gw1 = head("gw1", "gq1.bend", "JS (no base, moves or output bound), JND, JNG, JNI; d < 29.") + g1.rstrip("\n") + "\n\n" + jse + "\n" + ni + jni
open("gw1.bend", "w").write(gw1.rstrip("\n") + "\n")

gq3 = open("gq3.bend").read()
open("gw3.bend", "w").write(head("gw3", "gq3.bend", "JW: the window step; d < 29.") + d29(common(body(gq3))))

for s, o, what in [("gq5", "gw5", "the feed at a byte (JF.T, JF.H0, JF.H1, JF.S)."), ("gq6", "gw6", "the feed in a member's data, JF.r.")]:
    t = open(s + ".bend").read()
    t = common(body(t))
    assert "h28" not in t or s != "gq5"
    open(o + ".bend", "w").write(head(o, s + ".bend", what) + t)

gq7 = open("gq7.bend").read()
b = body(gq7)
i = b.index("# Exported: Reach's RFeed step keeps JS")
j = b.index("# JW2's result from gq3's JW's")
imports = b[:i]
imports = "".join(l + "\n" for l in imports.split("\n") if l.startswith("import") and "gq3.bend" not in l and "gq2.bend" not in l)
gw7 = head("gw7", "gq7.bend's JF", "JF: the feed step (inputs_ok's second mode: 9 < d < 28).") + common(imports) + "\n" + common(b[i:j]).rstrip("\n") + "\n"
open("gw7.bend", "w").write(gw7)
