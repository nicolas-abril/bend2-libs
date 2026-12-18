# python3 gen_ffr.py > ffr.bend
# ffl's FLW and ffw's FFW again, with the room kept: their end FOk also
# says the reader's view still has 200 bits or more (every turn state SP
# carries room N52(left) + N80(f) + 200), so the reader is before the view's
# end E (S5's far walk: the end byte stays below |z| + E). The defs are
# ffl.bend's FR / FR.tr / FLW and ffw.bend's FA / FB / FFW, read from those
# files and renamed (FR2, FLW2, FA2, FB2, FFW2): ffl.bend and ffw.bend stay
# as they are.
import re

def blocks(path):
    out = {}
    name = None
    for line in open(path).read().split("\n"):
        m = re.match(r"^(def|type) ([A-Za-z0-9_.]+)[(<]", line)
        if m:
            name = m.group(2)
            out[name] = [line]
        elif name is not None and line.startswith(" "):
            out[name].append(line)
        else:
            name = None
    return {k: "\n".join(v) for k, v in out.items()}

L = blocks("ffl.bend")
W = blocks("ffw.bend")

def sub(s, pairs):
    for a, b in pairs:
        if a not in s:
            raise SystemExit("gen_ffr: missing " + a)
        s = s.replace(a, b)
    return s

HR = "+hR: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 200n) == False{} : Bool}"
LV = "S.blen(Hb.rview(rs, E, r))"

fr = sub(L["FR"], [("type FR<", "type FR2<"), ("+hL: {Nat.add(c, S.blen(Hb.rview(rs, E, r))) == L0 : Nat}, he:", "+hL: {Nat.add(c, S.blen(Hb.rview(rs, E, r))) == L0 : Nat}, " + HR + ", he:")])
frt = sub(L["FR.tr"], [("def FR.tr(", "def FR2.tr("), ("h: FR<", "h: FR2<"), ("-> FR<", "-> FR2<"),
                       ("case FOk{+r, out, +cap, +pos, +done, +c, +hi, +hL, he}", "case FOk{+r, out, +cap, +pos, +done, +c, +hi, +hL, +hR, he}"),
                       ("FOk{r, out, cap, pos, done, c, hi, hL, Equal", "FOk{r, out, cap, pos, done, c, hi, hL, hR, Equal")])
flw = L["FLW"]
flw = sub(flw, [("def FLW(", "def FLW2("), ("st: ST<", "st: Ffl.ST<"), ("-> FR<", "-> FR2<"),
                ("FR.tr(", "FR2.tr("), (" SB{", " Ffl.SB{"), (" SP{", " Ffl.SP{"), ("FL0(", "Ffl.FL0("), ("TRY(", "Ffl.TRY("),
                ("FLW(g,", "FLW2(g,")])
# the three FOk ends: the room of the turn state they stand on
lines = flw.split("\n")
ctx = None
for i, ln in enumerate(lines):
    if ln.strip().startswith("case 0n Ffl.SP"):
        ctx = ("left", "Ffl.N80(0n)")
    elif ln.strip().startswith("case 1n+(+g) Ffl.SP"):
        ctx = ("left", "Ffl.N80(1n+g)")
    elif ln.strip() == "case done 0n:":
        ctx = ("0n", "Ffl.N80(1n+g)")
    elif ln.strip() == "case True{} 1n+(+q):":
        ctx = ("1n+q", "Ffl.N80(1n+g)")
    if "FOk{r, out, cap, pos, " in ln:
        a, b = ctx
        ln = re.sub(r"FOk\{r, out, cap, pos, (done|True\{\}), c, hi, hL, \{==\}\}",
                    lambda m: "FOk{r, out, cap, pos, " + m.group(1) + ", c, hi, hL, R200(" + LV + ", Fz.N52(" + a + "), " + b + ", hR), {==}}", ln)
        lines[i] = ln
flw = "\n".join(lines)
assert flw.count("R200(") == 3, flw.count("R200(")

def ren_w(s):
    return sub(s, [("Ffl.FR.tr(", "FR2.tr(")]) if "Ffl.FR.tr(" in s else s

fa = sub(W["FA"], [("def FA(", "def FA2("), ("-> Ffl.FR<", "-> FR2<"), ("Ffl.FLW(", "FLW2("), ("RM(", "Ffw.RM(")])
fb = sub(W["FB"], [("def FB(", "def FB2("), ("-> Ffl.FR<", "-> FR2<"), ("Ffl.FLW(", "FLW2("), ("RM(", "Ffw.RM("), ("RZ(", "Ffw.RZ(")])
ffw = sub(W["FFW"], [("def FFW(", "def FFW2("), ("-> Ffl.FR<", "-> FR2<"), ("Ffl.FR.tr(", "FR2.tr("), (" FA(", " FA2("), (" FB(", " FB2(")])

print("""# ffl's FLW and ffw's FFW with the room kept (S5's far walk): FR2 is ffl's
# FR whose FOk also says the reader's view has 200 bits or more left, so the
# reader stays before the view's end. Every turn state (ffl's SP) carries
# room N52(left) + N80(f) + 200, which the end inherits (R200). The defs are
# ffl.bend's FR / FR.tr / FLW and ffw.bend's FA / FB / FFW, renamed.
# python3 gen_ffr.py > ffr.bend
import Base
import ./spec.bend as S
import ./hcnt.bend as K
import ./htab.bend as T
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./fout.bend as Fo
import ./floop.bend as Fl
import ./floopc.bend as Flc
import ./sf5.bend as F5
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ./ffw.bend as Ffw
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# a view with room A + (B + 200) has 200 bits
def R200(+L: Nat, +A: Nat, +B: Nat, +h: {Nat.is_lt(L, Nat.add(A, Nat.add(B, 200n))) == False{} : Bool}) -> {Nat.is_lt(L, 200n) == False{} : Bool}:
  Ffl.LESS(L, 200n, Nat.add(A, Nat.add(B, 200n)), h, Nt.lelt(200n, Nat.add(B, 200n), 1n+Nat.add(A, Nat.add(B, 200n)), Nt.le.addl(B, 200n), Nt.le.addl(A, Nat.add(B, 200n))))

# Exported: fl_loop's end: bad, or a plain reader c bits on with 200 bits
# of view left
""" + fr + "\n\n" + frt + """

# Exported: fl_loop with f turns from a turn state (ffl's FLW)
""" + flw + """

# a plain reader (LA) with fuel f <= 1 + cap (ffw's FA)
""" + fa + """

# inside fz_loop (LB) (ffw's FB)
""" + fb + """

# Exported: the state at a far stop with room for cap (ffw's FFW): F.codes'
# result is bad or a plain reader c bits on, 200 bits of view left
""" + ffw)
