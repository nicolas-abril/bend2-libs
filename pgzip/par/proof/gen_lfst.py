# gen_lfst.py: writes lfst.bend (python3 gen_lfst.py lfst.bend), the first
# round of the chain (PAR-PLAN.md 11): C.start's chain swapped into the
# first view.
#
# Part 1 (copies): the rounds' lemmas after the swap (lcw2's RNONE3 / RGOT3,
# lcr2's RN2 / RN3 / RG2 / RG3, lhf's RHF2 / RHF3 / RXF, lhu's RHT2) never
# use the chain before the swap but through C.swap(chw(w, ..), ..), nor any
# fact of the view before (HY, CW, dn, hr, ..). Each is copied as NAME0 with
# chw(w, d, z, I, N, n, e) read as the start chain sch(e) and those
# parameters dropped (here and at the calls between copies). A dropped name
# left anywhere in a copy is an error.
#
# Part 2 (hand-written below): SWW for the swapped start (a fresh reader at
# AFirst: lcw2's SWW with j False, no HQ), its nfc, the first round from the
# start at each kind of first view, and the rounds from the start.
import re, sys

SRC = {"lcw2": "Lcw2", "lcr2": "Lcr2", "lhf": "Lhf", "lhu": "Lhu"}
# tier 2: after the swap; tier F: lcw2's RNONEW / RGOTW (the swap's SWW)
# as FNONE / FGOT, bodies below; tier 1: the round's dispatch from a view
# record, the old view's G read as [] and the first view's facts (EXTRA)
# added
T2 = [("lcw2", "RNONE3"), ("lcw2", "RGOT3"),
      ("lcr2", "RN3"), ("lcr2", "RN2"), ("lcr2", "RG3"), ("lcr2", "RG2"),
      ("lhf", "RXF"), ("lhf", "RHF3"), ("lhf", "RHF2"),
      ("lhu", "RHT2")]
TF = [("lcw2", "RNONEW"), ("lcw2", "RGOTW")]
T1 = [("lcr2", "ROUNDZ"), ("lcr2", "RN1"), ("lcr2", "RG1"), ("lcr2", "ROUNDG"),
      ("lhf", "RHF1"), ("lhf", "ROUNDHF"),
      ("lhu", "RHT1"), ("lhu", "RTS"), ("lhu", "RTK")]
COPY = T2 + TF + T1
CNAME = {n: n + "0" for (_, n) in T2 + T1}
CNAME.update({"RNONEW": "FNONE", "RGOTW": "FGOT"})
DROP = ["w", "j", "d", "N", "n", "eof", "P", "v", "stop", "m", "hy", "hcw",
        "hsk", "hdn", "hs", "hib", "hst", "hSN", "hr", "hN", "he"]
# hnf: dropped but where the copy still uses it (lcw2's NFS on the start)
KEEPNF = {"RNONE3", "RGOT3"}
# names read as a term (dropped from the parameters)
SUBS = {n: {"G": "[]"} for (_, n) in T1}
SUBS.update({"RNONEW": {"c": "sch(e)", "G": "[]"}, "RGOTW": {"c": "sch(e)", "G": "[]"}})
# the first view's facts: its first bit at 0, nothing before (W = Wb = []
# up to OUP), the member from it decoding to out
EXTRA = ["+hz0: {U32.to_nat((0 - (INB - base : U32) : U32)) == 0n : Nat}", "+hwb0: Lr.OUP(0n, [], out, [], Wb)",
         "+hch0: R4.CH(K, True{}, List.drop(&2, U32, z, Nat.add(I, Sx)), out)"]
EXN = ["hz0", "hwb0", "hch0"]
HASX = {n for (_, n) in TF + T1 if n != "ROUNDZ"}
# copies whose hit view's VX is the first view's (lcr2's VR at an index hd:
# VX's hP1 is or(hd, 0 < Sx)): their OX at a new first parameter hd
HDN = {"RTK"}
OXF = "Lcr2.OX(False{}, "
START = "sch(e)"

def read(f):
    return open(f + ".bend").read().split("\n")

def split_top(s):
    # split s at top-level commas (brackets (), {}, <>, [])
    out, cur, dep, i = [], "", 0, 0
    while i < len(s):
        ch = s[i]
        if ch in "({[":
            dep += 1
        elif ch in ")}]":
            dep -= 1
        elif ch == "<" and not s[i - 1:i + 1] == "<<" and not s[i:i + 2] == "<<":
            dep += 1
        elif ch == ">" and s[i - 1] not in "-=" and not s[i - 1:i + 1] == ">>" and not s[i:i + 2] == ">>":
            dep -= 1
        if ch == "," and dep == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
        i += 1
    if cur.strip():
        out.append(cur.strip())
    return out

def close_paren(s, i):
    # s[i] == "(": index of its matching ")"
    dep = 0
    for k in range(i, len(s)):
        if s[k] == "(":
            dep += 1
        elif s[k] == ")":
            dep -= 1
            if dep == 0:
                return k
    raise Exception("unbalanced")

def defs_of(lines):
    # name -> (header line, body lines)
    out, i = {}, 0
    while i < len(lines):
        m = re.match(r"def ([A-Za-z0-9_.]+)\(", lines[i])
        if m:
            j = i
            hdr = lines[i]
            while not hdr.rstrip().endswith(":"):
                j += 1
                hdr += "\n" + lines[j]
            body, k = [], j + 1
            while k < len(lines) and (lines[k].startswith(" ") or lines[k] == ""):
                body.append(lines[k])
                k += 1
            while body and body[-1] == "":
                body.pop()
            out[m.group(1)] = (hdr, body)
            i = k
        else:
            i += 1
    return out

def names_of(lines):
    ns = set()
    for l in lines:
        m = re.match(r"(def|type) ([A-Za-z0-9_.]+)[(<]", l) or re.match(r"(def|type) ([A-Za-z0-9_.]+) ", l)
        if m:
            ns.add(m.group(2))
        m = re.match(r"  ([A-Z][A-Za-z0-9_]*)\{", l)
        if m:
            ns.add(m.group(1))
    return ns

def hdr_split(hdr):
    # "def NAME(params) -> RET:" -> (name, [params], ret)
    i = hdr.index("(")
    k = close_paren(hdr, i)
    name = hdr[4:i]
    rest = hdr[k + 1:].strip()
    assert rest.startswith("->") and rest.endswith(":"), name
    return name, split_top(hdr[i + 1:k]), rest[2:-1].strip()

def pname(p):
    return re.match(r"[-+]?([A-Za-z0-9_]+)\s*:", p).group(1)

SRCS = {f: read(f) for f in SRC}
DEFS = {f: defs_of(SRCS[f]) for f in SRC}
NAMES = {f: names_of(SRCS[f]) for f in SRC}
PARAMS = {}  # copied name -> original param names
DROPS = {}   # copied name -> set of dropped indices
for (f, n) in COPY:
    _, ps, _ = hdr_split(DEFS[f][n][0])
    PARAMS[n] = [pname(p) for p in ps]
    dr = set(DROP) | set(SUBS.get(n, {}))
    if n not in KEEPNF:
        dr.add("hnf")
    DROPS[n] = {i for i, p in enumerate(PARAMS[n]) if p in dr}

def qualify(text, f):
    # the source file's own names, qualified by its alias
    al = SRC[f]
    def rep(m):
        nm = m.group(2)
        if nm in NAMES[f] and nm not in CNAME:
            return m.group(1) + al + "." + nm
        return m.group(0)
    text = re.sub(r"(^|[^A-Za-z0-9_.])([A-Za-z][A-Za-z0-9_]*)(?=[(<{])", rep, text)
    # a bare type name (lcr2's Vq) as a parameter's type
    if "Vq" in NAMES[f]:
        text = re.sub(r"(?<=: )Vq(?=[,)>]|$)", al + ".Vq", text)
    return text

def fix_calls(text):
    # calls to copied defs (qualified or not): renamed, dropped args removed
    out, i = "", 0
    pat = re.compile(r"(?<![A-Za-z0-9_])(?:(?:Lcw2|Lcr2|Lhf|Lhu)\.)?(" + "|".join(CNAME) + r")\(")
    while True:
        m = pat.search(text, i)
        if not m:
            out += text[i:]
            return out
        n = m.group(1)
        po = m.end() - 1
        pc = close_paren(text, po)
        args = split_top(text[po + 1:pc])
        assert len(args) == len(PARAMS[n]), (n, len(args), len(PARAMS[n]))
        keep = (["hd"] if n in HDN else []) + [fix_calls(a) for k, a in enumerate(args) if k not in DROPS[n]] + (EXN if n in HASX else [])
        out += text[i:m.start()] + CNAME[n] + "(" + ", ".join(keep) + ")"
        i = pc + 1

def tsub(s, n):
    for a, b in SUBS.get(n, {}).items():
        s = re.sub(r"(?<![A-Za-z0-9_.])" + a + r"(?![A-Za-z0-9_.])", b, s)
    return s

def copy(f, n):
    hdr, body = DEFS[f][n]
    hdr = hdr.replace("\n", " ")
    if n in HDN:
        assert hdr.count(OXF) == 1, n
        hdr = hdr.replace(OXF, "Lcr2.OX(hd, ")
    sub = lambda s: tsub(s.replace("Lcw2.chw(w, d, z, I, N, n, e)", START).replace("chw(w, d, z, I, N, n, e)", START), n)
    name, ps, ret = hdr_split(sub(hdr))
    ps2 = (["-hd: Bool"] if n in HDN else []) + [p for k, p in enumerate(ps) if k not in DROPS[n]]
    if n in HASX:
        inb = "inb" if "inb" in PARAMS[n] else "inb2"
        ps2 += [x.replace("INB", inb) for x in EXTRA]
    ret = fix_calls(qualify(ret, f))
    ps2 = [fix_calls(qualify(p, f)) for p in ps2]
    b = fix_calls(qualify(sub("\n".join(body)), f)) if n not in FBODY else FBODY[n]
    whole = ", ".join(ps2) + " " + ret + "\n" + (b if n not in FBODY else "")
    left = [p for k, p in enumerate(PARAMS[n]) if k in DROPS[n] and re.search(r"(?<![A-Za-z0-9_.])" + p + r"(?![A-Za-z0-9_])", whole)]
    if left:
        raise Exception(f"{n}: dropped names still used: {left}")
    return f"def {CNAME[n]}({', '.join(ps2)}) -> {ret}:\n{b}\n"

XIMP = [("./lhv.bend", "Lhv"), ("./lrd.bend", "Lrd"), ("../../../deflate/proof/topa.bend", "Ta"), ("../../../gzip-frame/proof/gch2.bend", "H2"),
         ("../../../gzip-frame/proof/gds.bend", "Gds")]

def imports():
    seen, out = {}, []
    for f in SRC:
        for l in SRCS[f]:
            if l.startswith("import "):
                m = re.match(r"import (\S+)( as (\S+))?$", l)
                al = m.group(3) or m.group(1)
                if al in seen:
                    assert seen[al] == m.group(1), (al, seen[al], m.group(1))
                    continue
                seen[al] = m.group(1)
                out.append(l)
    for p, al in XIMP:
        if al not in seen:
            seen[al] = p
            out.append(f"import {p} as {al}")
    for f, al in SRC.items():
        if al not in seen:
            seen[al] = "./" + f + ".bend"
            out.append(f"import ./{f}.bend as {al}")
    return out, seen

HEAD = """# The first round (PAR-PLAN.md 11): C.start's chain swapped into the
# first view. run.bend's first chain call has no views (ch_round at Nil
# keeps the chain), so the second meets C.start's chain sch(e), which is not
# a CRI state (no dn at its stop; at N = 0 no VR's hr). Swapped into a view
# (base 0) it is a fresh reader at AFirst there: SWS gives lcw2's SWW for it
# (j False, P = 0, G = [], done = [], orest = out). The round lemmas after
# the swap are copied from lcw2 / lcr2 / lhf / lhu as NAME0 with the chain
# before the swap read as sch(e) and every fact of the view before dropped
# (they never use them). FIRST: the round from the start at a first view
# given as VR over any view before it (V0: some I0, N0, eof0, base 0, stop0:
# only its record's fields of the first view are used) gives lhv's RRJ:
# CRI after it, at the junk. FROUNDS: ch_rounds from the start; an empty
# SNone view keeps the start.
# Written by gen_lfst.py.
"""

AV = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)))"
SWV = "SWS(K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, (inb - base : U32), Wb, hz0, hwb0, hch0)"

def call(n, m):
    # a call of copy n, its kept parameters given by name (m: overrides)
    ks = (["hd"] if n in HDN else []) + [p for k, p in enumerate(PARAMS[n]) if k not in DROPS[n]] + (EXN if n in HASX else [])
    return CNAME[n] + "(" + ", ".join(m.get(p, p) for p in ks) + ")"

FBODY = {
    "RNONEW": "  (Lcw2.ENONE(sch(e), " + AV + ", n2, inb, eof2, stop2, base, t, h, fuel, lim, e, hne), "
              + call("RNONE3", {"G": "[]", "hnf": "NFS0(e)", "sw": SWV}) + ")",
    "RGOTW": "  " + call("RGOT3", {"G": "[]", "hnf": "NFS0(e)", "sw": SWV}),
}

def part1():
    return [copy(f, n) for (f, n) in COPY]

A2 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, I2, N2)))"

def tup(xs):
    # nested pairs (x0, (x1, (.. xn)))
    return xs[0] if len(xs) == 1 else "(" + xs[0] + ", " + tup(xs[1:]) + ")"

TUPSWR = tup(["{==}", "{==}", "0n", "(0 - dd : U32)", "[]", "0", "[]", "List.drop(&2, U32, z, Nat.add(I2, 0n))", "out",
              "SWZ(d2, z, I2, N2, n2, e, (0 - dd : U32))", "{==}", "hp", "Nt.lt0(N2)", tup(["{==}", "{==}", "{==}"]),
              "{==}", "{==}", "{==}", "SWC(K, z, I2, out, hch)", "{==}"])

# the start chain, and the swap of it into a first view (at bit 0 - dd)
PART2_HEAD = """# The start chain (C.start's)
def sch(+e: Nat) -> C.Ch:
  C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, e), 0, []}

# The start chain has no RFull
def NFS0(+e: Nat) -> {Lnf.nfc(sch(e)) == True{} : Bool}:
  {==}

# 3 + (N2 - 0) < 4 + N2
def SWM(+N2: Nat) -> {Nat.is_lt(Nat.add(3n, Nat.sub(N2, 0n)), 4n+N2) == True{} : Bool}:
  %Equal.sym(Nat, Nat.sub(N2, 0n), N2, Arr.AR.sub0(N2)) : {Nat.is_lt(Nat.add(3n, _), 4n+N2) == True{} : Bool}
  Nt.lt.self(N2)

# The swapped start's reader state: at_byte of the view, nothing out
def SWZ(+d2: Nat, +z: List<&2, U32>, +I2: Nat, +N2: Nat, +n2: U32, +e: Nat, +p: U32) -> {W.Wz{D.Br{A2, p, n2, 0, 0}, Array.new(U32, e, 0), 0, W.PEnd{}, True{}} == Rr.at_byte(H2.AZ(d2, Gj.ZW(z, I2, N2)), p, n2, Arr.AR.toArr(Pk.packr(e, [])), 0) : W.Wz}:
  %Equal.sym(Array<U32>, Array.new(U32, e, 0), Arr.AR.toArr(Pk.packr(e, [])), Gds.ZN(e)) : {W.Wz{D.Br{A2, p, n2, 0, 0}, _, 0, W.PEnd{}, True{}} == Rr.at_byte(H2.AZ(d2, Gj.ZW(z, I2, N2)), p, n2, Arr.AR.toArr(Pk.packr(e, [])), 0) : W.Wz}
  {==}

# CH at I2 + 0 from CH at I2
def SWC(+K: R4.Km, +z: List<&2, U32>, +I2: Nat, +out: List<&2, U32>, +hch: R4.CH(K, True{}, List.drop(&2, U32, z, I2), out)) -> R4.CH(K, True{}, List.drop(&2, U32, z, Nat.add(I2, 0n)), out):
  %Equal.sym(Nat, Nat.add(I2, 0n), I2, Arr.C4.Nat.add_zero(I2)) : R4.CH(K, True{}, List.drop(&2, U32, z, _), out)
  hch

# The swapped start's RI (lround's CI.r): RH at P = 0
def SWR(+K: R4.Km, +d2: Nat, +z: List<&2, U32>, +I2: Nat, +N2: Nat, +n2: U32, +eof2: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +dd: U32,
    +hp: {U32.to_nat((0 - dd : U32)) == 0n : Nat}, +hch: R4.CH(K, True{}, List.drop(&2, U32, z, I2), out))
    -> Lr.CI.r(C.swap(sch(e), A2, n2, dd, eof2), K, d2, z, I2, N2, n2, eof2, e, lim, Q, out, Wb, [], Nat.add(3n, Nat.sub(N2, 0n))):
  TUPSWR

# The swapped start's CI.o: no output, W = Wb = []
def SWO(+out: List<&2, U32>) -> Lr.OUP(0n, [], out, [], []):
  ([], ({==}, ({==}, (St.onto(out, []), Equal.sym(List<&2, U32>, Lk.lapp(St.onto(out, []), []), St.onto(out, []), Lk.lapp.nil(St.onto(out, [])))))))

# The swapped start's reader has no buffered bits (stk False)
def SWK(+x: Nat) -> {Nat.is_lt(Ta.d8(x), 0n) == False{} : Bool}:
  Nt.lt0(Ta.d8(x))

# The start chain swapped into a view of z at I2 (base dd, its first bit
# at 0 - dd: 0): a fresh reader at AFirst, P = 0, nothing out (G = [], W =
# Wb = []), the member's rest from I2 decoding to out (CH at first)
def SWS(+K: R4.Km, +d2: Nat, +z: List<&2, U32>, +I2: Nat, +N2: Nat, +n2: U32, +eof2: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +dd: U32,
    +Wb: List<&2, U32>, +hp: {U32.to_nat((0 - dd : U32)) == 0n : Nat}, +hwb: Lr.OUP(0n, [], out, [], Wb), +hch: R4.CH(K, True{}, List.drop(&2, U32, z, I2), out))
    -> Lcw2.SWW(C.swap(sch(e), A2, n2, dd, eof2), K, d2, z, I2, N2, n2, eof2, e, lim, Q, out, Wb, []):
  (Nat.add(3n, Nat.sub(N2, 0n)), (False{}, (SWM(N2), ((SWR(K, d2, z, I2, N2, n2, eof2, e, lim, Q, out, Wb, dd, hp, hch), ({==}, hwb)), SWK(U32.to_nat((0 - dd : U32)))))))
""".replace("A2", A2).replace("TUPSWR", TUPSWR)

# ---- part 2 (after the copies): the first round and the rounds from the start
P0 = ("+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, "
      "+Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, "
      "+h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, "
      "+hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}")
A0 = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e"
V0P = "+I0: Nat, +N0: Nat, +eof0: Bool, +base: U32, +stop0: U32"
V0A = "I0, N0, eof0, base, stop0"
TOD = ("-K: R4.Km, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -out: List<&2, U32>, -Wb: List<&2, U32>, -ml: Nat, -e0: Nat, "
       "-Pv: Nat, -Q6: Nat, -e32: Nat, -B: Nat, -Tq: Lcr2.Vq, -fuel: Nat, -base: U32")
TOP = TOD.replace('-', '+')
TO = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base"
TRD = TOD + ", -I0: Nat, -N0: Nat, -eof0: Bool, -stop0: U32"
TR = TO + ", I0, N0, eof0, stop0"
HWB = "+hwb0: Lr.OUP(0n, [], out, [], Wb)"
OUT2 = "List.append(&2, U32, Lk.rev_onto(J, []), out)"
WB2 = "Lk.lapp(Wb, J)"

def VRT(vs, I="I0", N="N0", eof="eof0", base="base", stop="stop0", hd="False{}"):
    # hd: the views' head is the first view (lcr2's VR index)
    return f"Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, {hd}, {I}, {N}, {eof}, {base}, {stop}, {vs}, Tq>"

def FVT(vs):
    return f"FV({vs}, base, K, z, out)"

def CRS(vs, h):
    return f"C.Cr{{sch(e), base, Lrg.vsxs(z, {vs}, ml, e0), {h}}}"

def RRJT(cr, mo):
    return f"Lhv.RRJ(C.ch_round({cr}, fuel, lim, e), {mo}, False{{}}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)"

VDF = "Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2"
VD = "Lrg.Vd{" + VDF + "}"
SV = f"Lrg.vsx(z, {VD}, ml, e0)"
AV0 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2)))"
VDZF = "zI, zN, zn, zd, False{}, zk, zinb, zeof, zvs, zstop"

def FVR(vdf):
    # fv along ev (vds = Con{vd2, vt}) and hvd (vd2 = Vd{vdf})
    return f"(%hvd : FV(Con{{_, vt}}, base, K, z, out); (%ev : FV(_, base, K, z, out); fv))"

def FVX(f, vdf):
    return f"{f}({vdf}, vt, base, K, z, out, {FVR(vdf)})"

FVPAR = ("+I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +t: List<&2, Lrg.Vd>, "
         "+base: U32, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +fv: FV(Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, t}, base, K, z, out)")
RECN = ("+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, "
        "+hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx")
RECG = ("+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, "
        "+key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx")
RECZ = "+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd"

def ZFV():
    return f"SEL(vt, base, K, z, out, zn, (%hvd : Lcr2.ZE(Lrg.vsx(z, _, ml, e0)); hz), {FVX('FVT', VDZF)})"

def RNJ(h):
    return (f"Lrd.RXJ(C.Cr{{sch(e), base, Con{{Lrg.vsx(z, vd2, ml, e0), Lrg.vsxs(z, vt, ml, e0)}}, {h}}}, Nat.add(B, Lcr2.mesv(B, vt)), False{{}}, "
            f"K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, "
            + call("RN1", {"I": "I0", "h": h, "hz0": FVX("FVP", VDF), "hch0": FVX("FVC", VDF)}) + ")")

def RGJ(h):
    hsg = f"(%hvd : Lcr2.SGE(Lrg.vsx(z, _, ml, e0), {AV0}, n2, inb2, eof2, stop2, key); hsg)"
    vr1 = (f"Lcr2.RG{{{VD}, vt, {{==}}, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, "
           f"{hsg}, pv, ok2, k2, vs2, {{==}}, vx}}")
    return (f"FRG(Lcr2.hitv({SV}, sch(e), base, lim, e), Lhf.hflv({SV}, sch(e), base, lim, e), {A0}, {V0A}, hd, {h}, vt, inb2, Sx, N2, d2, n2, eof2, "
            f"P2, vv2, stop2, hy2, hB, key, hyk, pv, ok2, k2, vs2, vx, {hsg}, {FVX('FVP', VDF)}, hwb0, {FVX('FVC', VDF)}, {vr1}, {{==}}, {{==}})")

def part2():
    o = []
    o.append(f"""# The first views' facts: the first view's first bit at 0 past base, the
# member from its first byte decoding to out (CH at the first member); past
# an empty view (n = 0, the chain stays the start) the same of the next
def sel(+b: Bool, X: Data) -> Data:
  match b:
    case True{{}}:
      X
    case False{{}}:
      Unit

def FV(+vs: List<&2, Lrg.Vd>, +base: U32, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>) -> Data:
  match vs:
    case Nil{{}}:
      Unit
    case Con{{+v, +t}}:
      match v:
        case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs2, +stop}}:
          Sigma<&2, &2, {{U32.to_nat((0 - (inb - base : U32) : U32)) == 0n : Nat}}, _ => Sigma<&2, &2, R4.CH(K, True{{}}, List.drop(&2, U32, z, I), out), _ => sel(U32.is_eq(n, 0), FV(t, base, K, z, out))>>

def FVP({FVPAR}) -> {{U32.to_nat((0 - (inb - base : U32) : U32)) == 0n : Nat}}:
  match fv:
    case (+a, +r):
      a

def FVC({FVPAR}) -> R4.CH(K, True{{}}, List.drop(&2, U32, z, I), out):
  match fv:
    case (+a, +r):
      match r:
        case (+c, +x):
          c

def FVT({FVPAR}) -> sel(U32.is_eq(n, 0), FV(t, base, K, z, out)):
  match fv:
    case (+a, +r):
      match r:
        case (+c, +x):
          x

def SEL(+t: List<&2, Lrg.Vd>, +base: U32, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +n: U32, +hz: {{U32.is_eq(n, 0) == True{{}} : Bool}}, +x: sel(U32.is_eq(n, 0), FV(t, base, K, z, out))) -> FV(t, base, K, z, out):
  (%hz : sel(_, FV(t, base, K, z, out)); x)

# A hit view's round from the start (b: a hit, f: its flag): RXJ over
# ROUNDG0 / ROUNDHF0, or HTF over RTK0's FTO (with the view record vr1)
def FRG(+b: Bool, +f: Bool, {P0}, {V0P}, -hd: Bool, +h: Bool, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +P2: Nat, +vv2: Nat, +stop2: U32,
    +hy2: Lp.HY(d2, z, Nat.add(I0, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {{Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{{}} : Bool}}, +key: U32,
    +hyk: Lp.HY(d2, z, Nat.add(I0, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: {VRT("vt", "Nat.add(I0, Sx)", "N2", "eof2", "inb2", "stop2")}, +ok2: Bool, +k2: U32, +vs2: U32,
    +vx: Lcr2.OX(hd, ok2, z, Q, lim, e0, ml, Pv, Q6, e32, Nat.add(I0, Sx), Sx, N2, n2, d2, k2, inb2), +hsg: Lcr2.SGE({SV}, {AV0}, n2, inb2, eof2, stop2, key),
    +hz0: {{U32.to_nat((0 - (inb2 - base : U32) : U32)) == 0n : Nat}}, {HWB}, +hch0: R4.CH(K, True{{}}, List.drop(&2, U32, z, Nat.add(I0, Sx)), out),
    +vr1: {VRT("Con{" + VD + ", vt}", hd="hd")}, +hb: {{Lcr2.hitv({SV}, sch(e), base, lim, e) == b : Bool}}, +hf: {{Lhf.hflv({SV}, sch(e), base, lim, e) == f : Bool}})
    -> {RRJT(CRS("Con{" + VD + ", vt}", "h"), "Lcr2.mesv(B, Con{" + VD + ", vt})")}:
  match b:
    case False{{}}:
      Lrd.RXJ(C.Cr{{sch(e), base, Con{{{SV}, Lrg.vsxs(z, vt, ml, e0)}}, h}}, Nat.add(B, Lcr2.mesv(B, vt)), False{{}}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, {call("ROUNDG", {"s": SV, "I": "I0", "hnh": "hb"})})
    case True{{}}:
      match f:
        case False{{}}:
          Lrd.RXJ(C.Cr{{sch(e), base, Con{{{SV}, Lrg.vsxs(z, vt, ml, e0)}}, h}}, Nat.add(B, Lcr2.mesv(B, vt)), False{{}}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, {call("ROUNDHF", {"s": SV, "I": "I0", "hh": "hb", "hfl": "hf"})})
        case True{{}}:
          Lhv.HTF(C.ch_round(C.Cr{{sch(e), base, Con{{{SV}, Lrg.vsxs(z, vt, ml, e0)}}, h}}, fuel, lim, e), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hk, {V0A}, hd, Con{{{VD}, vt}}, False{{}}, {call("RTK", {"I": "I0", "p": "pq", "hh": "hb", "hfl": "hf"})}, vr1)

# The first round from the start at views vds (VR over any view before
# them: I0, N0, eof0, stop0 are not used): the start kept (FK: no view, or
# an empty one) or lhv's RRJ (FJ: CRI after it, at the junk)
type FR<-vds: List<&2, Lrg.Vd>, -h: Bool, -hd: Bool, {TRD}> is Data:
  FK{{vt: List<&2, Lrg.Vd>, eq: {{C.ch_round({CRS("vds", "h")}, fuel, lim, e) == {CRS("vt", "False{}")} : C.Cr}}, pv: {VRT("vt", hd="hd")}, fv: {FVT("vt")}}}
  FJ{{rj: {RRJT(CRS("vds", "h"), "Lcr2.mesv(B, vds)")}}}

def FIRST(+vds: List<&2, Lrg.Vd>, {P0}, {V0P}, +h: Bool, -hd: Bool, +vr: {VRT("vds", hd="hd")}, +fv: {FVT("vds")}, {HWB}) -> FR<vds, h, hd, {TR}>:
  match vr:
    case Lcr2.RE{{+ev, +et}}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, [], ev) : FR<_, h, hd, {TR}>
      FK{{[], {{==}}, Lcr2.RE{{{{==}}, et}}, Unit{{}}}}
    case Lcr2.RZ{{{RECZ}}}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : FR<_, h, hd, {TR}>
      FK{{vt, ROUNDZ0(Lrg.vsx(z, vd2, ml, e0), z, I0, e, base, vt, ml, e0, h, fuel, lim, hz), pv, {ZFV()}}}
    case Lcr2.RN{{{RECN}}}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : FR<_, h, hd, {TR}>
      FJ{{{RNJ("h")}}}
    case Lcr2.RG{{{RECG}}}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : FR<_, h, hd, {TR}>
      %Equal.sym(Lrg.Vd, vd2, {VD}, hvd) : FR<Con{{_, vt}}, h, hd, {TR}>
      FJ{{{RGJ("h")}}}

# The rounds from the start: kept (FS), or RD-shaped (FD): the round at vt1
# swaps the start (CRI after it at the junk J; le / st: the measure) and
# lrd's ROUNDS3 runs the p rounds left (ro)
type FO<-k: Nat, -vds: List<&2, Lrg.Vd>, {TOD}> is Data:
  FS{{vt: List<&2, Lrg.Vd>, eq: {{C.ch_rounds(k, {CRS("vds", "False{}")}, fuel, lim, e) == {CRS("vt", "False{}")} : C.Cr}}}}
  FD{{vt1: List<&2, Lrg.Vd>, p: Nat, J: List<&2, U32>, cz2: Lcr2.Cz, h2: Bool, eq: {{C.ch_rounds(k, {CRS("vds", "False{}")}, fuel, lim, e) == C.ch_rounds(p, Lcr2.crz(cz2, z, e, ml, e0, h2), fuel, lim, e) : C.Cr}},
     ro: Lrd.RO3<p, cz2, h2, K, z, e, lim, Q, {OUT2}, {WB2}, ml, e0, Pv, Q6, e32, B, Tq, fuel>,
     le: {{Nat.is_lt(Lcr2.mesv(B, vt1), Lcr2.mes(cz2, z, e, {OUT2}, B)) == False{{}} : Bool}}, st: {{Bool.or(False{{}}, Nat.is_lt(Lcr2.mes(cz2, z, e, {OUT2}, B), Lcr2.mesv(B, vt1))) == True{{}} : Bool}}}}

# FD alone (lfc's first batch has rounds left and a nonempty first view)
type FJ<-k: Nat, -vds: List<&2, Lrg.Vd>, {TOD}> is Data:
  FJD{{vt1: List<&2, Lrg.Vd>, p: Nat, J: List<&2, U32>, cz2: Lcr2.Cz, h2: Bool, eq: {{C.ch_rounds(k, {CRS("vds", "False{}")}, fuel, lim, e) == C.ch_rounds(p, Lcr2.crz(cz2, z, e, ml, e0, h2), fuel, lim, e) : C.Cr}},
     ro: Lrd.RO3<p, cz2, h2, K, z, e, lim, Q, {OUT2}, {WB2}, ml, e0, Pv, Q6, e32, B, Tq, fuel>,
     le: {{Nat.is_lt(Lcr2.mesv(B, vt1), Lcr2.mes(cz2, z, e, {OUT2}, B)) == False{{}} : Bool}}, st: {{Bool.or(False{{}}, Nat.is_lt(Lcr2.mes(cz2, z, e, {OUT2}, B), Lcr2.mesv(B, vt1))) == True{{}} : Bool}}}}

# ch_rounds keeps a chain with no views
def CR0(+p: Nat, -c: C.Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat) -> {{C.ch_rounds(p, C.Cr{{c, base, [], False{{}}}}, fuel, lim, e) == C.Cr{{c, base, [], False{{}}}} : C.Cr}}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      CR0(q, c, base, fuel, lim, e)

# run.bend's first chain call (no views) keeps the start
def FCH0(+k: Nat, +fuel: Nat, +lim: U32, +e: Nat) -> {{C.chain(k, fuel, [], C.start(e), lim, e) == C.Cr{{sch(e), 0, [], False{{}}}} : C.Cr}}:
  CR0(k, sch(e), 0, fuel, lim, e)

# Exported: a swapping round first: ROUNDS3 after it (FD alone)
def FOJD(+p: Nat, +vs: List<&2, Lrg.Vd>, {P0}, +base: U32, +rj: {RRJT(CRS("vs", "False{}"), "Lcr2.mesv(B, vs)")}) -> FJ<1n+p, vs, {TO}>:
  match rj:
    case (+J, +r1):
      match r1:
        case (+cz2, +r2):
          match r2:
            case (+h2, +r3):
              match r3:
                case (+eq, +r4):
                  match r4:
                    case (+cri, +r5):
                      match r5:
                        case (+le, +st):
                          FJD{{vs, p, J, cz2, h2, Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round({CRS("vs", "False{}")}, fuel, lim, e), Lcr2.crz(cz2, z, e, ml, e0, h2), eq),
                            Lrd.ROUNDS3(p, cz2, h2, K, z, e, lim, Q, {OUT2}, {WB2}, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, cri), le, st}}

# FD from FJ
def FOJW(+p: Nat, +vs: List<&2, Lrg.Vd>, {TOP}, +fj: FJ<1n+p, vs, {TO}>) -> FO<1n+p, vs, {TO}>:
  match fj:
    case FJD{{+vt1, +p2, +J, +cz2, +h2, +eq, +ro, +le, +st}}:
      FD{{vt1, p2, J, cz2, h2, eq, ro, le, st}}

# a swapping round first: ROUNDS3 after it
def FOJ(+p: Nat, +vs: List<&2, Lrg.Vd>, {P0}, +base: U32, +rj: {RRJT(CRS("vs", "False{}"), "Lcr2.mesv(B, vs)")}) -> FO<1n+p, vs, {TO}>:
  FOJW(p, vs, {TO}, FOJD(p, vs, {A0}, base, rj))

# an empty view first: the start kept, then the rest
def FOZ(+p: Nat, +vd2: Lrg.Vd, +vt: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +base: U32,
    +eqz: {{C.ch_round(C.Cr{{sch(e), base, Con{{Lrg.vsx(z, vd2, ml, e0), Lrg.vsxs(z, vt, ml, e0)}}, False{{}}}}, fuel, lim, e) == {CRS("vt", "False{}")} : C.Cr}}, +fo: FO<p, vt, {TO}>) -> FO<1n+p, Con{{vd2, vt}}, {TO}>:
  match fo:
    case FS{{+vt2, +eq2}}:
      FS{{vt2, Equal.trans(C.Cr, C.ch_rounds(1n+p, {CRS("Con{vd2, vt}", "False{}")}, fuel, lim, e), C.ch_rounds(p, {CRS("vt", "False{}")}, fuel, lim, e), {CRS("vt2", "False{}")},
        Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round({CRS("Con{vd2, vt}", "False{}")}, fuel, lim, e), {CRS("vt", "False{}")}, eqz), eq2)}}
    case FD{{+vt1, +p2, +J, +cz2, +h2, +eq2, +ro, +le, +st}}:
      FD{{vt1, p2, J, cz2, h2, Equal.trans(C.Cr, C.ch_rounds(1n+p, {CRS("Con{vd2, vt}", "False{}")}, fuel, lim, e), C.ch_rounds(p, {CRS("vt", "False{}")}, fuel, lim, e), C.ch_rounds(p2, Lcr2.crz(cz2, z, e, ml, e0, h2), fuel, lim, e),
        Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round({CRS("Con{vd2, vt}", "False{}")}, fuel, lim, e), {CRS("vt", "False{}")}, eqz), eq2), ro, le, st}}

# Exported: k rounds from the start at views vds (run.bend's second chain
# call: C.chain(k, fuel, vsxs(z, vds, ml, e0), C.Cb{{sch(e), base}}, lim, e)
# is this ch_rounds)
def FROUNDS(+k: Nat, +vds: List<&2, Lrg.Vd>, {P0}, {V0P}, -hd: Bool, +vr: {VRT("vds", hd="hd")}, +fv: {FVT("vds")}, {HWB}) -> FO<k, vds, {TO}>:
  match k:
    case 0n:
      FS{{vds, {{==}}}}
    case 1n+(+p):
      match vr:
        case Lcr2.RE{{+ev, +et}}:
          %Equal.sym(List<&2, Lrg.Vd>, vds, [], ev) : FO<1n+p, _, {TO}>
          FS{{[], CR0(p, sch(e), base, fuel, lim, e)}}
        case Lcr2.RZ{{{RECZ}}}:
          %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : FO<1n+p, _, {TO}>
          FOZ(p, vd2, vt, {TO}, ROUNDZ0(Lrg.vsx(z, vd2, ml, e0), z, I0, e, base, vt, ml, e0, False{{}}, fuel, lim, hz), FROUNDS(p, vt, {A0}, {V0A}, hd, pv, {ZFV()}, hwb0))
        case Lcr2.RN{{{RECN}}}:
          %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : FO<1n+p, _, {TO}>
          FOJ(p, Con{{vd2, vt}}, {A0}, base, {RNJ("False{}")})
        case Lcr2.RG{{{RECG}}}:
          %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : FO<1n+p, _, {TO}>
          %Equal.sym(Lrg.Vd, vd2, {VD}, hvd) : FO<1n+p, Con{{_, vt}}, {TO}>
          FOJ(p, Con{{{VD}, vt}}, {A0}, base, {RGJ("False{}")})
""")
    return o

if __name__ == "__main__":
    ims, als = imports()
    parts = [HEAD + "\n".join(ims) + "\n", PART2_HEAD]
    parts += part1()
    parts += part2()
    open(sys.argv[1], "w").write("\n".join(parts))
