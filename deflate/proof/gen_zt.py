# Chunk DFH aliases over variables for their zero trees.
# A comparison that unfolds WKP against DFP(..) evaluates every Pk.Zt(17n)
# / Pk.Zt(15n) in it (2^17 leaves each) on both sides. The proofs (WKBg,
# WKDg) are stated over variables Z17, Z15 for them and the aliases are
# instantiated with the trees, so the conversions that remain are
# instances (rigid), except WKB's result against the other file's WK.
# usage: python3 proof/gen_zt.py FILE, on a file fresh from its generator.
# Regenerate the three together, in this order (gen_dfw4 and gen_bdfh read
# the untransformed dfx / dfw4):
#   python3 proof/gen_dfx.py proof/entile7.bend proof/dfx.bend
#   python3 proof/gen_dfw4.py proof/dfx.bend proof/dfw4.bend
#   python3 proof/gen_bdfh.py proof/bdfh.bend proof/broom.bend
#   for f in dfx dfw4 bdfh; do python3 proof/gen_zt.py proof/$f.bend; done
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__)) + "/"
p = sys.argv[1]
s = open(p).read()

def zsub(t):
    return t.replace("Pk.Zt(17n)", "Z17").replace("Pk.Zt(15n)", "Z15")

def split_top(t):
    out, d, cur = [], 0, ""
    for ch in t:
        if ch in "({[<":
            d += 1
        elif ch in ")}]>" and not (ch == ">" and cur.endswith("=")) and not (ch == ">" and cur.endswith("-")):
            d -= 1
        if ch == "," and d == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out

def getdef(src, name):
    a = src.index("\ndef " + name + "(") + 1
    b = src.find("\ndef ", a + 1)
    b = len(src) if b < 0 else b + 1
    d = src[a:b]
    m = re.search(r"\n(#[^\n]*\n)+\s*$", d)
    if m:
        b = a + m.start() + 1
        d = src[a:b]
    return a, b, d

def parse_head(head, name):
    # def NAME(params) -> RET:
    i = len("def " + name + "(")
    d = 1
    j = i
    while d:
        if head[j] == "(":
            d += 1
        elif head[j] == ")":
            d -= 1
        j += 1
    params = head[i:j - 1]
    ret = head[j:].strip()
    assert ret.startswith("->") and ret.endswith(":"), ret
    return split_top(params), ret[2:-1].strip()

def pname(x):
    return x.lstrip("+-").split(":")[0].strip()

dfx = "Dx." if "import ./dfx.bend as Dx\n" in s and "\ndef WKP(" not in s else ""
out = s

if "\ndef WKP(" in s:
    a, b, d = getdef(out, "WKP")
    head, body = d.split("\n", 1)
    ps, ret = parse_head(head, "WKP")
    args = ", ".join(pname(x) for x in ps)
    new = ("# WKP over variables for its zero trees: the proofs are stated over\n"
           "# them, so a use is an instance and meets WKP2 syntactically\n"
           f"def WKP2({', '.join(ps)}, +Z17: Arr.D.BT, +Z15: Arr.D.BT) -> Data:\n{zsub(body).rstrip()}\n\n"
           f"def WKP({', '.join(ps)}) -> Data:\n  WKP2({args}, Pk.Zt(17n), Pk.Zt(15n))\n\n")
    out = out[:a] + new + out[b:]
    # PCKP holds WKP2 instances
    a, b, d = getdef(out, "PCKP")
    d = re.sub(r"\bWKP\(([^()]*)\)", r"WKP2(\1, Pk.Zt(17n), Pk.Zt(15n))", d)
    out = out[:a] + d + out[b:]
    # WK2: the result alias of the other file, over the variables
    a, b, d = getdef(out, "WKB")
    head, body = d.split("\n", 1)
    ps, ret = parse_head(head, "WKB")
    m = re.match(r"(\w+)\.WK\((.*)\)$", ret)
    al = m.group(1)
    imp = re.search(r"import \./(\w+)\.bend as " + al + r"\n", out).group(1)
    wsrc = open(D + imp + ".bend").read()
    _, _, wd = getdef(wsrc, "WK")
    whead, wbody = wd.split("\n", 1)
    wps, _ = parse_head(whead, "WK")
    wk2 = (f"# {al}.WK over the zero-tree variables\n"
           f"def WK2({', '.join(wps)}, +Z17: Arr.D.BT, +Z15: Arr.D.BT) -> Data:\n{zsub(wbody).rstrip()}\n\n")
    names = [pname(x) for x in ps]
    iw = names.index("w")
    iq = names.index("Q")
    wargs = ", ".join(pname(x) for x in wps)
    gps = ps[:iq + 1] + ["+Z17: Arr.D.BT", "+Z15: Arr.D.BT"] + ps[iq + 1:iw] + [f"w: WKP2({wargs}, Z17, Z15)"] + ps[iw + 1:]
    g = (f"def WKBg({', '.join(gps)}) -> WK2({wargs}, Z17, Z15):\n{zsub(body).rstrip()}\n\n")
    nps = ps[:iw] + [f"w: WKP2({wargs}, Pk.Zt(17n), Pk.Zt(15n))"] + ps[iw + 1:]
    call = names[:iq + 1] + ["Pk.Zt(17n)", "Pk.Zt(15n)"] + names[iq + 1:]
    nb = f"def WKB({', '.join(nps)}) -> {ret}:\n  WKBg({', '.join(call)})\n\n"
    out = out[:a] + wk2 + g + nb + out[b:]

if "\ndef WKD(" in out:
    a, b, d = getdef(out, "WKD")
    head, body = d.split("\n", 1)
    ps, ret = parse_head(head, "WKD")
    m = re.match(r"(\w+\.)?WKP\((.*)\)$", ret)
    pre = m.group(1) or ""
    wargs = m.group(2)
    hm = re.search(r"\b(Bk|E6)\.HM\(([^()]*)\)", body)
    hal, hargs = hm.group(1), hm.group(2)
    imp = re.search(r"import \./(\w+)\.bend as " + hal + r"\n", out).group(1)
    hsrc = open(D + imp + ".bend").read()
    _, _, hd = getdef(hsrc, "HM")
    _, hret = parse_head(hd.split("\n", 1)[0], "HM")
    lp = re.search(r"import \./lzp\.bend as (\w+)\n", out).group(1)
    hty = zsub(hret).replace("P.mperf(", lp + ".mperf(")
    names = [pname(x) for x in ps]
    iq = names.index("Q")
    gps = ps[:iq + 1] + ["+Z17: Arr.D.BT", "+Z15: Arr.D.BT", "+hz17: {Arr.AR.perf(17n, Z17) == True{} : Bool}", f"+hM: {hty}"] + ps[iq + 1:]
    gb = zsub(body).replace("Pk.Zt.perf(17n)", "hz17").replace(hm.group(0), "hM")
    g = f"def WKDg({', '.join(gps)}) -> {pre}WKP2({wargs}, Z17, Z15):\n{gb.rstrip()}\n\n"
    call = names[:iq + 1] + ["Pk.Zt(17n)", "Pk.Zt(15n)", "Pk.Zt.perf(17n)", hm.group(0)] + names[iq + 1:]
    nb = f"def WKD({', '.join(ps)}) -> {pre}WKP2({wargs}, Pk.Zt(17n), Pk.Zt(15n)):\n  WKDg({', '.join(call)})\n\n"
    out = out[:a] + g + nb + out[b:]

open(p, "w").write(out)
