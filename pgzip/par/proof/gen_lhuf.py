# Writes lhuf.bend from deflate/proof/whuf.bend: the slices of seg.bend
# against the model. Run from its directory: python3 gen_lhuf.py OUT
import re
import sys

SRC = open("../../../deflate/proof/whuf.bend").read() + "\n\n"
NAMES = re.findall(r"(?m)^def ([\w.]+)\(", SRC)


WDY = open("../../../deflate/proof/wdyn.bend").read() + "\n\n"


def block(n, SRC=SRC):
    i = SRC.index("\ndef %s(" % n) + 1
    j = SRC.index("\n\n", i)
    return SRC[i:j] + "\n"


def pre(t):
    """whuf's own names seen from outside"""
    for n in sorted(NAMES, key=len, reverse=True):
        t = re.sub(r"(?<![\w.])(?<!def )%s\(" % re.escape(n), "Wh.%s(" % n, t)
    return t


def split(t):
    """a def's parameters, its result, its body"""
    i = t.index("(")
    d, k = 0, i
    while True:
        d += t[k] in "([{<"
        d -= t[k] in ")]}" or (t[k] == ">" and t[k - 1] not in "=-")
        if d == 0:
            break
        k += 1
    head = t[i + 1:k]
    rest = t[k + 1:]
    j = rest.index(":\n")
    return head, rest[rest.index("->") + 2:j].strip(), rest[j + 2:]


def names(ps):
    """the parameters' names"""
    out, d, last = [], 0, True
    for m in re.finditer(r"[(\[{<>)\]}]|,|[+-]?([\w]+): ", ps):
        c = m[0]
        if c in "([{<":
            d += 1
        elif c in ")]}" or (c == ">" and ps[m.start() - 1] not in "=-"):
            d -= 1
        elif c == ",":
            last = last or d == 0
        elif d == 0 and last:
            out.append(m[1])
            last = False
    return out


LB = "Nat.double(Arr.AR.P2(e))"
OK = lambda t, os: "{Bool.and(Arr.AR.perf(e, %s), R.rep(Tw, e, %s, %s)) == True{} : Bool}" % (t, t, os)
LP = ("+Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +Ga: Arr.D.BT, +hGa: " + OK("Ga", "os") + ", +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}")
HS = "D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}"
RS = "Wp.win(z, I, N)"
AV = f"W.avail(Hb.BR(d, {RS}, n, r), eof)"
HLIMB = "+hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}"
HLIML = HLIMB.replace("+hlim", "+hlimL").replace("Lk.Bd(e)", LB)
DERIV = "  +hlim = Ll.BW(e, Nat.add(U32.to_nat(lim), 15n), hlimL)\n"
out = []
w = out.append

w("""# The lanes decoder's slices (seg.bend) against the model, over one input
# window: deflate/proof/whuf.bend with a lane array standing for the window's
# bytes (lrep.bend). The invariant GI is whuf's own: it speaks of the bytes,
# not of the array. A block header writes nothing, so its slice is the
# window decoder's on any output array. Written by gen_lhuf.py.
import Base
""")
for l in re.findall(r"(?m)^import \./.*$", SRC):
    w(l.replace("import ./", "import ../../../deflate/proof/") + "\n")
for l in re.findall(r"(?m)^import \.\./.*$", SRC):
    w((l.replace("import ../../", "import ../../../") if "import ../../" in l else l.replace("import ../", "import ../../../deflate/")) + "\n")
have = "".join(out)
for l in re.findall(r"(?m)^import \./.*$", WDY):
    l = l.replace("import ./", "import ../../../deflate/proof/") + "\n"
    if l not in have:
        w(l)
w("""import ../../../deflate/proof/whuf.bend as Wh
import ../lane.bend as Ln
import ../seg.bend as P
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./lstored.bend as Ls

""")
LZT = "-w: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Tw: Arr.D.BT, +r2: Hb.RS, +os: List<&2, U32>, +pos: U32, -m: W.Ph, +last: Bool"
w(f"""# Exported: the state w reads on from r2, its lanes stand for os
def LZ({LZT}) -> Data:
  Sigma<&2, &2, Arr.D.BT, t => Sigma<&2, &2, {{w == W.Wz{{Hb.BR(d, rs, n, r2), Arr.AR.toArr(t), pos, m, last}} : W.Wz}}, _ => {OK("t", "os")}>>

def LZ.tr({LZT}, -w2: W.Wz, +q: {{w == w2 : W.Wz}}, h: LZ(w2, d, rs, n, e, Tw, r2, os, pos, m, last)) -> LZ(w, d, rs, n, e, Tw, r2, os, pos, m, last):
  %Equal.sym(W.Wz, w, w2, q) : LZ(_, d, rs, n, e, Tw, r2, os, pos, m, last)
  h

# a Huffman slice's outcome: such a state, what its reader views
def LW({LZT.replace("+r2: Hb.RS, ", "")}, +E: Nat, +V: List<&2, Bool>) -> Data:
  Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, LZ(w, d, rs, n, e, Tw, r2, os, pos, m, last), _ => Sigma<&2, &2, {{Hb.rinv(r2) == True{{}} : Bool}}, _ => {{Hb.rview(rs, E, r2) == V : List<&2, Bool>}}>>>
""")
for eb, ph, nm in [("False{}", "W.PHuf{%s}" % HS, "F"), ("True{}", "W.PHead{}", "T")]:
    w(f"""
def LW.{nm}(-x: D.Cd, -w: W.Wz, +q0: {{w == W.wc_of(x) : W.Wz}}, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +cap: U32, +last: Bool, +Tw: Arr.D.BT, +E: Nat, +os: List<&2, U32>, +pos: U32, +V: List<&2, Bool>,
    h: Ll.RES(x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, Tw, E, {eb}, os, pos, V)) -> LW(w, d, rs, n, e, Tw, os, pos, {ph}, last, E, V):
  match h:
    case (+r2, +h1):
      match h1:
        case (+t, +h2):
          match h2:
            case (+q, +h3):
              match h3:
                case (+hG, +h4):
                  (r2, ((t, (Equal.trans(W.Wz, w, W.wc_of(x), W.Wz{{Hb.BR(d, rs, n, r2), Arr.AR.toArr(t), pos, {ph}, last}}, q0, Equal.cong(D.Cd, W.Wz, c => W.wc_of(c), x, D.Cd{{D.Inf{{Hb.BR(d, rs, n, r2), Arr.AR.toArr(t), cap, pos, last}}, {HS}, {eb}}}, q)), hG)), h4))
""")
SLH = lambda br, out: f"P.sl_huf(({br}, bud), {out}, pos, hs, last, lim)"
KR = "(W.room(pos, lim) / 258 : U32)"
KK = f"W.min({KR}, D.pick(U32.is_lt(16, bud), ((bud - 16 : U32) / 6 : U32), 0))"
w(f"""
# a Huffman slice with room and budget is the loop
def SLH(-br: D.Br, +bud: U32, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool, +lim: U32, +hkr: {{U32.is_eq({KR}, 0) == False{{}} : Bool}}, +hk: {{U32.is_eq({KK}, 0) == False{{}} : Bool}}) -> {{{SLH("br", "out")} == W.wc_of(Ln.codes({KK}, br, out, pos, hs, last)) : W.Wz}}:
  Equal.trans(W.Wz, P.wc_run(U32.is_eq({KR}, 0), U32.is_eq({KK}, 0), {KK}, br, out, pos, hs, last), P.wc_run(False{{}}, U32.is_eq({KK}, 0), {KK}, br, out, pos, hs, last), P.wc_run(False{{}}, False{{}}, {KK}, br, out, pos, hs, last),
    Equal.cong(Bool, W.Wz, c => P.wc_run(c, U32.is_eq({KK}, 0), {KK}, br, out, pos, hs, last), U32.is_eq({KR}, 0), False{{}}, hkr),
    Equal.cong(Bool, W.Wz, c => P.wc_run(False{{}}, c, {KK}, br, out, pos, hs, last), U32.is_eq({KK}, 0), False{{}}, hk))
""")


def gi_of(ret):
    return ret[ret.index("GI("):ret.rindex(")") + 1]


def huf(n, ph, doc):
    """HSK / HSE: the invariant part, then the slice"""
    ps, ret, body = split(block(n + ".r"))
    i = ps.index("h: Ws.WZR(")
    ps = ps[:i].rstrip().rstrip(",").replace("+fast: Bool, ", "")
    gi = gi_of(ret)
    g2 = ret[:ret.index("GI(")]
    fin = "beq" in g2
    V = block(n + ".r")
    V = V[V.index("h: Ws.WZR("):]
    V = V[V.index("Wv.bdrop("):V.index(")))\n") + 1]
    m = re.search(r"Wz\{Hb\.BR\(d, Wp\.win\(z, I, N\), n, r2\), Arr\.AR\.toArr\(Pk\.packr\(e, (.*?)\)\), (Hb\.tsa\(.*?)(, W\.PH)", ret, re.S)
    os2, pos2 = m[1], m[2]
    lines = body.split("\n")
    k = [i for i, l in enumerate(lines) if l.strip() == "case (+hi2, +hv2):"][0]
    b2 = "\n".join(l[12:] for l in lines[k + 1:] if l.strip())
    j = b2.rindex("\n")
    last = b2[j + 1:].strip()
    last = "(" + last[last.index("(hi2" if not fin else "(hfin") + 1:]
    last = last[:len(last) - (last.count(")") - last.count("("))]
    b2 = b2[:j + 1] + "  " + last + "\n"
    GT = gi if not fin else g2[g2.index("Sigma<&2, &2, {Dc.beq"):] + gi + ">"
    w(pre(f"\n# {doc}: the invariant after it\ndef {n}.g({ps}, +r2: Hb.RS, +hi2: {{Hb.rinv(r2) == True{{}} : Bool}}, +hv2: {{Hb.rview({RS}, Wr.ew(xb, eof, N), r2) == {V} : List<&2, Bool>}}) -> {GT}:\n" + b2))
    assert HLIMB in ps
    pl = ps.replace(HLIMB, HLIML) + ", " + LP
    an = names(ps)
    AB = ", ".join("Ll.BW(e, Nat.add(U32.to_nat(lim), 15n), hlimL)" if x == "hlim" else x for x in an)
    ALL = ", ".join(x if x != "hlim" else "hlimL" for x in an) + ", Tw, hTw, Ga, hGa, hB"
    SL = f"P.sl_huf({AV}, Arr.AR.toArr(Ga), pos, {HS}, fin, lim)"
    RT = f"Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, LZ({SL}, d, {RS}, n, e, Tw, r2, {os2}, {pos2}, {ph}, fin), _ => {GT}>>"
    w(pre(f"""
def {n}.k({pl}, h: LW({SL}, d, {RS}, n, e, Tw, {os2}, {pos2}, {ph}, fin, Wr.ew(xb, eof, N), {V})) -> {RT}:
  match h:
    case (+r2, +u1):
      match u1:
        case (+hz, +u2):
          match u2:
            case (+hi2, +hv2):
              (r2, (hz, {n}.g({AB}, r2, hi2, hv2)))
"""))
    mb = split(block(n))[2]
    mb = mb[:mb.index("\n  %s.r(" % n) + 1].replace("Lk.Bd(e)", LB).replace("hlim)", "hlimL)")
    us, fc, lp, hk = ("us", "FCK", "F", "hk") if n == "HSK" else ("ts", "FCE", "T", "hKe")
    if n == "HSK" and "+hk = " not in mb:
        mb += "  +hk = Equal.sym(Nat, Hb.lent(us), K, hkl)\n"
    w(pre(f"\n# Exported: {doc}\ndef {n}({pl}) -> {RT}:\n" + mb + f"""  {n}.k({ALL}, LW.{lp}(Ln.codes(k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Ga), pos, {HS}, fin), {SL}, SLH(Hb.BR(d, rs, n, r), bud(eof, Hb.rpos(r), n), Arr.AR.toArr(Ga), pos, {HS}, fin, lim, hkr, hk0), d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, k, fin, Tw, E, {os2}, {pos2}, R,
    Ll.{fc}({us}, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, e, he, h2e, fin, Tw, hTw, k, r, hi, os, Ga, hGa, pos, R, hR, hv, hwo, hat, hB, hO15, {hk})))
"""))


huf("HSK", "W.PHuf{%s}" % HS, "a Huffman slice within the block's tokens")
huf("HSE", "W.PHead{}", "a Huffman slice past the block's tokens")

# headers: none reads or writes the output
ANY = lambda b: b.replace("Arr.AR.toArr(Pk.packr(e, os))", "Arr.AR.toArr(Ga)")


def top_args(t, i):
    """t[i] is just past an opening paren: the top-level args and the index past the closing one"""
    depth, cur, out = 0, "", []
    while True:
        ch = t[i]
        if depth == 0 and ch == ")":
            out.append(cur)
            return out, i + 1
        if ch in "({<[":
            depth += 1
        elif ch in ")}>]":
            depth -= 1
        if depth == 0 and ch == ",":
            out.append(cur)
            cur = ""
        else:
            cur += ch
        i += 1


def ungen(t):
    """undo vgen.py on one def: NAMEg(.., +dE, +hdE, ..) at dE = d (xsd 16 left
    wdyn's WDH a wrapper over WDHg; lhuf keeps WDH's own body, as before)"""
    t = t.replace("+dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}", "+h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}", 1).replace("Lk.Bd(dE)", "Lk.Bd(d)")
    changed = True
    while changed:
        changed = False
        for m in re.finditer(r"(?<![\w.])([A-Za-z_][\w.]*)g\(", t):
            args, j = top_args(t, m.end())
            a = [x.strip() for x in args]
            for k in range(len(a) - 1):
                if a[k] == "dE" and a[k + 1] == "hdE":
                    a[k:k + 2] = ["h2"]
                    t = t[:m.start()] + m.group(1) + "(" + ", ".join(a) + ")" + t[j:]
                    changed = True
                    break
            if changed:
                break
    assert "dE" not in t, "ungen left a dE"
    return t


wdh = block("WDH", WDY)
if "WDHg(" in wdh:
    wdh = ungen(block("WDHg", WDY).replace("def WDHg(", "def WDH(", 1))
b = ANY(wdh).replace("+e: Nat, +os: List<&2, U32>, ", "+Ga: Arr.D.BT, ", 1)
for m in sorted(re.findall(r"(?m)^def ([\w.]+)\(", WDY), key=len, reverse=True):
    b = re.sub(r"(?<![\w.])(?<!def )%s\(" % re.escape(m), "Wy.%s(" % m, b)
w("\n# wdyn's WDH with any output array\n" + b)
for n in ["HFX", "HST", "HDY"]:
    b = ANY(block(n)).replace("Wy.WDH(", "WDH(").replace("hi, e, os, pos, Q, hQ, fin, nl", "hi, Ga, pos, Q, hQ, fin, nl").replace("+e: Nat, ", "+Ga: Arr.D.BT, ", 1)
    w("\n# Exported: whuf's %s with any output array\n" % n + pre(b))

# stored data
ps, ret, body = split(block("HSD"))
STR = lambda x: f"STR({x}, d, {RS}, {{ip}}, n, e, Tw, {{at}}, {{left}}, fin, {{os}})"
lf = "(left - sm(eof, p, n, left, pos, lim) : U32)"
m3 = "U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3))"
m2 = "U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n))"
ip2, at2 = (f"So.posc({m3}, So.posw({m2}, {v}))" for v in ("p", "pos"))
SLS = f"P.sl_sto(W.avail(Hb.BR(d, {RS}, n, Hb.RS{{p, 0, 0, P, 0n}}), eof), Arr.AR.toArr(Ga), pos, left, fin, lim, eof)"
SAT = "-w: W.Wz, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +e: Nat, +Tw: Arr.D.BT, +at: U32, +left: U32, +last: Bool, +os: List<&2, U32>"
w(f"""
# Exported: w is a stored slice's state: the reader at byte ip, lanes that
# stand for os, left bytes to go
def STR({SAT}) -> Data:
  Sigma<&2, &2, Arr.D.BT, t => Sigma<&2, &2, {{w == W.wh_go(U32.is_eq(left, 0), D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}}, Arr.AR.toArr(t), at, left, last) : W.Wz}}, _ => {OK("t", "os")}>>

def STR.tr({SAT}, +os2: List<&2, U32>, +qo: {{os2 == os : List<&2, U32>}}, -w2: W.Wz, +q: {{w == w2 : W.Wz}}, h: STR(w2, d, rs, ip, n, e, Tw, at, left, last, os2)) -> STR(w, d, rs, ip, n, e, Tw, at, left, last, os):
  %Equal.sym(W.Wz, w, w2, q) : STR(_, d, rs, ip, n, e, Tw, at, left, last, os)
  %qo : STR(w2, d, rs, ip, n, e, Tw, at, left, last, _)
  h
""")
st = "St.onto(Wo.tk(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), os)"
q1 = body.index("  +q1 = ")
q9 = body.index("  +hlm = ")
hbo = [l for l in body.split("\n") if l.startswith("  +hbo = ")][0]
body = DERIV + body[:q1] + hbo.replace("+hbo = ", "+hboL = ").replace("Lk.Bd(e)", LB).replace("hlim)", "hlimL)") + f"""
  +q1 = Equal.cong(Bool, W.Wz, c => P.ws_run(c, U32.is_eq(m, 0), m, left, D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), pos, fin), U32.is_eq(rr, 0), False{{}}, hr0)
  +q2 = Equal.cong(Bool, W.Wz, c => P.ws_run(False{{}}, c, m, left, D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), pos, fin), U32.is_eq(m, 0), False{{}}, hm0)
  +TL = Ls.TAIL(d, hd, h2, rs, hl, Tw, hTw, e, he, h2e, n, 0, fin, Ga, m, M, {{==}}, os, p, pos, P, hpP, hat, hbi, hboL, hGa)
  +eqf = STR.tr({SLS}, d, rs, {ip2}, n, e, Tw, {at2}, {lf}, fin, St.onto(tk, os), So.scp(M, os, rs, P), hscp, P.ws_run(False{{}}, False{{}}, m, left, D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), pos, fin),
    Equal.trans(W.Wz, P.ws_run(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), pos, fin), P.ws_run(False{{}}, U32.is_eq(m, 0), m, left, D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), pos, fin), P.ws_run(False{{}}, False{{}}, m, left, D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), pos, fin), q1, q2),
    Ls.WS.of(P.st_copy({m3}, P.st_words({m2}, D.Inf{{D.Br{{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}}, Arr.AR.toArr(Ga), 0, pos, fin}})), Tw, e, {lf}, d, rs, {ip2}, n, 0, {at2}, fin, So.scp(M, os, rs, P), TL))
""" + body[q9:]
ps = ps.replace("+fast: Bool, ", "").replace(HLIMB, HLIML) + ", " + LP
ret = "Sigma<&2, &2, STR(%s, d, %s, %s, n, e, Tw, %s, %s, fin, %s), _ => %s" % (SLS, RS, ip2, at2, lf, st, ret[ret.index("Sigma<&2, &2, {U32.to_nat("):])
w("\n# Exported: a stored slice of m > 0 bytes\n" + pre("def HSD(%s) -> %s:\n%s" % (ps, ret, body)))
open(sys.argv[1], "w").write("".join(out))
