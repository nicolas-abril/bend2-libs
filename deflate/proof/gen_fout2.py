# The second part of gen_fout.py: words written over the end.
z8 = "Word.zero(8n)"
b4 = lambda *x: f"By.b4({x[0]}, {x[1]}, {x[2]}, {x[3]})"
W8 = "Word(8n)"
def bits(v): # constructor pattern of a byte
    s = "WNil{}"
    for i in reversed(range(8)): s = f"WCon{{{v}{i}, {s}}}"
    return s
def cdd(c, q="q"): return f"{c}n+{dd(q)}" if c else dd(q)
q1 = "1n+q"
wpar = lambda ns: ", ".join(f"+{n}: {W8}" for n in ns)
w('''# Words written over the end
# --------------------------

''')
w(defn("pks.S4", [("d", "Nat"), ("!G", LU), ("t", BT), ("q", "Nat"), ("y", "U32"), ("hq", lt("q", P2)), ("hp", PERF("t")), ("hr", RNG(dd(q1), "G"))], eq(put(pks("t", dd(q1), "G"), "q", "y"), pks(put("t", "q", "y"), dd(q1), "G"), BT), f"  pks.put(d, G, t, {dd(q1)}, q, y, hq, Nt.le.refl({dd('q')}), hp, hr)"))
for c in (3, 2, 1, 0):
    n = cdd(c); k = 4 - c
    B = m8("b")
    M = mput("t", n, B)
    v = f"U32.or({at('t', 'q')}, U32.shln({B}, U32.to_nat(U32.shln(Pk.c4({c}n), 3n))))"
    ctx = [("d", "Nat"), ("!G", LU), ("t", BT), ("q", "Nat"), ("y", "U32"), ("hq", lt("q", P2)), ("hp", PERF("t")), ("hr", RNG(n, "G"))]
    w(defn(f"pks.S{c}", ctx, eq(put(pks("t", n, "G"), "q", "y"), pks(put("t", "q", "y"), dd(q1), f"drop({k}n, G)"), BT), f'''  match G:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +e = Ob.mput.eq(d, t, {n}, q, {c}n, {B}, Pk.q4.c{c}(q), Pk.r4.c{c}(q))
      +e2 = {chain(BT, put(M, "q", "y"), (cT(f"z => {put('z', 'q', 'y')}", M, put("t", "q", v), "e"), put(put("t", "q", v), "q", "y")), (f"Ob.pp.same(d, t, q, {v}, y)", put("t", "q", "y")))}
      +hp2 = {tr("Bool", f"Arr.AR.perf(d, {M})", f"Arr.AR.perf(d, {put('t', 'q', v)})", "True{}", cong(BT, "Bool", "z => Arr.AR.perf(d, z)", M, put("t", "q", v), "e"), f"Arr.AR.perf.put(d, t, q, {v}, hp)")}
      {chain(BT, put(pks(M, "1n+" + n, "r"), "q", "y"), (f"pks.S{c+1}(d, r, {M}, q, y, hq, hp2, Arr.BP.and.r(Nat.is_lt({n}, {BD}), rng(d, r, 1n+{n}), hr))", pks(put(M, "q", "y"), dd(q1), f"drop({k-1}n, r)")), (cT(f"z => {pks('z', dd(q1), f'drop({k-1}n, r)')}", put(M, "q", "y"), put("t", "q", "y"), "e2"), pks(put("t", "q", "y"), dd(q1), f"drop({k-1}n, r)")))}''', "a write of the word the end is in (offset %d) takes the garbage's bytes there" % c if c == 3 else None))
    if c < 4:
        body = "{==}"
        s_ = f"  match G:\n"
        ind = "    "
        # ranges after the drop
        def rr(i, hyp, ind):
            if i == k: return f"{ind}{hyp}\n"
            g = "G" if i == 0 else f"r{i}"
            m = c + i
            return f"{ind}match {g}:\n{ind}  case Nil{{}}:\n{ind}    {{==}}\n{ind}  case Con{{+b{i+1}, +r{i+1}}}:\n" + rr(i + 1, f"Arr.BP.and.r(Nat.is_lt({m}n+{dd('q')}, {BD}), rng(d, r{i+1}, {m+1}n+{dd('q')}), {hyp})", ind + "    ")
        w(f"def rng.S{c}(+d: Nat, +G: {LU}, +q: Nat, +h: {RNG(n, 'G')}) -> {RNG(dd(q1), f'drop({k}n, G)')}:\n" + rr(0, "h", "  ") + "\n")
# word facts
w('''# Masks and bytes
# ---------------

''')
X = ["x0", "x1", "x2", "x3"]; Y = ["y0", "y1", "y2", "y3"]
def allbits(vs, body): return f"  match {' '.join(vs)}:\n    case {' '.join(bits('p' + v) for v in vs)}:\n      {body}\n\n"
for c in range(4):
    M = f"U32.sub(U32.shln(1, U32.to_nat({8*c})), 1)"
    rhs = b4(*[X[i] if i < c else z8 for i in range(4)])
    w(f"def mlo{c}.c({wpar(X)}) -> {eq(f'U32.and({M}, {b4(*X)})', rhs, 'U32')}:\n" + allbits(X, "{==}"))
    w(f"def mlo{c}({wpar(X)}) -> {eq(f'U32.and({b4(*X)}, {M})', rhs, 'U32')}:\n  {tr('U32', f'U32.and({b4(*X)}, {M})', f'U32.and({M}, {b4(*X)})', rhs, f'By.and_comm({b4(*X)}, {M})', f'mlo{c}.c(x0, x1, x2, x3)')}\n\n")
    M = f"U32.sub(0, U32.shln(1, U32.to_nat({8*c})))"
    rhs = b4(*[X[i] if i >= c else z8 for i in range(4)])
    w(f"def mhi{c}.c({wpar(X)}) -> {eq(f'U32.and({M}, {b4(*X)})', rhs, 'U32')}:\n" + allbits(X, "{==}"))
    w(f"def mhi{c}({wpar(X)}) -> {eq(f'U32.and({b4(*X)}, {M})', rhs, 'U32')}:\n  {tr('U32', f'U32.and({b4(*X)}, {M})', f'U32.and({M}, {b4(*X)})', rhs, f'By.and_comm({b4(*X)}, {M})', f'mhi{c}.c(x0, x1, x2, x3)')}\n\n")
    # fun: four bytes across two words
    lo = [X[i + c] if i + c < 4 else z8 for i in range(4)]
    hi = [Y[i + c - 4] if i + c >= 4 else z8 for i in range(4)]
    res = [a if a != z8 else b for a, b in zip(lo, hi)]
    l, h = f"U32.shrn({b4(*X)}, U32.to_nat({8*c}))", f"U32.shln(U32.shln({b4(*Y)}, 1n), U32.to_nat(U32.sub(31, {8*c})))"
    w(f"def funl{c}({wpar(X)}) -> {eq(l, b4(*lo), 'U32')}:\n" + allbits(X, "{==}"))
    w(f"def funh{c}({wpar(Y)}) -> {eq(h, b4(*hi), 'U32')}:\n" + allbits(Y, "{==}"))
    ors = [f"Word.or(8n, {a}, {b})" for a, b in zip(lo, hi)]
    w(f"def fun{c}({wpar(X + Y)}) -> {eq(f'F.fun({b4(*X)}, {b4(*Y)}, {8*c})', b4(*res), 'U32')}:\n  " + chain("U32", f"F.fun({b4(*X)}, {b4(*Y)}, {8*c})",
       (cong("U32", "U32", f"z => U32.or(z, {h})", l, b4(*lo), f"funl{c}({', '.join(X)})"), f"U32.or({b4(*lo)}, {h})"),
       (cong("U32", "U32", f"z => U32.or({b4(*lo)}, z)", h, b4(*hi), f"funh{c}({', '.join(Y)})"), f"U32.or({b4(*lo)}, {b4(*hi)})"),
       (f"Ob.or.b4({', '.join(lo + hi)})", b4(*ors)),
       (f"Ob.b4c({', '.join(ors + res)}, {', '.join('Ob.orz.r(' + a + ')' if b == z8 else 'Ob.orz.l(' + b + ')' for a, b in zip(lo, hi))})", b4(*res))) + "\n\n")
# the end's word
def orb(a, b): # or of two disjoint b4s, proof and result
    res = [x if y == z8 else y for x, y in zip(a, b)]
    ors = [f"Word.or(8n, {x}, {y})" for x, y in zip(a, b)]
    pf = chain("U32", f"U32.or({b4(*a)}, {b4(*b)})", (f"Ob.or.b4({', '.join(a + b)})", b4(*ors)), (f"Ob.b4c({', '.join(ors + res)}, {', '.join('Ob.orz.r(' + x + ')' if y == z8 else 'Ob.orz.l(' + y + ')' for x, y in zip(a, b))})", b4(*res)))
    return pf, res
bb = lambda x: f"By.byte0({x})"
B1 = lambda x: b4(bb(x), z8, z8, z8)
shn = {0: None, 1: "By.shl8", 2: "By.shl16", 3: "By.shl24"}
def shb(c, b):  # (b & 255) << 8c as a b4
    S = f"U32.to_nat(U32.shln(Pk.c4({c}n), 3n))"
    r = [z8] * 4; r[c] = bb(b)
    t0 = f"U32.shln({m8(b)}, {S})"
    p1 = cong("U32", "U32", f"z => U32.shln(z, {S})", m8(b), B1(b), f"Pk.mask.b4({b})")
    p2 = f"{shn[c]}({bb(b)}, {z8}, {z8}, {z8})" if c else "{==}"
    return tr("U32", t0, f"U32.shln({B1(b)}, {S})", b4(*r), p1, p2), r, t0
# zero past the end
w(f'''# a word past the end is zero
def wz({params([("d", "Nat"), ("!os", LU), ("k", "Nat"), ("hk", lt("k", P2)), ("h", lt(ln("os"), f"1n+{dd('k')}"))])}) -> {eq(at(T_("os"), "k"), "0", "U32")}:
  match os:
    case Nil{{}}:
      Pk.Zt.at(d, k)
    case Con{{+b, +r}}:
      +g = q4.lo({ln("r")}, k, h)
      {tr("U32", at(T_("Con{b, r}"), "k"), at(T_("r"), "k"), "0", f"Arr.AR.at.put.other(d, {T_('r')}, Pk.q4({ln('r')}), k, U32.or({at(T_('r'), f'Pk.q4({ln(chr(114))})')}, U32.shln({m8('b')}, U32.to_nat(U32.shln(Pk.c4(Pk.r4({ln('r')})), 3n)))), Pk.packr.perf(d, r), Arr.BP.lt.trans(Pk.q4({ln('r')}), k, {P2}, g, hk), hk, ne.sym(Pk.q4({ln('r')}), k, Lk.lt.ne(Pk.q4({ln('r')}), k, g)))", f"wz(d, r, k, hk, Pk.lt.pred({ln('r')}, 1n+{dd('k')}, Nt.lt.succ(1n+{ln('r')}, {dd('k')}, h)))")}

''')
s = o.pop()
s = s.replace(f"Pk.lt.pred({ln('r')}, 1n+{dd('k')}, Nt.lt.succ(1n+{ln('r')}, {dd('k')}, h))", f"Pk.lt.pred({ln('r')}, 1n+{dd('k')}, h)")
w(f'''def q4.lo(+n: Nat, +k: Nat, +h: {lt("n", "Ob.dd(k)")}) -> {lt("Pk.q4(n)", "k")}:
  Pk.q4.lt(n, k, h)

''')
w(s)
def CTX(c, extra=[]): return [("d", "Nat"), ("os", LU), ("q", "Nat"), ("hq", lt("q", P2)), ("hn", eq(ln("os"), cdd(c), "Nat"))] + extra
# RO: the end's word, its bytes past the end zero; one def per offset, peeling os
def ROT(c, os="os"):
    xs = X[:c]
    body = eq(at(T_(os), "q"), b4(*(xs + [z8] * (4 - c))), "U32")
    for x in reversed(xs): body = f"Sigma<&2, &2, {W8}, {x} => {body}>"
    return body
w(defn("RO0", CTX(0), ROT(0), f"  wz(d, os, q, hq, Nt.le.rw({ln('os')}, {dd('q')}, {dd('q')}, hn, Nt.le.refl({dd('q')})))"))
for c in (1, 2, 3):
    r = "r"; n = ln(r); p = c - 1
    prd_ = f"Equal.cong(Nat, Nat, y => Nt.prd(y), 1n+{n}, {cdd(c)}, hn)"
    shp, sb_, sh0 = shb(p, "b")
    old = X[:p] + [z8] * (4 - p)
    orp, res = orb(old, sb_)
    tb = T_(r); M = T_("Con{b, r}")
    V = f"U32.or({at(tb, 'q')}, {sh0})"
    leaf = chain("U32", at(M, "q"), (cong(BT, "U32", f"z => {at('z', 'q')}", M, put(tb, "q", V), "em"), at(put(tb, "q", V), "q")), (f"Arr.AR.at.put.same(d, {tb}, q, {V}, Pk.packr.perf(d, r))", V), (cong("U32", "U32", f"z => U32.or(z, {sh0})", at(tb, "q"), b4(*old), "e"), f"U32.or({b4(*old)}, {sh0})"), (cong("U32", "U32", f"z => U32.or({b4(*old)}, z)", sh0, b4(*sb_), shp), f"U32.or({b4(*old)}, {b4(*sb_)})"), (orp, b4(*res)))
    up = [("d", "Nat"), ("b", "U32"), ("r", LU), ("q", "Nat"), ("em", eq(M, put(tb, "q", V), BT)), ("!s", ROT(p, "r"))]
    bd = ""; ind = 2; cur = "s"
    for i in range(p):
        nx = f"s{i}" if i < p - 1 else "e"
        bd += " " * ind + f"match {cur}:\n" + " " * ind + f"  case (+{X[i]}, +{nx}):\n"; ind += 4; cur = nx
    tgt = leaf if p else leaf.replace(", e)", ", s)")
    out = leaf
    vals = X[:p] + [bb("b")]
    for x in reversed(vals): out = f"({x}, {out})"
    if p == 0: up[-1] = ("e", ROT(0, "r"))
    w(defn(f"RO{c}.u", up, ROT(c, "Con{b, r}"), bd + " " * ind + out))
    # M.put at lenn r
    em = tr(BT, mput(tb, n, m8("b")), mput(tb, cdd(p), m8("b")), put(tb, "q", V), cong("Nat", BT, f"z => {mput(tb, 'z', m8('b'))}", n, cdd(p), "hr"), f"Ob.mput.eq(d, {tb}, {cdd(p)}, q, {p}n, {m8('b')}, Pk.q4.c{p}(q), Pk.r4.c{p}(q))")
    w(defn(f"RO{c}", CTX(c), ROT(c), f'''  match os:
    case Nil{{}}:
      Nt.clash0({ROT(c, "[]")}, {cdd(c-1)}, hn)
    case Con{{+b, +r}}:
      +hr = {prd_}
      RO{c}.u(d, b, r, q, {em}, RO{p}(d, r, q, hq, hr))''', "the end's word is its bytes before the end" if c == 1 else None))
w('''def or.asw(n: Nat, +a: Word(n), +b: Word(n), +c: Word(n)) -> {Word.or(n, Word.or(n, a, b), c) == Word.or(n, a, Word.or(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t} WCon{+z, +u}:
      Equal.trans(Word(1n+p), WCon{Bool.or(Bool.or(x, y), z), Word.or(p, Word.or(p, s, t), u)}, WCon{Bool.or(x, Bool.or(y, z)), Word.or(p, Word.or(p, s, t), u)}, WCon{Bool.or(x, Bool.or(y, z)), Word.or(p, s, Word.or(p, t, u))}, Equal.cong(Bool, Word(1n+p), v => WCon{v, Word.or(p, Word.or(p, s, t), u)}, Bool.or(Bool.or(x, y), z), Bool.or(x, Bool.or(y, z)), or.asb(x, y, z)), Equal.cong(Word(p), Word(1n+p), v => WCon{Bool.or(x, Bool.or(y, z)), v}, Word.or(p, Word.or(p, s, t), u), Word.or(p, s, Word.or(p, t, u)), or.asw(p, s, t, u)))

def or.as(+a: U32, +b: U32, +c: U32) -> {U32.or(U32.or(a, b), c) == U32.or(a, U32.or(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.or(32n, x, y), z), Word.or(32n, x, Word.or(32n, y, z)), or.asw(32n, x, y, z))

''')
o.insert(-1, '''def or.asb(x: Bool, +y: Bool, +z: Bool) -> {Bool.or(Bool.or(x, y), z) == Bool.or(x, Bool.or(y, z)) : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

''')
# PW: bytes put at the end, as one write
for c in range(4):
    k = 4 - c
    bs = [f"b{i}" for i in range(c, 4)]
    lst = "os"; tree = T_("os"); eqs = []
    X_ = []
    Lists = ["os"]
    for b in bs: Lists.append(f"Con{{{b}, {Lists[-1]}}}")
    oq = at(T_("os"), "q")
    acc = oq; steps = []
    # invariant: packr(Lists[i]) == put(packr os, q, acc_i), acc_0 = old (pz)
    lines = [f"  +e{c} = {sym(BT, put(T_('os'), 'q', oq), T_('os'), f'pz(d, {T_(chr(111)+chr(115))}, q)')}"]
    accs = [oq]; wv = [[z8] * 4]
    ctx = CTX(c, [(b, "U32") for b in bs])
    P = f"Pk.packr.perf(d, os)"
    for i, b in enumerate(bs):
        m = c + i; tp = T_(Lists[i]); S = f"U32.shln({m8(b)}, U32.to_nat(U32.shln(Pk.c4({m}n), 3n)))"
        shp, sb_, _ = shb(m, b)
        Ao = f"U32.or({oq}, {b4(*wv[-1])})" if i else oq
        po = put(T_("os"), "q", Ao)
        n = cdd(m)
        nr = "U32.or(" + at(tp, "q") + f", {S})"
        hlen = "hn" if i == 0 else cong("Nat", "Nat", f"y => {i}n+y", ln("os"), cdd(c), "hn")
        n0 = ("%dn+" % i if i else "") + ln("os")
        t0 = mput(tp, n0, m8(b)); t1 = mput(tp, n, m8(b)); t2 = put(tp, "q", nr)
        t3 = put(po, "q", f"U32.or({at(po, 'q')}, {S})")
        t4 = put(T_("os"), "q", f"U32.or({Ao}, {S})")
        orp, res = orb(wv[-1], sb_)
        if i == 0:
            t5 = put(T_("os"), "q", f"U32.or({oq}, {b4(*sb_)})")
            p5 = cong("U32", BT, f"z => {put(T_('os'), 'q', f'U32.or({oq}, z)')}", S, b4(*sb_), shp); res = sb_
        else:
            t5 = put(T_("os"), "q", f"U32.or({oq}, {b4(*res)})")
            mid = f"U32.or({oq}, U32.or({b4(*wv[-1])}, {S}))"
            p5 = cong("U32", BT, f"z => {put(T_('os'), 'q', 'z')}", f"U32.or({Ao}, {S})", f"U32.or({oq}, {b4(*res)})", chain("U32", f"U32.or({Ao}, {S})", (f"or.as({oq}, {b4(*wv[-1])}, {S})", mid), (cong("U32", "U32", f"z => U32.or({oq}, U32.or({b4(*wv[-1])}, z))", S, b4(*sb_), shp), f"U32.or({oq}, U32.or({b4(*wv[-1])}, {b4(*sb_)}))"), (cong("U32", "U32", f"z => U32.or({oq}, z)", f"U32.or({b4(*wv[-1])}, {b4(*sb_)})", b4(*res), orp), f"U32.or({oq}, {b4(*res)})")))
        lines.append(f"  +e{m+1} = " + chain(BT, t0, (cong("Nat", BT, f"z => {mput(tp, 'z', m8(b))}", n0, n, hlen), t1), (f"Ob.mput.eq(d, {tp}, {n}, q, {m}n, {m8(b)}, Pk.q4.c{m}(q), Pk.r4.c{m}(q))", t2), (cT(f"z => {put('z', 'q', f'U32.or({at(chr(122), chr(113))}, {S})')}", tp, po, f"e{m}"), t3), (f"Ob.mput.merge(d, {T_('os')}, q, {Ao}, {S}, {P})", t4), (p5, t5)))
        wv.append(res)
    lines.append("  e4")
    w(defn(f"PW{c}", ctx, eq(T_(Lists[-1]), put(T_("os"), "q", f"U32.or({oq}, {b4(*wv[-1])})"), BT), "\n".join(lines), "the bytes up to the word's end, as one write" if c == 0 else None))
if os.path.exists("gen_fout3.py"): exec(open("gen_fout3.py").read())
