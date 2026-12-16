# The third part of gen_fout.py: reads of the output, and one word copied.
cpy = lambda k, os: f"Ob.cpy({k}, {os}, Dd)"
Sp = lambda os, k: f"Pk.Sp({os}, {k})"
pl = lambda i, x: f"{i}n+{x}" if i else x
FV = lambda os, S: b4(*[bb(Sp(os, pl(i, S))) for i in range(4)])
w('''# Words of the output
# -------------------

''')
for i in range(4):
    e = f"U32.and(U32.shrn(a, U32.to_nat(U32.shln(Pk.c4({i}n), 3n))), 255)"
    ec = f"U32.and(255, U32.shrn(a, U32.to_nat(U32.shln(Pk.c4({i}n), 3n))))"
    pat = "WNil{}"
    for k in reversed(range(32)): pat = f"WCon{{x{k}, {pat}}}"
    w(f"def bi{i}.c(a: U32) -> {eq(f'By.byte0({ec})', f'By.byte{i}(a)', W8)}:\n  match a:\n    case U32{{{pat}}}:\n      {{==}}\n\n")
    w(f"def bi{i}(+a: U32) -> {eq(f'By.byte0({e})', f'By.byte{i}(a)', W8)}:\n  {tr(W8, f'By.byte0({e})', f'By.byte0({ec})', f'By.byte{i}(a)', cong('U32', W8, 'z => By.byte0(z)', e, ec, f'By.and_comm(U32.shrn(a, U32.to_nat(U32.shln(Pk.c4({i}n), 3n))), 255)'), f'bi{i}.c(a)')}\n\n")
a = at(T_("os"), "k")
ls = []
for i in range(4):
    K = cdd(i, "k"); e = f"U32.and(U32.shrn({a}, U32.to_nat(U32.shln(Pk.c4({i}n), 3n))), 255)"
    M = f"Pk.M.byte(d, {T_('os')}, {K})"
    hj = tr("Bool", f"Nat.is_lt(Pk.q4({K}), {P2})", f"Nat.is_lt(k, {P2})", "True{}", cb(f"y => Nat.is_lt(y, {P2})", f"Pk.q4({K})", "k", f"Pk.q4.c{i}(k)"), "hk")
    ls.append(f"  +e{i} = " + chain(W8, f"By.byte{i}({a})", (f"<bi{i}({a})", f"By.byte0({e})"), ("<" + cong("U32", W8, "z => By.byte0(z)", M, e, f"Ob.mb.eq(d, {T_('os')}, {K}, k, {i}n, Pk.q4.c{i}(k), Pk.r4.c{i}(k))"), f"By.byte0({M})"), (cong("U32", W8, "z => By.byte0(z)", M, Sp("os", K), f"Pk.Read(d, os, {K}, {hj}, hl)"), bb(Sp("os", K)))))
w(defn("RW", [("d", "Nat"), ("os", LU), ("k", "Nat"), ("hk", lt("k", P2)), ("hl", lt(ln("os"), BD))], eq(a, FV("os", dd("k")), "U32"), "\n".join(ls) + "\n  " + tr("U32", a, b4(*[f"By.byte{i}({a})" for i in range(4)]), FV("os", dd("k")), f"By.split({a})", f"Ob.b4c({', '.join([f'By.byte{i}({a})' for i in range(4)] + [bb(Sp('os', cdd(i, 'k'))) for i in range(4)])}, e0, e1, e2, e3)"), "word k of the output, by bytes"))
RC = [("d", "Nat"), ("os", LU), ("J", "Nat"), ("hk", lt("J", P2)), ("hk1", lt("1n+J", P2)), ("hl", lt(ln("os"), BD))]
for cs in range(4):
    a0, a1 = at(T_("os"), "J"), at(T_("os"), "1n+J")
    f = lambda x, y: f"F.fun({x}, {y}, {8*cs})"
    w(defn(f"FS{cs}", RC, eq(f(a0, a1), FV("os", cdd(cs, "J")), "U32"), "  " + chain("U32", f(a0, a1), (cong("U32", "U32", f"z => {f('z', a1)}", a0, FV("os", dd("J")), "RW(d, os, J, hk, hl)"), f(FV("os", dd("J")), a1)), (cong("U32", "U32", f"z => {f(FV('os', dd('J')), 'z')}", a1, FV("os", dd("1n+J")), "RW(d, os, 1n+J, hk1, hl)"), f(FV("os", dd("J")), FV("os", dd("1n+J")))), (f"fun{cs}({', '.join([bb(Sp('os', cdd(i, 'J'))) for i in range(8)])})", FV("os", cdd(cs, "J"))))))
Scs = f"Nat.add(cs, {dd('J')})"; s8 = "U32.shln(Pk.c4(cs), 3n)"
FSR = eq(f"F.fun({a0}, {a1}, {s8})", FV("os", Scs), "U32")
w(defn("FS", RC + [("cs", "Nat"), ("hc", lt("cs", "4n"))], FSR, "  match cs:\n" + "".join(f"    case {i}n:\n      FS{i}(d, os, J, hk, hk1, hl)\n" for i in range(4)) + f"    case 4n+(+k):\n      Pk.lt4.no({FSR.replace('cs', '4n+k')}, k, hc)", "Exported: fun of two words is the four bytes from byte cs of the first"))
def clist(S, lo, hi): # bytes lo..hi-1 from S on os
    l = "os"
    for m in range(lo, hi): l = f"Con{{{Sp('os', pl(m, S))}, {l}}}"
    return l
CC = [("os", LU), ("Dd", "Nat"), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("hD", F0(f"Nat.is_lt({ln('os')}, Dd)"))]
J0 = f"Nat.sub({ln('os')}, Dd)"
w(f'''def ltl(+l: {LU}) -> {LU}:
  match l:
    case Nil{{}}:
      []
    case Con{{b, r}}:
      r

''')
w(defn("CP4", CC, eq(cpy("4n", "os"), clist(J0, 0, 4), LU), "  Oc.cpy4(os, Dd, h4, hD)"))
for k in (3, 2, 1):
    up = cpy(f"{k+1}n", "os"); sub = cpy(f"{k}n", "os")
    ex = f"Con{{{Sp(sub, f'Nat.sub({ln(sub)}, Dd)')}, {sub}}}"
    w(defn(f"CP{k}", CC, eq(sub, clist(J0, 0, k), LU), "  " + tr(LU, sub, f"ltl({up})", clist(J0, 0, k), cong(LU, LU, "l => ltl(l)", ex, up, sym(LU, up, ex, f"Oc.cpy.add({k}n, 1n, os, Dd)")), cong(LU, LU, "l => ltl(l)", up, clist(J0, 0, k + 1), f"CP{k+1}(os, Dd, h4, hD)"))))
GC = [("d", "Nat"), ("os", LU), ("G", LU), ("Q", "Nat"), ("S", "Nat"), ("Dd", "Nat"), ("hq", lt("Q", P2)), ("hl", lt(ln("os"), BD)), ("hr", RNG(ln("os"), "G")), ("hD", F0(f"Nat.is_lt({ln('os')}, Dd)")), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("V", "U32"), ("hV", eq("V", FV("os", "S"), "U32"))]
GT = lambda G, os: pks(T_(os), ln(os), G)
def wsbody(c, Y, ychain):
    k = 4 - c
    Cl = clist("S", c, 4); Cn = cpy(f"{k}n", "os"); dG = f"drop({k}n, G)"
    YY = f"U32.or({at(T_('os'), 'Q')}, {b4(*[z8 if i < c else bb(Sp('os', pl(i, 'S'))) for i in range(4)])})"
    pw = f"PW{c}(d, os, Q, hq, hn, {', '.join(Sp('os', pl(i, 'S')) for i in range(c, 4))})"
    ecl = chain(LU, Cn, (f"CP{k}(os, Dd, h4, hD)", clist(J0, 0, k)), (cong("Nat", LU, "N => " + clist("N", 0, k), J0, pl(c, "S"), "hS"), Cl))
    return f'''  +e1 = {cong("Nat", BT, f"n => {pks(T_('os'), 'n', 'G')}", ln("os"), cdd(c, "Q"), "hn")}
  +hr2 = {tr("Bool", f"rng(d, G, {cdd(c, 'Q')})", f"rng(d, G, {ln('os')})", "True{}", cb("y => rng(d, G, y)", cdd(c, "Q"), ln("os"), sym("Nat", ln("os"), cdd(c, "Q"), "hn")), "hr")}
  +ey = {ychain}
  +ecl = {ecl}
  +el = {tr("Nat", ln(Cn), pl(k, ln("os")), dd("1n+Q"), f"Oc.lenn.cpy({k}n, os, Dd)", cong("Nat", "Nat", f"y => {k}n+y", ln("os"), cdd(c, "Q"), "hn"))}
  {chain(BT, put(GT("G", "os"), "Q", Y), (cT(f"z => {put('z', 'Q', Y)}", GT("G", "os"), pks(T_("os"), cdd(c, "Q"), "G"), "e1"), put(pks(T_("os"), cdd(c, "Q"), "G"), "Q", Y)),
     (f"pks.S{c}(d, G, {T_('os')}, Q, {Y}, hq, Pk.packr.perf(d, os), hr2)", pks(put(T_("os"), "Q", Y), dd("1n+Q"), dG)),
     (cong("U32", BT, f"z => {pks(put(T_('os'), 'Q', 'z'), dd('1n+Q'), dG)}", Y, YY, "ey"), pks(put(T_("os"), "Q", YY), dd("1n+Q"), dG)),
     ("<" + cT(f"z => {pks('z', dd('1n+Q'), dG)}", T_(Cl), put(T_("os"), "Q", YY), pw), pks(T_(Cl), dd("1n+Q"), dG)),
     ("<" + cong(LU, BT, f"z => {pks(T_('z'), dd('1n+Q'), dG)}", Cn, Cl, "ecl"), pks(T_(Cn), dd("1n+Q"), dG)),
     ("<" + cong("Nat", BT, f"z => {pks(T_(Cn), 'z', dG)}", ln(Cn), dd("1n+Q"), "el"), GT(dG, Cn)))}'''
oQ = at(T_("os"), "Q")
w('''# One word copied
# ---------------

''')
for c in range(4):
    mh = f"U32.sub(0, U32.shln(1, U32.to_nat({8*c})))"
    Y = f"U32.or(old, U32.and(V, {mh}))"
    res = b4(*[z8 if i < c else bb(Sp('os', pl(i, 'S'))) for i in range(4)])
    yc = chain("U32", Y, (cong("U32", "U32", f"z => U32.or(z, U32.and(V, {mh}))", "old", oQ, "ho"), f"U32.or({oQ}, U32.and(V, {mh}))"), (cong("U32", "U32", f"z => U32.or({oQ}, U32.and(z, {mh}))", "V", FV("os", "S"), "hV"), f"U32.or({oQ}, U32.and({FV('os', 'S')}, {mh}))"), (cong("U32", "U32", f"z => U32.or({oQ}, z)", f"U32.and({FV('os', 'S')}, {mh})", res, f"mhi{c}({', '.join(bb(Sp('os', pl(i, 'S'))) for i in range(4))})"), f"U32.or({oQ}, {res})"))
    ctx = GC + [("hn", eq(ln("os"), cdd(c, "Q"), "Nat")), ("hS", eq(J0, pl(c, "S"), "Nat")), ("old", "U32"), ("ho", eq("old", oQ, "U32"))]
    w(defn(f"WS{c}", ctx, eq(put(GT("G", "os"), "Q", Y), GT(f"drop({4-c}n, G)", cpy(f"{4-c}n", "os")), BT), wsbody(c, Y, yc), "the word the end is in: the bytes before it stay (old), the rest are V's" if c == 0 else None))
orp, _ = orb([z8] * 4, [bb(Sp('os', pl(i, 'S'))) for i in range(4)])
yc = chain("U32", "V", ("hV", FV("os", "S")), ("<" + orp, f"U32.or({b4(z8, z8, z8, z8)}, {FV('os', 'S')})"), ("<" + cong("U32", "U32", f"z => U32.or(z, {FV('os', 'S')})", oQ, "0", "RO0(d, os, Q, hq, hn)"), f"U32.or({oQ}, {FV('os', 'S')})"))
w(defn("WP", GC + [("hn", eq(ln("os"), dd("Q"), "Nat")), ("hS", eq(J0, "S", "Nat"))], eq(put(GT("G", "os"), "Q", "V"), GT("drop(4n, G)", cpy("4n", "os")), BT), wsbody(0, "V", yc), "a whole word at the end"))
# the end's word, masked
w('''# The word the end is in, as it is read back
# ------------------------------------------

''')
AB = [f"By.byte{i}(a)" for i in range(4)]
for c in (1, 2, 3):
    M = f"U32.sub(U32.shln(1, U32.to_nat({8*c})), 1)"
    for m in range(c, 4):
        shp, sb_, s0 = shb(m, "b")
        ors = [f"Word.or(8n, {x}, {y})" for x, y in zip(AB, sb_)]
        lo = lambda l: b4(*[l[i] if i < c else z8 for i in range(4)])
        l0 = f"U32.and(U32.or(a, {s0}), {M})"
        w(f"def mor{c}{m}(+a: U32, +b: U32) -> {eq(l0, f'U32.and(a, {M})', 'U32')}:\n  " + chain("U32", l0, (cong("U32", "U32", f"z => U32.and(U32.or(z, {s0}), {M})", "a", b4(*AB), "By.split(a)"), f"U32.and(U32.or({b4(*AB)}, {s0}), {M})"), (cong("U32", "U32", f"z => U32.and(U32.or({b4(*AB)}, z), {M})", s0, b4(*sb_), shp), f"U32.and(U32.or({b4(*AB)}, {b4(*sb_)}), {M})"), (cong("U32", "U32", f"z => U32.and(z, {M})", f"U32.or({b4(*AB)}, {b4(*sb_)})", b4(*ors), f"Ob.or.b4({', '.join(AB + sb_)})"), f"U32.and({b4(*ors)}, {M})"), (f"mlo{c}({', '.join(ors)})", lo(ors)), (f"Ob.b4c({', '.join([ors[i] if i < c else z8 for i in range(4)] + [AB[i] if i < c else z8 for i in range(4)])}, {', '.join(f'Ob.orz.r({AB[i]})' if i < c else '{==}' for i in range(4))})", lo(AB)), (f"<mlo{c}({', '.join(AB)})", f"U32.and({b4(*AB)}, {M})"), ("<" + cong("U32", "U32", f"z => U32.and(z, {M})", "a", b4(*AB), "By.split(a)"), f"U32.and(a, {M})")) + "\n\n")
    for m in (3, 2, 1):
        if m < c: continue
        n = cdd(m); B = m8("b"); Mt = mput("t", n, B)
        S = f"U32.shln({B}, U32.to_nat(U32.shln(Pk.c4({m}n), 3n)))"; V = f"U32.or({at('t', 'q')}, {S})"
        f = lambda t: f"U32.and({at(t, 'q')}, {M})"
        ctx = [("d", "Nat"), ("!G", LU), ("t", BT), ("q", "Nat"), ("hq", lt("q", P2)), ("hp", PERF("t")), ("hr", RNG(n, "G"))]
        nxt = (f"pks.at(d, r, {Mt}, {dd(q1)}, q, hq, Nt.le.refl({dd('q')}), hp2, hr2)" if m == 3 else None)
        step1 = cong("U32", "U32", f"z => U32.and(z, {M})", at(pks(Mt, "1n+" + n, "r"), "q"), at(Mt, "q"), nxt) if m == 3 else f"MR{c}{m+1}(d, r, {Mt}, q, hq, hp2, hr2)"
        w(defn(f"MR{c}{m}", ctx, eq(f(pks("t", n, "G")), f("t"), "U32"), f'''  match G:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +e = Ob.mput.eq(d, t, {n}, q, {m}n, {B}, Pk.q4.c{m}(q), Pk.r4.c{m}(q))
      +hp2 = {tr("Bool", f"Arr.AR.perf(d, {Mt})", f"Arr.AR.perf(d, {put('t', 'q', V)})", "True{}", cong(BT, "Bool", "z => Arr.AR.perf(d, z)", Mt, put("t", "q", V), "e"), f"Arr.AR.perf.put(d, t, q, {V}, hp)")}
      +hr2 = Arr.BP.and.r(Nat.is_lt({n}, {BD}), rng(d, r, 1n+{n}), hr)
      {chain("U32", f(pks(Mt, "1n+" + n, "r")), (step1, f(Mt)), (cong(BT, "U32", f"z => {f('z')}", Mt, put("t", "q", V), "e"), f(put("t", "q", V))), (cong("U32", "U32", f"z => U32.and(z, {M})", at(put("t", "q", V), "q"), V, f"Arr.AR.at.put.same(d, t, q, {V}, hp)"), f"U32.and({V}, {M})"), (f"mor{c}{m}({at('t', 'q')}, b)", f("t")))}'''))
for c in range(4):
    M = f"U32.sub(U32.shln(1, U32.to_nat({8*c})), 1)"
    G0 = at(GT("G", "os"), "Q"); T0 = at(T_("os"), "Q")
    ctx = [("d", "Nat"), ("os", LU), ("G", LU), ("Q", "Nat"), ("hq", lt("Q", P2)), ("hn", eq(ln("os"), cdd(c, "Q"), "Nat")), ("hr", RNG(ln("os"), "G"))]
    if c == 0:
        ay = [f"By.byte{i}({G0})" for i in range(4)]
        body = "  " + chain("U32", f"U32.and({G0}, {M})", (cong("U32", "U32", f"z => U32.and(z, {M})", G0, b4(*ay), f"By.split({G0})"), f"U32.and({b4(*ay)}, {M})"), (f"mlo0({', '.join(ay)})", "0"), ("<RO0(d, os, Q, hq, hn)", T0))
    else:
        T1 = pks(T_("os"), cdd(c, "Q"), "G")
        bd = ""; ind = 2; cur = "s"
        xs = X[:c]; R = b4(*(xs + [z8] * (4 - c)))
        for i in range(c):
            nx = f"s{i}" if i < c - 1 else "e"
            bd += " " * ind + f"match {cur}:\n" + " " * ind + f"  case (+{X[i]}, +{nx}):\n"; ind += 4; cur = nx
        hr2 = tr("Bool", f"rng(d, G, {cdd(c, 'Q')})", f"rng(d, G, {ln('os')})", "True{}", cb("y => rng(d, G, y)", cdd(c, "Q"), ln("os"), sym("Nat", ln("os"), cdd(c, "Q"), "hn")), "hr")
        bd += " " * ind + chain("U32", f"U32.and({G0}, {M})", (cong("Nat", "U32", f"n => U32.and({at(pks(T_('os'), 'n', 'G'), 'Q')}, {M})", ln("os"), cdd(c, "Q"), "hn"), f"U32.and({at(T1, 'Q')}, {M})"), (f"MR{c}{c}(d, G, {T_('os')}, Q, hq, Pk.packr.perf(d, os), {hr2})", f"U32.and({T0}, {M})"), (cong("U32", "U32", f"z => U32.and(z, {M})", T0, R, "e"), f"U32.and({R}, {M})"), (f"mlo{c}({', '.join(xs + [z8] * (4 - c))})", R), ("<e", T0))
        w(defn(f"MK{c}.u", ctx + [("!s", ROT(c).replace("q)", "Q)"))], eq(f"U32.and({G0}, {M})", T0, "U32"), bd))
        body = f"  MK{c}.u({args(ctx)}, RO{c}(d, os, Q, hq, hn))"
    w(defn(f"MK{c}", ctx, eq(f"U32.and({G0}, {M})", T0, "U32"), body, "the mask keeps just the output's bytes" if c == 0 else None))
if os.path.exists("gen_fout4.py"): exec(open("gen_fout4.py").read())
