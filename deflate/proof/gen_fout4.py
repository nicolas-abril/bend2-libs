# The fourth part of gen_fout.py: the array's words, and four copied.
AU = "Array<U32>"; AP = "Array<U32> & U32"; U32B = "Arr.C4.Nat.up(32n, 1n)"
arr = lambda t: f"Arr.AR.toArr({t})"
AR = lambda G, os: arr(GT(G, os))
w('''# The array
# ---------

''')
HD = [("d", "Nat"), ("hd", lt("d", "32n")), ("h2", lt("2n+d", "32n"))]
w(defn("SET", [("d", "Nat"), ("hd", lt("d", "32n")), ("t", BT), ("hp", PERF("t")), ("i", "U32"), ("K", "Nat"), ("v", "U32"), ("hi", eq("U32.to_nat(i)", "K", "Nat")), ("hk", lt("K", P2))], eq(f"Array.set(U32, {arr('t')}, i, v)", arr(put("t", "K", "v")), AU),
 "  " + tr(AU, f"Array.set(U32, {arr('t')}, i, v)", arr(put("t", "U32.to_nat(i)", "v")), arr(put("t", "K", "v")), f"Arr.AR.set.ok(d, {arr('t')}, t, {{==}}, hp, hd, i, v, Nt.lt.rw(U32.to_nat(i), K, {P2}, hi, hk))", cong("Nat", AU, f"k => {arr(put('t', 'k', 'v'))}", "U32.to_nat(i)", "K", "hi"))))
w(defn("GET", [("d", "Nat"), ("hd", lt("d", "32n")), ("t", BT), ("hp", PERF("t")), ("i", "U32"), ("K", "Nat"), ("hi", eq("U32.to_nat(i)", "K", "Nat")), ("hk", lt("K", P2))], eq(f"Array.get(U32, {arr('t')}, i)", f"({arr('t')}, {at('t', 'K')})", AP),
 "  " + tr(AP, f"Array.get(U32, {arr('t')}, i)", f"({arr('t')}, {at('t', 'U32.to_nat(i)')})", f"({arr('t')}, {at('t', 'K')})", f"Arr.AR.get.ok(d, {arr('t')}, t, {{==}}, hp, hd, i, Nt.lt.rw(U32.to_nat(i), K, {P2}, hi, hk))", cong("Nat", AP, f"k => ({arr('t')}, {at('t', 'k')})", "U32.to_nat(i)", "K", "hi"))))
gperf = lambda G, os: f"pks.perf(d, {G}, {T_(os)}, {ln(os)}, Pk.packr.perf(d, {os}))"
w(defn("GETG", [("d", "Nat"), ("hd", lt("d", "32n")), ("os", LU), ("G", LU), ("i", "U32"), ("K", "Nat"), ("hi", eq("U32.to_nat(i)", "K", "Nat")), ("hk", lt("K", P2)), ("hb", lt(f"3n+{dd('K')}", ln("os"))), ("hr", RNG(ln("os"), "G"))], eq(f"Array.get(U32, {AR('G', 'os')}, i)", f"({AR('G', 'os')}, {at(T_('os'), 'K')})", AP),
 "  " + tr(AP, f"Array.get(U32, {AR('G', 'os')}, i)", f"({AR('G', 'os')}, {at(GT('G', 'os'), 'K')})", f"({AR('G', 'os')}, {at(T_('os'), 'K')})", f"GET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, i, K, hi, hk)", cong("U32", AP, f"z => ({AR('G', 'os')}, z)", at(GT("G", "os"), "K"), at(T_("os"), "K"), f"pks.at(d, G, {T_('os')}, {ln('os')}, K, hk, hb, Pk.packr.perf(d, os), hr)")), "a word before the end reads the output"))
for i in (1, 2, 3, 4, 14):
    S = f"Nat.add(U32.to_nat(p), U32.to_nat({i}))"
    e1 = chain("Nat", S, (cong("Nat", "Nat", f"z => Nat.add(z, U32.to_nat({i}))", "U32.to_nat(p)", "n", "hP"), f"Nat.add(n, U32.to_nat({i}))"), (f"Nt.add.comm(n, {i}n)", f"{i}n+n"))
    w(defn(f"UA{i}", [("d", "Nat"), ("h2", lt("2n+d", "32n")), ("p", "U32"), ("n", "Nat"), ("hP", eq("U32.to_nat(p)", "n", "Nat")), ("h", lt(f"{i}n+n", BD))], eq(f"U32.to_nat((p + {i} : U32))", f"{i}n+n", "Nat"), f'''  +e1 = {e1}
  +h1 = Nt.lt.rw({S}, {i}n+n, {U32B}, e1, Arr.BP.lt.trans({i}n+n, {BD}, {U32B}, h, Lk.Bd.lt(d, h2)))
  {tr("Nat", f"U32.to_nat((p + {i} : U32))", S, f"{i}n+n", f"Arr.BP.U.add(p, {i}, h1)", "e1")}'''))
# ATC
w(defn("ATC", [("d", "Nat"), ("!k", "Nat"), ("os", LU), ("Dd", "Nat"), ("K", "Nat"), ("hk", lt("K", P2)), ("h3", lt(f"3n+{dd('K')}", ln("os"))), ("hb", lt(f"Nat.add(k, {ln('os')})", f"1n+{BD}"))], eq(at(T_(cpy("k", "os")), "K"), at(T_("os"), "K"), "U32"), f'''  match k:
    case 0n:
      {{==}}
    case 1n+(+p):
      +b = {Sp("os", J0)}
      +n = {ln("os")}
      +hn = Pk.q4.lt(n, {P2}, Nt.lt.k(p, n, {BD}, hb))
      +V = U32.or({at(T_("os"), "Pk.q4(n)")}, U32.shln({m8("b")}, U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n))))
      {tr("U32", at(T_(cpy("p", "Con{b, os}")), "K"), at(T_("Con{b, os}"), "K"), at(T_("os"), "K"), f"ATC(d, p, Con{{b, os}}, Dd, K, hk, Nt.lt.succ(3n+{dd('K')}, n, h3), Nt.lt.rw(Nat.add(p, 1n+n), 1n+Nat.add(p, n), 1n+{BD}, Arr.C4.Nat.add_succ(p, n), hb))", f"Arr.AR.at.put.other(d, {T_('os')}, Pk.q4(n), K, V, Pk.packr.perf(d, os), hn, hk, Lk.lt.ne(K, Pk.q4(n), q4.gt(K, n, h3)))")}''', "copied bytes leave the words before them"))
# the state of an aligned copy
ivt = lambda os, G, Q, J: [eq(ln(os), dd(Q), "Nat"), eq(f"Nat.sub({ln(os)}, Dd)", f"Nat.add(cs, {dd(J)})", "Nat"), F0(f"Nat.is_lt({ln(os)}, Dd)"), RNG(ln(os), G)]
def sig(ts): return ts[0] if len(ts) == 1 else f"Sigma<&2, &2, {ts[0]}, _ => {sig(ts[1:])}>"
def tup(ts): return ts[0] if len(ts) == 1 else f"({ts[0]}, {tup(ts[1:])})"
w(f'''# the state of a word copy: the end at word Q, the source cs bytes into
# word J, Dd back
def IV(+d: Nat, +Dd: Nat, +cs: Nat, +os: {LU}, +G: {LU}, +Q: Nat, +J: Nat) -> Data:
  {sig(ivt("os", "G", "Q", "J"))}

def sub4(+Dd: Nat, +n: Nat, +h: {F0("Nat.is_lt(n, Dd)")}) -> {eq("Nat.sub(4n+n, Dd)", "4n+Nat.sub(n, Dd)", "Nat")}:
  +h1 = Ob.le.succ(n, Dd, h)
  +h2 = Ob.le.succ(1n+n, Dd, h1)
  +h3 = Ob.le.succ(2n+n, Dd, h2)
  {chain("Nat", "Nat.sub(4n+n, Dd)", ("Oc.sub.s1(Dd, 3n+n, h3)", "1n+Nat.sub(3n+n, Dd)"), (cong("Nat", "Nat", "y => 1n+y", "Nat.sub(3n+n, Dd)", "1n+Nat.sub(2n+n, Dd)", "Oc.sub.s1(Dd, 2n+n, h2)"), "2n+Nat.sub(2n+n, Dd)"), (cong("Nat", "Nat", "y => 2n+y", "Nat.sub(2n+n, Dd)", "1n+Nat.sub(1n+n, Dd)", "Oc.sub.s1(Dd, 1n+n, h1)"), "3n+Nat.sub(1n+n, Dd)"), (cong("Nat", "Nat", "y => 3n+y", "Nat.sub(1n+n, Dd)", "1n+Nat.sub(n, Dd)", "Oc.sub.s1(Dd, n, h)"), "4n+Nat.sub(n, Dd)"))}

''')
for c in range(4):
    k = 4 - c
    Cn = cpy(f"{k}n", "os"); n = ln("os"); S = f"Nat.add(cs, {dd('J')})"
    ctx = [("d", "Nat"), ("Dd", "Nat"), ("cs", "Nat"), ("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("hn", eq(n, cdd(c, "Q"), "Nat")), ("hS", eq(J0, pl(c, S), "Nat")), ("hD", F0(f"Nat.is_lt({n}, Dd)")), ("hr", RNG(n, "G"))]
    hs = []
    L = [f"  +hD0 = hD"]
    for i in range(1, k + 1): L.append(f"  +hD{i} = Ob.le.succ({pl(i-1, n)}, Dd, hD{i-1})")
    st = [(f"Equal.cong(Nat, Nat, y => Nat.sub(y, Dd), {ln(Cn)}, {pl(k, n)}, lc)", f"Nat.sub({pl(k, n)}, Dd)")]
    for i in range(k):
        st.append(((lambda p, i=i: p if i == 0 else cong("Nat", "Nat", f"y => {i}n+y", f"Nat.sub({pl(k-i, n)}, Dd)", f"1n+Nat.sub({pl(k-i-1, n)}, Dd)", p))(f"Oc.sub.s1(Dd, {pl(k-i-1, n)}, hD{k-i-1})"), pl(i + 1, f"Nat.sub({pl(k-i-1, n)}, Dd)")))
    st.append((cong("Nat", "Nat", f"y => {k}n+y", J0, pl(c, S), "hS"), f"4n+{S}"))
    st.append((f"<Oc.add4s(cs, {dd('J')})", f"Nat.add(cs, {dd('1n+J')})"))
    L.append(f"  +lc = Oc.lenn.cpy({k}n, os, Dd)")
    L.append(f"  +el = {tr('Nat', ln(Cn), pl(k, n), dd('1n+Q'), 'lc', cong('Nat', 'Nat', f'y => {k}n+y', n, cdd(c, 'Q'), 'hn'))}")
    hr2 = tr("Bool", f"rng(d, G, {cdd(c, 'Q')})", f"rng(d, G, {n})", "True{}", cb("y => rng(d, G, y)", cdd(c, "Q"), n, sym("Nat", n, cdd(c, "Q"), "hn")), "hr")
    dG = f"drop({k}n, G)"
    ivh = [ "el", chain("Nat", f"Nat.sub({ln(Cn)}, Dd)", *st), tr("Bool", f"Nat.is_lt({ln(Cn)}, Dd)", f"Nat.is_lt({pl(k, n)}, Dd)", "False{}", cb("y => Nat.is_lt(y, Dd)", ln(Cn), pl(k, n), "lc"), f"hD{k}"), tr("Bool", f"rng(d, {dG}, {ln(Cn)})", f"rng(d, {dG}, {dd('1n+Q')})", "True{}", cb(f"y => rng(d, {dG}, y)", ln(Cn), dd("1n+Q"), "el"), f"rng.S{c}(d, G, Q, {hr2})")]
    L.append("  " + tup(ivh))
    w(defn(f"IV.s{c}", ctx, f"IV(d, Dd, cs, {Cn}, {dG}, 1n+Q, 1n+J)", "\n".join(L), "after the word the end was in" if c == 0 else None))
def unp(var, names, body, ind):
    s = " " * ind
    if len(names) == 1: return s + body(ind)
    r = f"r{len(names)}"; last = len(names) == 2
    return f"{s}match {var}:\n{s}  case (+{names[0]}, +{names[1] if last else r}):\n" + (" " * (ind + 4) + body(ind + 4) if last else unp(r, names[1:], body, ind + 4))
IH = ["hn", "hS", "hD", "hr"]
C4 = lambda os: cpy("4n", os); D4 = lambda G: f"drop(4n, {G})"
w(defn("IV.up", [("d", "Nat"), ("Dd", "Nat"), ("cs", "Nat"), ("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("!i", "IV(d, Dd, cs, os, G, Q, J)")], f"IV(d, Dd, cs, {C4('os')}, {D4('G')}, 1n+Q, 1n+J)", unp("i", IH, lambda i: "IV.s0(d, Dd, cs, os, G, Q, J, hn, hS, hD, hr)", 2)))
# one aligned word, on the array
AWC = HD + [("Dd", "Nat"), ("cs", "Nat"), ("hc", lt("cs", "4n")), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("q", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("hq", lt("Q", P2)), ("hjq", lt("1n+J", "Q")), ("v0", "U32"), ("v1", "U32"), ("e0", eq("v0", at(T_("os"), "J"), "U32")), ("e1", eq("v1", at(T_("os"), "1n+J"), "U32"))]
qbd = lambda x, h: f"Pk.lt.q4b({x}, {P2}, {h})"
w(f'''def dd.lt(+a: Nat, +P: Nat, +h: {lt("a", "P")}) -> {lt("Ob.dd(a)", "Ob.dd(P)")}:
  {tr("Bool", "Nat.is_lt(Ob.dd(a), Ob.dd(P))", "Nat.is_lt(Nat.double(a), Nat.double(P))", "True{}", "Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Ob.dd(a), Ob.dd(P)), Nat.cmp(Nat.double(a), Nat.double(P)), Nt.dbl.cmp(Nat.double(a), Nat.double(P)))", tr("Bool", "Nat.is_lt(Nat.double(a), Nat.double(P))", "Nat.is_lt(a, P)", "True{}", "Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(a), Nat.double(P)), Nat.cmp(a, P), Nt.dbl.cmp(a, P))", "h"))}

''')
fv = lambda a, b: f"F.fun({a}, {b}, {s8})"
FSp = lambda os, J, hk, hk1, hl: f"FS(d, {os}, {J}, {hk}, {hk1}, {hl}, cs, hc)"
def fsv(os, J, a, b, ea, eb, hk, hk1, hl):  # fun(a, b) == FV(os, cs + dd J)
    x, y = at(T_(os), J), at(T_(os), f"1n+{J}")
    return chain("U32", fv(a, b), (cong("U32", "U32", f"z => {fv('z', b)}", a, x, ea), fv(x, b)), (cong("U32", "U32", f"z => {fv(x, 'z')}", b, y, eb), fv(x, y)), (FSp(os, J, hk, hk1, hl), FV(os, f"Nat.add(cs, {dd(J)})")))
aw_hl = f"Nt.lt.rw({ln('os')}, {dd('Q')}, {BD}, hn, dd.lt(Q, {P2}, hq))"
def aw(v):
    return f'''+hl = {aw_hl}
        +hk1 = Arr.BP.lt.trans(1n+J, Q, {P2}, hjq, hq)
        +hk = Pk.lt.pred(J, {P2}, hk1)
        +V = {fv("v0", "v1")}
        {chain(AU, f"Array.set(U32, {AR('G', 'os')}, q, V)", (f"SET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, V, eq, hq)", arr(put(GT("G", "os"), "Q", "V"))), (cong(BT, AU, f"z => {arr('z')}", put(GT("G", "os"), "Q", "V"), GT(D4("G"), C4("os")), f"WP(d, os, G, Q, Nat.add(cs, {dd('J')}), Dd, hq, hl, hr, hD, h4, V, {fsv('os', 'J', 'v0', 'v1', 'e0', 'e1', 'hk', 'hk1', 'hl')}, hn, hS)"), AR(D4("G"), C4("os"))))}'''
w(defn("AW", AWC + [("!i", "IV(d, Dd, cs, os, G, Q, J)")], eq(f"Array.set(U32, {AR('G', 'os')}, q, {fv('v0', 'v1')})", AR(D4("G"), C4("os")), AU), unp("i", IH, lambda i: aw(0).replace("\n        ", "\n" + " " * i), 2), "one whole word copied"))
w(defn("IV.len", [("d", "Nat"), ("Dd", "Nat"), ("cs", "Nat"), ("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("!i", "IV(d, Dd, cs, os, G, Q, J)")], ivt("os", "G", "Q", "J")[0], unp("i", IH, lambda i: "hn", 2)))
w(f'''def ddle(+a: Nat, +b: Nat, +h: {lt("a", "1n+b")}) -> {lt("Ob.dd(a)", "1n+Ob.dd(b)")}:
  Nt.DM(Nat.double(a), Nat.double(b), Nt.DM(a, b, h))

''')
# four words
for c in range(4):
    k = 4 - c
    mh = f"U32.sub(0, U32.shln(1, U32.to_nat({8*c})))"
    O1 = cpy(f"{k}n", "os"); G1 = f"drop({k}n, G)"
    O = ["os", O1, C4(O1), C4(C4(O1)), C4(C4(C4(O1)))]; GG = ["G", G1, D4(G1), D4(D4(G1)), D4(D4(D4(G1)))]
    n = ln("os"); A0 = AR("G", "os")
    ctx = HD + [("Dd", "Nat"), ("cs", "Nat"), ("hc", lt("cs", "4n")), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("q", "U32"), ("j", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("ej", eq("U32.to_nat(j)", "J", "Nat")), ("old", "U32"), ("ho", eq("old", at(T_("os"), "Q"), "U32")), ("hb", lt(f"15n+{dd('Q')}", BD)), ("hjq", lt("4n+J", "Q")), ("hn", eq(n, cdd(c, "Q"), "Nat")), ("hS", eq(J0, pl(c, f"Nat.add(cs, {dd('J')})"), "Nat")), ("hD", F0(f"Nat.is_lt({n}, Dd)")), ("hr", RNG(n, "G"))]
    V = [at(T_("os"), pl(i, "J")) for i in range(5)]
    L = []
    L.append(f"  +hq3 = {tr('Bool', f'Nat.is_lt(3n+Q, {P2})', f'Nat.is_lt(Pk.q4(15n+{dd(chr(81))}), {P2})', 'True{}', cb(f'y => Nat.is_lt(y, {P2})', '3n+Q', f'Pk.q4(15n+{dd(chr(81))})', sym('Nat', f'Pk.q4(15n+{dd(chr(81))})', '3n+Q', f'Equal.cong(Nat, Nat, y => 3n+y, Pk.q4(3n+{dd(chr(81))}), Q, Pk.q4.c3(Q))')), f'Pk.q4.lt(15n+{dd(chr(81))}, {P2}, hb)')}")
    for i in (2, 1, 0): L.append(f"  +hq{i} = Pk.lt.pred({pl(i, 'Q')}, {P2}, hq{i+1})")
    L.append(f"  +hb4 = Nt.lt.k(11n, 4n+{dd('Q')}, {BD}, hb)")
    L.append(f"  +hbQ = Nt.lelt(4n+Q, 4n+{dd('Q')}, {BD}, Nt.le.trans(Q, Nat.double(Q), {dd('Q')}, Nt.LE2(Q), Nt.LE2(Nat.double(Q))), hb4)")
    for i in (3, 2, 1): L.append(f"  +b{i} = Pk.lt.pred({i}n+Q, {BD}, {'hbQ' if i == 3 else f'b{i+1}'})")
    L.append(f"  +hl = Nt.lt.rw({n}, {cdd(c, 'Q')}, {BD}, hn, Nt.lt.k({15-c}n, {cdd(c, 'Q')}, {BD}, hb))")
    # J bounds
    for i in (4, 3, 2, 1, 0):
        if i < 4: L.append(f"  +j{i} = Pk.lt.pred({pl(i, 'J')}, Q, j{i+1})")
        else: L.append("  +j4 = hjq")
    for i in range(5):
        L.append(f"  +k{i} = Arr.BP.lt.trans({pl(i, 'J')}, Q, {P2}, j{i}, hq0)")
        L.append(f"  +u{i} = Nt.le.rwr({n}, {cdd(c, 'Q')}, 4n+{dd(pl(i, 'J'))}, hn, Nt.le.trans({dd('1n+' + pl(i, 'J')) if i else dd('1n+J')}, {dd('Q')}, {cdd(c, 'Q')}, ddle(1n+{pl(i, 'J')}, Q, j{i}), Nt.le.addl({c}n, {dd('Q')})))")
    L.append(f"  +bJ = Nt.lelt(4n+J, Q, {BD}, Nt.lt.le1(4n+J, Q, hjq), Nt.lt.k(4n, Q, {BD}, hbQ))")
    js = ["j"] + [f"(j + {i} : U32)" for i in range(1, 5)]
    ejs = ["ej"]
    for i in (3, 2, 1): pass
    L.append(f"  +bj3 = Pk.lt.pred(3n+J, {BD}, bJ)"); L.append(f"  +bj2 = Pk.lt.pred(2n+J, {BD}, bj3)"); L.append(f"  +bj1 = Pk.lt.pred(1n+J, {BD}, bj2)")
    ejs += [f"UA{i}(d, h2, j, J, ej, {'bJ' if i == 4 else f'bj{i}'})" for i in range(1, 5)]
    g = lambda i: f"GETG(d, hd, os, G, {js[i]}, {pl(i, 'J')}, {ejs[i]}, k{i}, u{i}, hr)"
    s_ = s8
    f_ = [lambda r: f"F.cp_s0({r}, q, j, {s_}, old, {mh})", lambda r: f"F.cp_s1({r}, q, j, {s_}, old, {mh}, {V[0]})", lambda r: f"F.cp_s2({r}, q, j, {s_}, old, {mh}, {V[0]}, {V[1]})", lambda r: f"F.cp_s3({r}, q, j, {s_}, old, {mh}, {V[0]}, {V[1]}, {V[2]})", lambda r: f"F.cp_set({r}, q, {s_}, old, {mh}, {V[0]}, {V[1]}, {V[2]}, {V[3]})"]
    reads = []
    for i in range(5):
        ge = f"Array.get(U32, {A0}, {js[i]})"; val = f"({A0}, {V[i]})"
        reads.append((cong(AP, AU, f"r => {f_[i]('r')}", ge, val, g(i)), f_[i](val) if i == 4 else f_[i + 1](f"Array.get(U32, {A0}, {js[i+1]})")))
    d0 = f"U32.or(old, U32.and({fv(V[0], V[1])}, {mh}))"
    ds = [d0] + [fv(V[i], V[i + 1]) for i in (1, 2, 3)]
    qs = ["q"] + [f"(q + {i} : U32)" for i in (1, 2, 3)]
    sset = lambda a, i: f"Array.set(U32, {a}, {qs[i]}, {ds[i]})"
    arrs = [AR(GG[i], O[i]) for i in range(5)]
    def wrap(a, i):
        for m in range(i, 4): a = sset(a, m)
        return a
    setsp = []
    FS0 = f"FS(d, os, J, k0, k1, hl, cs, hc)"
    s0 = tr(AU, sset(arrs[0], 0), arr(put(GT("G", "os"), "Q", d0)), arrs[1], f"SET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, {d0}, eq, hq0)", cong(BT, AU, f"z => {arr('z')}", put(GT("G", "os"), "Q", d0), GT(GG[1], O[1]), f"WS{c}(d, os, G, Q, Nat.add(cs, {dd('J')}), Dd, hq0, hl, hr, hD, h4, {fv(V[0], V[1])}, {FS0}, hn, hS, old, ho)"))
    L.append(f"  +i1 = IV.s{c}(d, Dd, cs, os, G, Q, J, hn, hS, hD, hr)")
    L.append(f"  +i2 = IV.up(d, Dd, cs, {O[1]}, {GG[1]}, 1n+Q, 1n+J, i1)")
    L.append(f"  +i3 = IV.up(d, Dd, cs, {O[2]}, {GG[2]}, 2n+Q, 2n+J, i2)")
    # reads of the longer outputs
    def lenp(i): # lenn O[i] == dd(i+Q)
        return f"IV.len(d, Dd, cs, {O[i]}, {GG[i]}, {pl(i, 'Q')}, {pl(i, 'J')}, i{i})"
    def rd(i, m):  # V[m] == at(packr O[i], m+J)
        pf = []; K = pl(m, "J")
        for t in range(1, i + 1):
            src = O[t - 1]; kk = k if t == 1 else 4
            h3 = f"u{m}" if t == 1 else f"Nt.le.rwr({ln(src)}, {dd(pl(t-1, 'Q'))}, 4n+{dd(K)}, {lenp(t-1)}, Nt.le.trans({dd('1n+' + K)}, {dd('Q')}, {dd(pl(t-1, 'Q'))}, ddle(1n+{K}, Q, j{m}), Nt.le.addl({4*(t-1)}n, {dd('Q')})))"
            end = 4 * t
            ll = f"{kk}n+{ln(src)}"
            hb_ = f"Nt.lt.rw({ll}, {end}n+{dd('Q')}, 1n+{BD}, Equal.cong(Nat, Nat, y => {kk}n+y, {ln(src)}, {cdd(c, 'Q') if t == 1 else dd(pl(t-1, 'Q'))}, {'hn' if t == 1 else lenp(t-1)}), {f'Nt.lt.k({15-end}n, {end}n+{dd(chr(81))}, 1n+{BD}, Nt.lt.le1(15n+{dd(chr(81))}, {BD}, hb))'})"
            pf.append((f"<ATC(d, {kk}n, {src}, Dd, {K}, k{m}, {h3}, {hb_})", at(T_(O[t]), K)))
        return chain("U32", V[m], *pf)
    steps = [(cong(AU, AU, f"z => {wrap('z', 1)}", sset(arrs[0], 0), arrs[1], s0), wrap(arrs[1], 1))]
    for i in (1, 2, 3):
        pr = f"AW(d, hd, h2, Dd, cs, hc, h4, {O[i]}, {GG[i]}, {pl(i, 'Q')}, {pl(i, 'J')}, {qs[i]}, UA{i}(d, h2, q, Q, eq, b{i}), hq{i}, j1, {V[i]}, {V[i+1]}, {rd(i, i)}, {rd(i, i+1)}, i{i})"
        steps.append((cong(AU, AU, f"z => {wrap('z', i+1)}", sset(arrs[i], i), arrs[i + 1], pr) if i < 3 else pr, wrap(arrs[i + 1], i + 1)))
    start = f"F.cp_four({A0}, q, j, {s_}, old, {mh})"
    L.append(schain(AU, start, reads[:4] + [(reads[4][0], wrap(arrs[0], 0))] + steps))
    w(defn(f"FOUR{c}", ctx, eq(start, arrs[4], AU), "\n".join(L), "four words copied, the first at the end's" if c == 0 else None))
if os.path.exists("gen_fout5.py"): exec(open("gen_fout5.py").read())
