# The sixth part of gen_fout.py: the far copy, puts, the near copy, the wipe.
n = ln("os")
w(f'''# Ranges
# ------

def RG(+d: Nat, G: {LU}, +n: Nat, +h: {lt(f"Nat.add({ln('G')}, n)", f"1n+{BD}")}) -> {RNG("n", "G")}:
  match G:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      Arr.BP.and.mk(Nat.is_lt(n, {BD}), rng(d, r, 1n+n), Nt.lt.k({ln("r")}, n, {BD}, h), RG(d, r, 1n+n, Nt.lt.rw(Nat.add({ln("r")}, 1n+n), 1n+Nat.add({ln("r")}, n), 1n+{BD}, Arr.C4.Nat.add_succ({ln("r")}, n), h)))

# 15 bytes of room are enough
def RG15(+d: Nat, +G: {LU}, +n: Nat, +hG: {lt(ln("G"), "16n")}, +hb: {lt("15n+n", BD)}) -> {RNG("n", "G")}:
  RG(d, G, n, Nt.lelt(Nat.add({ln("G")}, n), 15n+n, 1n+{BD}, Nt.add.le.l({ln("G")}, 15n, n, hG), Nt.lt.succ(15n+n, {BD}, hb)))

''')
MEQ = lambda m: f"U32.shln(Pk.c4({m}), 3n)"
Lc = "1n+l"
FRES = lambda lhs: f"Sigma<&2, &2, {LU}, G2 => Sigma<&2, &2, {eq(lhs, CF(AR('G2', cpy(Lc, 'os'))), CFT)}, _ => {lt(ln('G2'), '16n')}>>"
SS = f"Nat.add(cs, {dd('J')})"
ddlt = lambda a, b, h: f"dd.inv({a}, {b}, {h})"
w(f'''# A far copy
# ----------

def dd.inv(+a: Nat, +b: Nat, +h: {lt("Ob.dd(a)", "Ob.dd(b)")}) -> {lt("a", "b")}:
  {tr("Bool", "Nat.is_lt(a, b)", "Nat.is_lt(Ob.dd(a), Ob.dd(b))", "True{}", sym("Bool", "Nat.is_lt(Ob.dd(a), Ob.dd(b))", "Nat.is_lt(a, b)", tr("Bool", "Nat.is_lt(Ob.dd(a), Ob.dd(b))", "Nat.is_lt(Nat.double(a), Nat.double(b))", "Nat.is_lt(a, b)", "Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Ob.dd(a), Ob.dd(b)), Nat.cmp(Nat.double(a), Nat.double(b)), Nt.dbl.cmp(Nat.double(a), Nat.double(b)))", "Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Nt.dbl.cmp(a, b))")), "h")}

# cp_tail, whether there is more or not
def TAIL(b: Bool, +w: List<&2, U32>, +G: List<&2, U32>, +d: Nat, +n: U32, +N: Nat, +q: U32, +j: U32, +s: U32, +eN: {eq("U32.to_nat(n)", "N", "Nat")}, +h: {eq("U32.is_gt(n, 15)", "b", "Bool")}) -> {eq(f"F.cp_tail({AR('G', 'w')}, n, q, j, s, b)", f"F.cp_more(Pk.q4(Pk.q4(N)), {CF(AR('G', 'w'))}, (q + 4 : U32), (j + 4 : U32), s)", CFT)}:
  match b:
    case True{{}}:
      Equal.cong(Nat, F.Cf, m => F.cp_more(m, {CF(AR('G', 'w'))}, (q + 4 : U32), (j + 4 : U32), s), U32.to_nat(U32.shrn(n, 4n)), Pk.q4(Pk.q4(N)), shr4(n, N, eN))
    case False{{}}:
      +h2 = {tr("Bool", "Cmp.is_gt(Nat.cmp(N, 15n))", "Cmp.is_gt(U32.cmp(n, 15))", "False{}", tr("Bool", "Cmp.is_gt(Nat.cmp(N, 15n))", "Cmp.is_gt(Nat.cmp(U32.to_nat(n), 15n))", "Cmp.is_gt(U32.cmp(n, 15))", cb("y => Cmp.is_gt(Nat.cmp(y, 15n))", "N", "U32.to_nat(n)", sym("Nat", "U32.to_nat(n)", "N", "eN")), "Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), Nat.cmp(U32.to_nat(n), U32.to_nat(15)), U32.cmp(n, 15), Arr.BP.U.cmp(n, 15))"), "h")}
      Equal.cong(Nat, F.Cf, m => F.cp_more(m, {CF(AR('G', 'w'))}, (q + 4 : U32), (j + 4 : U32), s), 0n, Pk.q4(Pk.q4(N)), Equal.sym(Nat, Pk.q4(Pk.q4(N)), 0n, NM0(N, h2)))

''')
s = o.pop()
w(f'''def shr4(+n: U32, +N: Nat, +eN: {eq("U32.to_nat(n)", "N", "Nat")}) -> {eq("U32.to_nat(U32.shrn(n, 4n))", "Pk.q4(Pk.q4(N))", "Nat")}:
  {chain("Nat", "U32.to_nat(U32.shrn(n, 4n))", ("Pk.idx.q(U32.shrn(n, 2n))", "Pk.q4(U32.to_nat(U32.shrn(n, 2n)))"), (cong("Nat", "Nat", "y => Pk.q4(y)", "U32.to_nat(U32.shrn(n, 2n))", "Pk.q4(U32.to_nat(n))", "Pk.idx.q(n)"), "Pk.q4(Pk.q4(U32.to_nat(n)))"), (cong("Nat", "Nat", "y => Pk.q4(Pk.q4(y))", "U32.to_nat(n)", "N", "eN"), "Pk.q4(Pk.q4(N))"))}

''')
w(s)
for c in range(4):
    k = 4 - c
    M_ = "Pk.q4(Pk.q4(N))"; X_ = XX(M_)
    of = str(c)
    ctx = HD + [("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("cs", "Nat"), ("hc", lt("cs", "4n")), ("Dd", "Nat"), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("l", "Nat"), ("N", "Nat"), ("q", "U32"), ("jj", "U32"), ("nn", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("ej", eq("U32.to_nat(U32.shrn(jj, 2n))", "J", "Nat")), ("es", eq("U32.and(jj, 3)", "Pk.c4(cs)", "U32")), ("eN", eq("U32.to_nat(nn)", "N", "Nat")), ("eL", eq(f"{c+1}n+l", "1n+N", "Nat")), ("hb", lt(f"15n+Nat.add({Lc}, {n})", BD)), ("hjq", lt("4n+J", "Q")), ("hn", eq(n, cdd(c, "Q"), "Nat")), ("hS", eq(J0, pl(c, SS), "Nat")), ("hD", F0(f"Nat.is_lt({n}, Dd)")), ("hG", lt(ln("G"), "16n"))]
    LHS = f"F.cp_head(Array.get(U32, {A0}, q), q, jj, {of}, nn)"
    O1 = cpy(f"{k}n", "os"); G1 = f"drop({k}n, G)"
    O4, G4 = C4(C4(C4(O1))), D4(D4(D4(G1)))
    K = f"{16-c}n+{X_}"
    mh = f"U32.sub(0, U32.shln(1, U32.to_nat({8*c})))"; ml = f"U32.sub(U32.shln(1, U32.to_nat({8*c})), 1)"
    old = f"U32.and({at(GT('G', 'os'), 'Q')}, {ml})"
    jq = "U32.shrn(jj, 2n)"; sj = "U32.shln(U32.and(jj, 3), 3n)"
    gt = "U32.is_gt(nn, 15)"
    t1 = lambda s_: f"F.cp_tail(F.cp_four({A0}, q, {jq}, {s_}, {old}, {mh}), nn, q, {jq}, {s_}, {gt})"
    mor = f"F.cp_more({M_}, {CF(AR(G4, O4))}, (q + 4 : U32), ({jq} + 4 : U32), {s8})"
    fin = AR(f"dq({M_}, {G4})", f"cq({M_}, {O4}, Dd)")
    cpK = cpy(K, "os"); dK = f"drop({K}, G)"
    xL = f"Nat.add(x, {Lc})"
    ocL = cpy(Lc, "os")
    L = [f'''  +ex1 = {tr("Nat", f"Nat.add({K}, {n})", f"Nat.add({xL}, {n})", f"Nat.add(x, Nat.add({Lc}, {n}))", cong("Nat", "Nat", f"y => Nat.add(y, {n})", K, xL, "ex"), f"aas(x, {Lc}, {n})")}
  +ex2 = {chain("Nat", f"Nat.add({K}, {n})", (cong("Nat", "Nat", f"y => Nat.add({K}, y)", n, cdd(c, "Q"), "hn"), f"Nat.add({K}, {cdd(c, 'Q')})"), (cong("Nat", "Nat", f"y => {16-c}n+y", f"Nat.add({X_}, {cdd(c, 'Q')})", pl(c, f"Nat.add({X_}, {dd('Q')})"), f"addc{c}({X_}, {dd('Q')})"), f"16n+Nat.add({X_}, {dd('Q')})"))}
  +hbT = Nt.lt.rw(16n+Nat.add({X_}, {dd("Q")}), Nat.add(x, Nat.add({Lc}, {n})), {BD}, {tr("Nat", f"16n+Nat.add({X_}, {dd('Q')})", f"Nat.add({K}, {n})", f"Nat.add(x, Nat.add({Lc}, {n}))", sym("Nat", f"Nat.add({K}, {n})", f"16n+Nat.add({X_}, {dd('Q')})", "ex2"), "ex1")}, Nt.lelt(Nat.add(x, Nat.add({Lc}, {n})), 15n+Nat.add({Lc}, {n}), {BD}, Nt.add.le.l(x, 15n, Nat.add({Lc}, {n}), hx), hb))
  +hbB = Nt.lt.succ(16n+Nat.add({X_}, {dd("Q")}), {BD}, hbT)
  +hbb = AB16({X_}, {dd("Q")}, {BD}, hbB)
  +hq = Pk.q4.lt({dd("Q")}, {P2}, Nt.lt.k(15n, {dd("Q")}, {BD}, hbb))
  +hqQ = Nt.lt.rw(Q, Pk.q4({dd("Q")}), {P2}, Equal.sym(Nat, Pk.q4({dd("Q")}), Q, Pk.q4.c0(Q)), hq)
  +hbN = Nt.lt.k({Lc}, 15n+{n}, {BD}, Nt.lt.rw(Nat.add({Lc}, 15n+{n}), 15n+Nat.add({Lc}, {n}), {BD}, add15({Lc}, {n}), hb))
  +hr = RG15(d, G, {n}, hG, hbN)
  +bq = Nt.lt.k(11n, 4n+{dd("Q")}, {BD}, hbb)
  +hbQ = Nt.lelt(4n+Q, 4n+{dd("Q")}, {BD}, Nt.le.trans(Q, Nat.double(Q), {dd("Q")}, Nt.LE2(Q), Nt.LE2(Nat.double(Q))), bq)
  +bJ = Nt.lelt(4n+J, Q, {BD}, Nt.lt.le1(4n+J, Q, hjq), Nt.lt.k(4n, Q, {BD}, hbQ))
  +i1 = IV.s{c}(d, Dd, cs, os, G, Q, J, hn, hS, hD, hr)
  +i2 = IV.up(d, Dd, cs, {O1}, {G1}, 1n+Q, 1n+J, i1)
  +i3 = IV.up(d, Dd, cs, {C4(O1)}, {D4(G1)}, 2n+Q, 2n+J, i2)
  +i4 = IV.up(d, Dd, cs, {C4(C4(O1))}, {D4(D4(G1))}, 3n+Q, 3n+J, i3)''']
    ls_ = chain(LU, f"cq({M_}, {O4}, Dd)", (f"cq.eq({M_}, {O4}, Dd)", cpy(X_, O4)), (cong(LU, LU, f"z => {cpy(X_, 'z')}", O4, cpy(f"{16-c}n", "os"), f"c16.eq(os, Dd, {k}n)"), cpy(X_, cpy(f"{16-c}n", "os"))), (f"<Oc.cpy.add({16-c}n, {X_}, os, Dd)", cpK), (cong("Nat", LU, f"y => {cpy('y', 'os')}", K, f"Nat.add({Lc}, x)", tr("Nat", K, xL, f"Nat.add({Lc}, x)", "ex", f"Nt.add.comm(x, {Lc})")), cpy(f"Nat.add({Lc}, x)", "os")), (f"Oc.cpy.add({Lc}, x, os, Dd)", cpy("x", ocL)))
    gs_ = chain(LU, f"dq({M_}, {G4})", (f"dq.eq({M_}, {G4})", f"drop({X_}, {G4})"), (cong(LU, LU, f"z => drop({X_}, z)", G4, f"drop({16-c}n, G)", f"d16.eq(G, {k}n)"), f"drop({X_}, drop({16-c}n, G))"), (f"drop.add({16-c}n, {X_}, G)", dK), (cong("Nat", LU, "y => drop(y, G)", K, xL, "ex"), f"drop({xL}, G)"))
    L.append(f"  +els = {ls_}"); L.append(f"  +egs = {gs_}")
    Gf = f"xg(x, {ocL}, Dd, drop({xL}, G))"
    steps = [(cong(AP, CFT, f"r => F.cp_head(r, q, jj, {of}, nn)", f"Array.get(U32, {A0}, q)", f"({A0}, {at(GT('G', 'os'), 'Q')})", f"GET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, eq, hqQ)"), t1(sj)),
      (cong("U32", CFT, f"z => {t1('z')}", sj, s8, cong("U32", "U32", "y => U32.shln(y, 3n)", "U32.and(jj, 3)", "Pk.c4(cs)", "es")), t1(s8)),
      (cong(AU, CFT, f"z => F.cp_tail(z, nn, q, {jq}, {s8}, {gt})", f"F.cp_four({A0}, q, {jq}, {s8}, {old}, {mh})", AR(G4, O4), f"FOUR{c}(d, hd, h2, Dd, cs, hc, h4, os, G, Q, J, q, {jq}, eq, ej, {old}, MK{c}(d, os, G, Q, hqQ, hn, hr), hbb, hjq, hn, hS, hD, hr)"), f"F.cp_tail({AR(G4, O4)}, nn, q, {jq}, {s8}, {gt})"),
      (f"TAIL({gt}, {O4}, {G4}, d, nn, N, q, {jq}, {s8}, eN, {{==}})", mor),
      (f"MORE({M_}, d, hd, h2, Dd, cs, hc, h4, {O4}, {G4}, 4n+Q, 4n+J, (q + 4 : U32), ({jq} + 4 : U32), UA4(d, h2, q, Q, eq, hbQ), UA4(d, h2, {jq}, J, ej, bJ), Nt.lt.rw(Nat.add({X_}, 16n+{dd('Q')}), 16n+Nat.add({X_}, {dd('Q')}), 1n+{BD}, add16({X_}, {dd('Q')}), hbB), hjq, i4)", CF(fin)),
      (cong(LU, CFT, f"z => {CF(AR(f'dq({M_}, {G4})', 'z'))}", f"cq({M_}, {O4}, Dd)", cpy("x", ocL), "els"), CF(AR(f"dq({M_}, {G4})", cpy("x", ocL)))),
      (cong(LU, CFT, f"z => {CF(AR('z', cpy('x', ocL)))}", f"dq({M_}, {G4})", f"drop({xL}, G)", "egs"), CF(AR(f"drop({xL}, G)", cpy("x", ocL)))),
      (cong(BT, CFT, f"z => {CF(arr('z'))}", GT(f"drop({xL}, G)", cpy("x", ocL)), GT(Gf, ocL), f"xg.eq(d, x, {ocL}, Dd, drop({xL}, G))"), CF(AR(Gf, ocL)))]
    sc = schain(CFT, LHS, steps)
    i_ = sc.rindex("\n")
    L.append(sc[:i_] + f"\n  ({Gf}, ({sc[i_+3:]}, xg.len(x, 16n, {ocL}, Dd, {Lc}, G, hx, hG)))")
    if c: w(f"def addc{c}(+a: Nat, +b: Nat) -> {eq(f'Nat.add(a, {c}n+b)', f'{c}n+Nat.add(a, b)', 'Nat')}:\n  {tr('Nat', f'Nat.add(a, {c}n+b)', f'{c}n+Nat.add(b, a)', f'{c}n+Nat.add(a, b)', f'Nt.add.comm(a, {c}n+b)', cong('Nat', 'Nat', f'y => {c}n+y', 'Nat.add(b, a)', 'Nat.add(a, b)', 'Nt.add.comm(b, a)'))}\n\n")
    else: w(f'''def addc0(+a: Nat, +b: Nat) -> {eq('Nat.add(a, b)', 'Nat.add(a, b)', 'Nat')}:
  {{==}}

def add15(+a: Nat, +b: Nat) -> {{Nat.add(a, 15n+b) == 15n+Nat.add(a, b) : Nat}}:
  Equal.trans(Nat, Nat.add(a, 15n+b), 15n+Nat.add(b, a), 15n+Nat.add(a, b), Nt.add.comm(a, 15n+b), Equal.cong(Nat, Nat, y => 15n+y, Nat.add(b, a), Nat.add(a, b), Nt.add.comm(b, a)))

def aas(a: Nat, +b: Nat, +c: Nat) -> {{Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), aas(p, b, c))

''')
    w(defn(f"FAR{c}.x", ctx + [("x", "Nat"), ("ex", eq(K, xL, "Nat")), ("hx", lt("x", "16n"))], FRES(LHS), "\n".join(L)))
    w(defn(f"FAR{c}.y", ctx + [("!al", ALT(c, "l", M_))], FRES(LHS), f'''  match al:
    case (+x, +r):
      match r:
        case (+ex, +hx):
          FAR{c}.x({args(ctx)}, x, ex, hx)'''))
    w(defn(f"FAR{c}", ctx, FRES(LHS), f"  FAR{c}.y({args(ctx)}, AL{c}(N, l, eL))"))
if os.path.exists("gen_fout7.py"): exec(open("gen_fout7.py").read())
