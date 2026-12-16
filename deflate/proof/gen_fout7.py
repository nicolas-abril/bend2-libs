# The last part of gen_fout.py: the copies and puts of the loop, the wipe.
FS4 = lambda f: "".join(f"    case {c}n:\n      {f(c)}\n" for c in range(4))
DC = HD + [("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("cs", "Nat"), ("hc", lt("cs", "4n")), ("Dd", "Nat"), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("l", "Nat"), ("N", "Nat"), ("q", "U32"), ("jj", "U32"), ("nn", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("ej", eq("U32.to_nat(U32.shrn(jj, 2n))", "J", "Nat")), ("es", eq("U32.and(jj, 3)", "Pk.c4(cs)", "U32")), ("eN", eq("U32.to_nat(nn)", "N", "Nat"))]
DT = [("hb", lt(f"15n+Nat.add({Lc}, {n})", BD)), ("hjq", lt("4n+J", "Q"))]
DE = DC + [("c", "Nat"), ("hcc", lt("c", "4n")), ("eL", eq(f"Nat.add(c, {Lc})", "1n+N", "Nat"))] + DT + [("hn", eq(n, f"Nat.add(c, {dd('Q')})", "Nat")), ("hS", eq(J0, f"Nat.add(c, {SS})", "Nat")), ("hD", F0(f"Nat.is_lt({n}, Dd)")), ("hG", lt(ln("G"), "16n"))]
LH = lambda of: f"F.cp_head(Array.get(U32, {A0}, q), q, jj, {of}, nn)"
a_ = args(DC); b_ = "eL, hb, hjq, hn, hS, hD, hG"
w(defn("FARd", DE, FRES(LH("Pk.c4(c)")), "  match c:\n" + FS4(lambda c: f"FAR{c}({a_}, {b_})") + f"    case 4n+(+k):\n      Pk.lt4.no({FRES(LH('Pk.c4(4n+k)'))}, k, hcc)"))
CT = HD + [("os", LU), ("G", LU), ("pos", "U32"), ("len", "U32"), ("dist", "U32"), ("l", "Nat"), ("Dd", "Nat"), ("hP", eq("U32.to_nat(pos)", n, "Nat")), ("hL", eq("U32.to_nat(len)", Lc, "Nat")), ("hDd", eq("U32.to_nat(dist)", "Dd", "Nat")), ("hb", lt(f"15n+Nat.add({Lc}, {n})", BD)), ("hG", lt(ln("G"), "16n"))]
of = "U32.and(pos, 3)"; c_ = f"Pk.r4({n})"; V_ = J0; JJ = f"Nat.sub({V_}, {c_})"; Q_ = f"Pk.q4({n})"
cs_, J_ = f"Pk.r4({JJ})", f"Pk.q4({JJ})"
jj = f"((pos - dist) - {of} : U32)"; nn = f"(({of} + len) - 1 : U32)"
S_ = f"Nat.add({cs_}, {dd(J_)})"
w(defn("FAR", CT + [("h20", F0("Nat.is_lt(Dd, 20n)")), ("h3", lt("3n+Dd", f"1n+{n}"))], FRES(f"F.copy(True{{}}, {A0}, pos, len, dist)"), f'''  +hD = Nt.le.nlt(Dd, {n}, Nt.lt.k(3n, Dd, 1n+{n}, h3))
  +eV : {eq(f"Nat.add(Dd, {V_})", n, "Nat")} = DM.add_sub(Dd, {n}, hD)
  +hV3 : {lt("3n", f"1n+{V_}")} = DM.lt_cancel(Dd, 3n, 1n+{V_}, {tr("Bool", f"Nat.is_lt(Nat.add(Dd, 3n), Nat.add(Dd, 1n+{V_}))", f"Nat.is_lt(3n+Dd, 1n+{n})", "True{}", tr("Bool", f"Nat.is_lt(Nat.add(Dd, 3n), Nat.add(Dd, 1n+{V_}))", f"Nat.is_lt(3n+Dd, Nat.add(Dd, 1n+{V_}))", f"Nat.is_lt(3n+Dd, 1n+{n})", cb(f"y => Nat.is_lt(y, Nat.add(Dd, 1n+{V_}))", "Nat.add(Dd, 3n)", "3n+Dd", "Nt.add.comm(Dd, 3n)"), cb("y => Nat.is_lt(3n+Dd, y)", f"Nat.add(Dd, 1n+{V_})", f"1n+{n}", tr("Nat", f"Nat.add(Dd, 1n+{V_})", f"1n+Nat.add(Dd, {V_})", f"1n+{n}", f"Arr.C4.Nat.add_succ(Dd, {V_})", cong("Nat", "Nat", "y => 1n+y", f"Nat.add(Dd, {V_})", n, "eV")))), "h3")})
  +hc4 = Pk.r4.lt({n})
  +hcV = Nt.le.nlt({c_}, {V_}, Nt.le.trans({c_}, 3n, {V_}, hc4, hV3))
  +eJ : {eq(f"Nat.add({c_}, {JJ})", V_, "Nat")} = DM.add_sub({c_}, {V_}, hcV)
  +edJ = Ob.dec4({JJ})
  +hS : {eq(V_, f"Nat.add({c_}, {S_})", "Nat")} = {tr("Nat", V_, f"Nat.add({c_}, {JJ})", f"Nat.add({c_}, {S_})", sym("Nat", f"Nat.add({c_}, {JJ})", V_, "eJ"), cong("Nat", "Nat", f"y => Nat.add({c_}, y)", JJ, S_, "edJ"))}
  +hn = Ob.dec4({n})
  +h16 = Nt.lt.le(20n, 16n, Dd, {{==}}, Nt.ge.lt(Dd, 20n, h20))
  +h4 = Nt.le.nlt(4n, Dd, Nt.le.trans(4n, 20n, Dd, {{==}}, Nt.ge.lt(Dd, 20n, h20)))
  +X = Nat.add({c_}, {dd(J_)})
  +lx = Nt.lt.add2(16n, Dd, X, {V_}, h16, Nt.le.rwb(X, Nat.add({c_}, {S_}), {V_}, {sym("Nat", V_, f"Nat.add({c_}, {S_})", "hS")}, Nt.add.le.r({c_}, {dd(J_)}, {S_}, Nt.le.addl({cs_}, {dd(J_)}))))
  +exq : {eq(f"Nat.add(Dd, {V_})", f"Nat.add({c_}, {dd(Q_)})", "Nat")} = {tr("Nat", f"Nat.add(Dd, {V_})", n, f"Nat.add({c_}, {dd(Q_)})", "eV", "hn")}
  +hjq = dd.inv(4n+{J_}, {Q_}, DM.lt_cancel({c_}, 16n+{dd(J_)}, {dd(Q_)}, Nt.lt.rw(Nat.add({c_}, 16n+{dd(J_)}), 16n+X, Nat.add({c_}, {dd(Q_)}), add16({c_}, {dd(J_)}), {tr("Bool", f"Nat.is_lt(16n+X, Nat.add({c_}, {dd(Q_)}))", f"Nat.is_lt(16n+X, Nat.add(Dd, {V_}))", "True{}", cb("y => Nat.is_lt(16n+X, y)", f"Nat.add({c_}, {dd(Q_)})", f"Nat.add(Dd, {V_})", sym("Nat", f"Nat.add(Dd, {V_})", f"Nat.add({c_}, {dd(Q_)})", "exq")), "lx")})))
  +eof : {eq(of, f"Pk.c4({c_})", "U32")} = {tr("U32", of, "Pk.c4(Pk.r4(U32.to_nat(pos)))", f"Pk.c4({c_})", "Pk.idx.r(pos)", cong("Nat", "U32", "y => Pk.c4(Pk.r4(y))", "U32.to_nat(pos)", n, "hP"))}
  +nof : {eq(f"U32.to_nat({of})", c_, "Nat")} = {tr("Nat", f"U32.to_nat({of})", f"U32.to_nat(Pk.c4({c_}))", c_, cong("U32", "Nat", "y => U32.to_nat(y)", of, f"Pk.c4({c_})", "eof"), f"Oc.c4.nat({c_}, hc4)")}
  +n1 = Rd.tk.cnt(pos, dist, {n}, Dd, hP, hDd, hD)
  +n2 = Rd.tk.cnt((pos - dist : U32), {of}, {V_}, {c_}, n1, nof, hcV)
  +eq1 = {tr("Nat", "U32.to_nat(U32.shrn(pos, 2n))", "Pk.q4(U32.to_nat(pos))", Q_, "Pk.idx.q(pos)", cong("Nat", "Nat", "y => Pk.q4(y)", "U32.to_nat(pos)", n, "hP"))}
  +ej1 = {tr("Nat", f"U32.to_nat(U32.shrn({jj}, 2n))", f"Pk.q4(U32.to_nat({jj}))", J_, f"Pk.idx.q({jj})", cong("Nat", "Nat", "y => Pk.q4(y)", f"U32.to_nat({jj})", JJ, "n2"))}
  +es1 = {tr("U32", f"U32.and({jj}, 3)", f"Pk.c4(Pk.r4(U32.to_nat({jj})))", f"Pk.c4({cs_})", f"Pk.idx.r({jj})", cong("Nat", "U32", "y => Pk.c4(Pk.r4(y))", f"U32.to_nat({jj})", JJ, "n2"))}
  +eA : {eq(f"Nat.add(U32.to_nat({of}), U32.to_nat(len))", f"Nat.add({c_}, {Lc})", "Nat")} = Nt.uaeq({of}, len, {c_}, {Lc}, nof, hL)
  +bA = Nt.lelt(Nat.add({c_}, {Lc}), 15n+{Lc}, {BD}, Nt.add.le.l({c_}, 15n, {Lc}, Nt.le.trans({c_}, 3n, 15n, hc4, {{==}})), Nt.lt.k({n}, 15n+{Lc}, {BD}, Nt.lt.rw(Nat.add({n}, 15n+{Lc}), 15n+Nat.add({Lc}, {n}), {BD}, Nt.add.comm({n}, 15n+{Lc}), hb)))
  +n3 : {eq(f"U32.to_nat(({of} + len : U32))", f"1n+Nat.add({c_}, l)", "Nat")} = {chain("Nat", f"U32.to_nat(({of} + len : U32))", (f"Arr.BP.U.add({of}, len, Nt.lt.rw(Nat.add(U32.to_nat({of}), U32.to_nat(len)), Nat.add({c_}, {Lc}), {U32B}, eA, Arr.BP.lt.trans(Nat.add({c_}, {Lc}), {BD}, {U32B}, bA, Lk.Bd.lt(d, h2))))", f"Nat.add(U32.to_nat({of}), U32.to_nat(len))"), ("eA", f"Nat.add({c_}, {Lc})"), (f"Arr.C4.Nat.add_succ({c_}, l)", f"1n+Nat.add({c_}, l)"))}
  +n4 = Lk.dec.ok(({of} + len : U32), Nat.add({c_}, l), n3)
  +res = FARd(d, hd, h2, os, G, {Q_}, {J_}, {cs_}, Pk.r4.lt({JJ}), Dd, h4, l, Nat.add({c_}, l), U32.shrn(pos, 2n), {jj}, {nn}, eq1, ej1, es1, n4, {c_}, hc4, Arr.C4.Nat.add_succ({c_}, l), hb, hjq, hn, hS, hD, hG)
  FAR.u({args(CT)}, eof, res)''', "Exported: a far copy, whole words"))
s = o.pop()
hdL = lambda of: f"F.cp_head(Array.get(U32, {A0}, U32.shrn(pos, 2n)), U32.shrn(pos, 2n), {jj}, {of}, {nn})"
w(defn("FAR.u", CT + [("eof", eq(of, f"Pk.c4({c_})", "U32")), ("!r", FRES(hdL(f"Pk.c4({c_})")))], FRES(f"F.copy(True{{}}, {A0}, pos, len, dist)"), f'''  match r:
    case (+G2, +p):
      match p:
        case (+e, +h):
          (G2, ({tr(CFT, hdL(of), hdL(f"Pk.c4({c_})"), CF(AR("G2", cpy(Lc, "os"))), cong("U32", CFT, f"z => {hdL('z')}", of, f"Pk.c4({c_})", "eof"), "e")}, h))'''))
w(s)
# puts
w('''# One byte put
# ------------

def zs(k: Nat, +G: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      G
    case 1n+(+p):
      Con{0, zs(p, G)}

def shl0(+n: Nat) -> {U32.shln(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(U32, U32, z => U32.shl(z), U32.shln(0, p), 0, shl0(p))

def or0(+x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+v}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, v, Word.zero(32n)), v, Bits.or_zero(32n, v))

# a zero byte past the end is there already
def mz(+d: Nat, +t: Arr.D.BT, +n: Nat) -> {Pk.M.put(d, t, n, 0) == t : Arr.D.BT}:
  +s = U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n))
  +a = Arr.AR.A.at(d, t, Pk.q4(n))
  Equal.trans(Arr.D.BT, Pk.M.put(d, t, n, 0), Arr.AR.A.put(d, t, Pk.q4(n), a), t, Equal.cong(U32, Arr.D.BT, z => Arr.AR.A.put(d, t, Pk.q4(n), z), U32.or(a, U32.shln(0, s)), a, Equal.trans(U32, U32.or(a, U32.shln(0, s)), U32.or(a, 0), a, Equal.cong(U32, U32, z => U32.or(a, z), U32.shln(0, s), 0, shl0(s)), or0(a))), pz(d, t, Pk.q4(n)))

def zs.eq(+d: Nat, k: Nat, +G: List<&2, U32>, +t: Arr.D.BT, +n: Nat) -> {pks(d, zs(k, G), t, n) == pks(d, G, t, Nat.add(k, n)) : Arr.D.BT}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Arr.D.BT, pks(d, zs(p, G), Pk.M.put(d, t, n, 0), 1n+n), pks(d, zs(p, G), t, 1n+n), pks(d, G, t, 1n+Nat.add(p, n)), Equal.cong(Arr.D.BT, Arr.D.BT, z => pks(d, zs(p, G), z, 1n+n), Pk.M.put(d, t, n, 0), t, mz(d, t, n)),
        Equal.trans(Arr.D.BT, pks(d, zs(p, G), t, 1n+n), pks(d, G, t, Nat.add(p, 1n+n)), pks(d, G, t, 1n+Nat.add(p, n)), zs.eq(d, p, G, t, 1n+n), Equal.cong(Nat, Arr.D.BT, m => pks(d, G, t, m), Nat.add(p, 1n+n), 1n+Nat.add(p, n), Arr.C4.Nat.add_succ(p, n))))

# the garbage after a byte put at offset c of the end's word: the word's
# own becomes zeros
def pg(+c: Nat, +G: List<&2, U32>) -> List<&2, U32>:
  match c:
''' + FS4(lambda c: f"zs({3-c}n, drop({4-c}n, G))") + '''    case 4n+k:
      G

def pg.len(+c: Nat, +G: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(G), 16n) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(pg(c, G)), 16n) == True{} : Bool}:
  match c G:
''')
for c in range(4):
    for g in range(4 - c):
        pat = "Nil{}"
        for i in reversed(range(g)): pat = f"Con{{+g{i}, {pat}}}"
        w(f"    case {c}n {pat}:\n      {{==}}\n")
    pat = "+r"
    for i in reversed(range(4 - c)): pat = f"Con{{+g{i}, {pat}}}"
    w(f"    case {c}n {pat}:\n      Pk.lt.pred({3-c}n+Pk.lenn(r), 16n, h)\n")
w("    case 4n+(+k) G:\n      h\n\n")
PC = [("d", "Nat"), ("hd", lt("d", "32n")), ("os", LU), ("G", LU), ("Q", "Nat"), ("q", "U32"), ("b", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("hqQ", lt("Q", P2)), ("hr", RNG(n, "G")), ("h8", eq(m8("b"), "b", "U32"))]
PL = lambda s_: f"F.put_got(Array.get(U32, {A0}, q), q, {s_}, b)"
for c in range(4):
    k = 4 - c; sn = f"U32.to_nat({8*c})"
    ml = f"U32.sub(U32.shln(1, {sn}), 1)"; g0 = at(GT("G", "os"), "Q"); oq = at(T_("os"), "Q")
    v0 = f"U32.or(U32.and({g0}, {ml}), U32.shln(b, {sn}))"
    v1 = f"U32.or({oq}, U32.shln({m8('b')}, {sn}))"
    cc = cdd(c, "Q"); dG = f"drop({k}n, G)"
    hr2 = tr("Bool", f"rng(d, G, {cc})", f"rng(d, G, {n})", "True{}", cb("y => rng(d, G, y)", cc, n, sym("Nat", n, cc, "hn")), "hr")
    Tb = T_("Con{b, os}")
    fin = f"zs({3-c}n, {dG})"
    steps = [(cong(AP, AU, f"r => F.put_got(r, q, {8*c}, b)", f"Array.get(U32, {A0}, q)", f"({A0}, {g0})", f"GET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, eq, hqQ)"), f"Array.set(U32, {A0}, q, {v0})"),
      (f"SET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, {v0}, eq, hqQ)", arr(put(GT("G", "os"), "Q", v0))),
      (cong("U32", AU, f"z => {arr(put(GT('G', 'os'), 'Q', 'z'))}", v0, v1, tr("U32", v0, f"U32.or({oq}, U32.shln(b, {sn}))", v1, cong("U32", "U32", f"z => U32.or(z, U32.shln(b, {sn}))", f"U32.and({g0}, {ml})", oq, f"MK{c}(d, os, G, Q, hqQ, hn, hr)"), cong("U32", "U32", f"z => U32.or({oq}, U32.shln(z, {sn}))", "b", m8("b"), sym("U32", m8("b"), "b", "h8")))), arr(put(GT("G", "os"), "Q", v1))),
      (cong("Nat", AU, f"y => {arr(put(pks(T_('os'), 'y', 'G'), 'Q', v1))}", n, cc, "hn"), arr(put(pks(T_("os"), cc, "G"), "Q", v1))),
      (cong(BT, AU, f"z => {arr('z')}", put(pks(T_("os"), cc, "G"), "Q", v1), pks(put(T_("os"), "Q", v1), dd("1n+Q"), dG), f"pks.S{c}(d, G, {T_('os')}, Q, {v1}, hqQ, Pk.packr.perf(d, os), {hr2})"), arr(pks(put(T_("os"), "Q", v1), dd("1n+Q"), dG))),
      (cong(BT, AU, f"z => {arr(pks('z', dd('1n+Q'), dG))}", put(T_("os"), "Q", v1), Tb, sym(BT, Tb, put(T_("os"), "Q", v1), tr(BT, Tb, mput(T_("os"), cc, m8("b")), put(T_("os"), "Q", v1), cong("Nat", BT, f"y => {mput(T_('os'), 'y', m8('b'))}", n, cc, "hn"), f"Ob.mput.eq(d, {T_('os')}, {cc}, Q, {c}n, {m8('b')}, Pk.q4.c{c}(Q), Pk.r4.c{c}(Q))"))), arr(pks(Tb, dd("1n+Q"), dG))),
      ("<" + cong(BT, AU, f"z => {arr('z')}", pks(Tb, "1n+" + n, fin), pks(Tb, dd("1n+Q"), dG), tr(BT, pks(Tb, "1n+" + n, fin), pks(Tb, f"{4-c}n+{n}", dG), pks(Tb, dd("1n+Q"), dG), f"zs.eq(d, {3-c}n, {dG}, {Tb}, 1n+{n})", cong("Nat", BT, f"y => {pks(Tb, f'{4-c}n+y', dG)}", n, cc, "hn"))), AR(fin, "Con{b, os}"))]
    w(defn(f"PUT{c}", PC + [("hn", eq(n, cc, "Nat"))], eq(PL(str(8 * c)), AR(fin, "Con{b, os}"), AU), schain(AU, PL(str(8 * c)), steps)))
w(defn("PUTd", PC + [("c", "Nat"), ("hc", lt("c", "4n")), ("hn", eq(n, f"Nat.add(c, {dd('Q')})", "Nat"))], eq(PL(MEQ("c")), AR("pg(c, G)", "Con{b, os}"), AU), "  match c:\n" + FS4(lambda c: f"PUT{c}({args(PC)}, hn)") + f"    case 4n+(+k):\n      Pk.lt4.no({eq(PL(MEQ('4n+k')), AR('pg(4n+k, G)', 'Con{b, os}'), AU)}, k, hc)"))
PP_ = HD + [("os", LU), ("G", LU), ("pos", "U32"), ("b", "U32"), ("hP", eq("U32.to_nat(pos)", n, "Nat")), ("h8", eq(m8("b"), "b", "U32")), ("hb", lt(f"15n+{n}", BD)), ("hG", lt(ln("G"), "16n"))]
so = f"U32.shln({of}, 3n)"
P_ = lambda s_: f"F.put_got(Array.get(U32, {A0}, U32.shrn(pos, 2n)), U32.shrn(pos, 2n), {s_}, b)"
w(defn("PUT", PP_, eq(f"F.put({A0}, pos, b)", AR(f"pg({c_}, G)", "Con{b, os}"), AU), f'''  +eof = {cong("U32", "U32", "y => U32.shln(y, 3n)", of, f"Pk.c4({c_})", tr("U32", of, "Pk.c4(Pk.r4(U32.to_nat(pos)))", f"Pk.c4({c_})", "Pk.idx.r(pos)", cong("Nat", "U32", "y => Pk.c4(Pk.r4(y))", "U32.to_nat(pos)", n, "hP")))}
  +eq1 = {tr("Nat", "U32.to_nat(U32.shrn(pos, 2n))", "Pk.q4(U32.to_nat(pos))", Q_, "Pk.idx.q(pos)", cong("Nat", "Nat", "y => Pk.q4(y)", "U32.to_nat(pos)", n, "hP"))}
  +hq = Pk.q4.lt({n}, {P2}, Nt.lt.k(15n, {n}, {BD}, hb))
  {tr(AU, P_(so), P_(MEQ(c_)), AR(f"pg({c_}, G)", "Con{b, os}"), cong("U32", AU, f"z => {P_('z')}", so, MEQ(c_), "eof"), f"PUTd(d, hd, os, G, {Q_}, U32.shrn(pos, 2n), b, eq1, hq, RG15(d, G, {n}, hG, hb), h8, {c_}, Pk.r4.lt({n}), Ob.dec4({n}))")}''', "Exported: a literal"))
if os.path.exists("gen_fout8.py"): exec(open("gen_fout8.py").read())
