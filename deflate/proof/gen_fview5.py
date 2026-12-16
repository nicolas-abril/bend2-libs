# The fifth part of gen_fview.py: RF, OUT and IN.
CD = [("d", "Nat"), ("h2", lt("2n+d", "32n")), ("rs", LU), ("hl", lt("Pk.lenn(rs)", "Lk.Bd(d)")), ("E", "Nat"), ("hEd", lt("E", "Lk.Bd(d)"))]
w(f'''# Words in the input's room
# -------------------------

# word I is in the window when 8 bytes from its first are
def WR.b({params(CD)}, +I: Nat, +h: {lt(f"8n+{dd('I')}", "1n+E")}) -> {lt(dd("I"), "Lk.Bd(d)")}:
  Nt.lt.le2({dd("I")}, E, Lk.Bd(d), Nt.lt.k(7n, {dd("I")}, E, h), Nt.lt.le1(E, Lk.Bd(d), hEd))

def WR.q({params(CD)}, +I: Nat, +h: {lt(f"8n+{dd('I')}", "1n+E")}) -> {lt("I", "Arr.AR.P2(d)")}:
  Nt.lt.rw(I, Pk.q4({dd("I")}), Arr.AR.P2(d), {sym("Nat", f"Pk.q4({dd('I')})", "I", "Pk.q4.c0(I)")}, Pk.q4.lt({dd("I")}, Arr.AR.P2(d), WR.b({args(CD)}, I, h)))

# 4 ip, as a shift
def dbl.lt2(+x: Nat, +P: Nat, +h: {lt("x", "P")}) -> {lt("Nat.double(x)", "Nat.double(P)")}:
  {tr("Bool", "Nat.is_lt(Nat.double(x), Nat.double(P))", "Nat.is_lt(x, P)", "True{}", "Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(x), Nat.double(P)), Nat.cmp(x, P), Nt.dbl.cmp(x, P))", "h")}

def HB(+p: Nat, +x: Nat, +q: Nat, +h1: {lt("x", "Arr.AR.P2(q)")}, +h2: {lt("q", "p")}) -> {lt("x", "Arr.AR.H(1n+p)")}:
  Arr.BP.lt.trans(x, Arr.AR.P2(q), Arr.AR.P2(p), h1, Arr.AR.p2.lt(q, p, h2))

def SH2({params(CD)}, +ip: U32, +I: Nat, +hI: {eq("U32.to_nat(ip)", "I", "Nat")}, +h: {lt(f"8n+{dd('I')}", "1n+E")}) -> {eq("U32.to_nat(U32.shln(ip, 2n))", dd("I"), "Nat")}:
  +h1 = WR.q({args(CD)}, I, h)
  +a1 = HB(31n, I, d, h1, Pk.lt.pred(d, 31n, h2))
  +e1 = {tr("Nat", "U32.to_nat(U32.shl(ip))", "Nat.double(U32.to_nat(ip))", "Nat.double(I)", "Arr.AR.u32.shl(ip, Nt.lt.rw(U32.to_nat(ip), I, Arr.AR.H(32n), hI, a1))", CN("y => Nat.double(y)", "U32.to_nat(ip)", "I", "hI"))}
  +a2 = HB(31n, Nat.double(I), 1n+d, Nt.dbl.p2(d, Nat.double(I), dbl.lt2(I, Arr.AR.P2(d), h1)), h2)
  {tr("Nat", "U32.to_nat(U32.shl(U32.shl(ip)))", "Nat.double(U32.to_nat(U32.shl(ip)))", dd("I"), "Arr.AR.u32.shl(U32.shl(ip), Nt.lt.rw(U32.to_nat(U32.shl(ip)), Nat.double(I), Arr.AR.H(32n), e1, a2))", CN("y => Nat.double(y)", "U32.to_nat(U32.shl(ip))", "Nat.double(I)", "e1"))}

''')
# RF
wd = AT("U32.to_nat(ip)"); wI = AT("I")
RX = lambda W: ("(ip + 1 : U32)", f"U32.or(lo, U32.shln({W}, U32.to_nat(bc)))", f"U32.shrn(U32.shr({W}), U32.to_nat((31 - bc : U32)))", "(bc + 32 : U32)")
m_ = "Nat.sub(31n, B)"
b32 = bn("32n", wI); SB4 = sb("4n", dd("I"))
w(defn("RF", CD + CST + [("V", CO), ("h32b", lt("U32.to_nat(bc)", "32n")), ("hR", F0(f"Nat.is_lt({bl('V')}, 128n)")), ("!h", WF("ip", "lo", "hi", "bc", "V"))], f"Sigma<&2, &2, {lt('U32.to_nat(ip)', 'Arr.AR.P2(d)')}, _ => {WF(*RX(wd), 'V')}>",
 openw("h", lambda v, i: "\n".join(" " * i + l for l in f'''+hB32 = Nt.lt.rw(B, U32.to_nat(bc), 32n, {sym("Nat", "U32.to_nat(bc)", "B", "hB")}, h32b)
+e = Rd.add.sub(B, 31n, hB32)
+rm = ROOM(rs, E, {dd("I")}, B, X, V, hX, Nt.le.rwb(B, Nat.add(B, z), 64n, hz, Nt.le.addr(B, z)), hV, hR)
+hq = WR.q({args(CD)}, I, rm)
+ez = {chain("Nat", "z", (f"sub.of(B, z, 64n, hz)", "Nat.sub(64n, B)"), (f"<sub.of(B, Nat.add(1n+{m_}, 32n), 64n, {chain('Nat', add('B', f'Nat.add(1n+{m_}, 32n)'), (f'<aas(B, 1n+{m_}, 32n)', add(add('B', f'1n+{m_}'), '32n')), (CN('y => Nat.add(y, 32n)', add('B', f'1n+{m_}'), '32n', f'Fb.e32(B, {m_}, e)'), '64n'))})", f"Nat.add(1n+{m_}, 32n)"))}
+h6 = {tr(LB, B64("lo", "hi"), A("X", Z("z")), A("X", Z(f"Nat.add(1n+{m_}, 32n)")), "h64", cong("Nat", LB, f"y => {A('X', 'S.zeros(y)')}", "z", f"Nat.add(1n+{m_}, 32n)", "ez"))}
+rf = Fb.RFL(lo, hi, {wI}, B, {m_}, e, X, hX, h6)
+c1 = {cong("Nat", LB, "y => " + B64(f"U32.or(lo, U32.shln({AT('y')}, U32.to_nat(bc)))", f"U32.shrn(U32.shr({AT('y')}), U32.to_nat((31 - bc : U32)))"), "U32.to_nat(ip)", "I", "hI")}
+c2 = {cong("Nat", LB, "y => " + B64(f"U32.or(lo, U32.shln({wI}, y))", f"U32.shrn(U32.shr({wI}), U32.to_nat((31 - bc : U32)))"), "U32.to_nat(bc)", "B", "hB")}
+c3 = {cong("Nat", LB, "y => " + B64(f"U32.or(lo, U32.shln({wI}, B))", f"U32.shrn(U32.shr({wI}), y)"), "U32.to_nat((31 - bc : U32))", m_, f"Fb.s31(bc, B, {m_}, hB, e)")}
+q4 = {chain(LB, B64(*RX(wd)[1:3]), ("c1", B64(*RX(wI)[1:3])), ("c2", B64(f"U32.or(lo, U32.shln({wI}, B))", RX(wI)[2])), ("c3", B64(f"U32.or(lo, U32.shln({wI}, B))", f"U32.shrn(U32.shr({wI}), {m_})")), ("rf", A(A("X", b32), Z(f"1n+{m_}"))))}
+q1 = {tr("Nat", "U32.to_nat((ip + 1 : U32))", "1n+I", "1n+I", "Lk.succ.ok(d, h2, ip, I, hI, " + f"Nt.lelt(1n+I, 1n+{dd("I")}, Lk.Bd(d), LEI(I, {args(CD)}, rm), Nt.lt.le2(1n+{dd("I")}, E, Lk.Bd(d), Nt.lt.k(6n, 1n+{dd("I")}, E, rm), Nt.lt.le1(E, Lk.Bd(d), hEd)))" + ")", "{==}")}
+q2 = C32.u(bc, B, hB, hB32)
+q3 = {chain("Nat", bl(A("X", b32)), (f"RB.app.len(X, {b32})", add(bl("X"), bl(b32))), (CN(f"y => {add('y', bl(b32))}", bl("X"), "B", "hX"), add("B", bl(b32))), (CN("y => Nat.add(B, y)", bl(b32), "32n", f"RB.bits.len(32n, {wI})"), "Nat.add(B, 32n)"))}
+ew = WB0(d, rs, I, hq, hl)
+q6 = {chain(LB, A(A("X", b32), byt(dd("1n+I"))), (asc("X", b32, byt(dd("1n+I"))), A("X", A(b32, byt(dd("1n+I"))))), (C(f"y => {A('X', A('y', byt(dd('1n+I'))))}", b32, SB4, sym(LB, SB4, b32, "ew")), A("X", A(SB4, byt(dd("1n+I"))))), (C(f"y => {A('X', 'y')}", A(SB4, byt(dd("1n+I"))), byt(dd("I")), sym(LB, byt(dd("I")), A(SB4, byt(dd("1n+I"))), f"byt.k(4n, rs, E, {dd('I')}, Nt.lt.k(4n, 4n+{dd('I')}, 1n+E, rm))")), A("X", byt(dd("I")))), ("hV", "V"))}
+q8 = {CN("y => 4n+y", add("j", "P0"), dd("I"), "hj")}
+q9 = {chain("Nat", add(bl("A"), "Rd.e8(4n+j)"), (CN(f"y => {add(bl('A'), 'y')}", "Nat.add(32n, Rd.e8(j))", "Nat.add(Rd.e8(j), 32n)", "Nt.add.comm(32n, Rd.e8(j))"), add(bl("A"), "Nat.add(Rd.e8(j), 32n)")), (f"<aas({bl('A')}, Rd.e8(j), 32n)", f"Nat.add({add(bl('A'), 'Rd.e8(j)')}, 32n)"), (CN("y => Nat.add(y, 32n)", add(bl("A"), "Rd.e8(j)"), "B", "hl0"), "Nat.add(B, 32n)"))}
+qz = {tr("Nat", f"Nat.add(Nat.add(B, 32n), 1n+{m_})", f"Nat.add(Nat.add(B, 1n+{m_}), 32n)", "64n", f"ad3(B, 32n, 1n+{m_})", CN("y => Nat.add(y, 32n)", add("B", f"1n+{m_}"), "32n", f"Fb.e32(B, {m_}, e)"))}
(Nt.lt.rw(U32.to_nat(ip), I, Arr.AR.P2(d), hI, hq), (Wn{{1n+I, Nat.add(B, 32n), 1n+{m_}, P0, 4n+j, {A("X", b32)}, A}}, {tup(["q1", "q2", "qz", "q3", "q4", "q6", "hA", "q8", "q9", "h32"])}))'''.split("\n")) + "\n", 2).replace("(+hl, +h32)", "(+hl0, +h32)").rstrip("\n"), "Exported: a word put in when fewer than 32 bits wait: the same view"))
s = o.pop()
w(f'''def ad3(+a: Nat, +b: Nat, +c: Nat) -> {eq("Nat.add(Nat.add(a, b), c)", "Nat.add(Nat.add(a, c), b)", "Nat")}:
  {chain("Nat", "Nat.add(Nat.add(a, b), c)", ("aas(a, b, c)", "Nat.add(a, Nat.add(b, c))"), (CN("y => Nat.add(a, y)", "Nat.add(b, c)", "Nat.add(c, b)", "Nt.add.comm(b, c)"), "Nat.add(a, Nat.add(c, b))"), ("<aas(a, c, b)", "Nat.add(Nat.add(a, c), b)"))}

def LEI(+I: Nat, {params(CD)}, +h: {lt(f"8n+{dd('I')}", "1n+E")}) -> {lt("1n+I", f"1n+{dd('I')}") if False else lt("1n+I", "2n+" + dd("I"))}:
  Nt.le.trans(I, Nat.double(I), {dd("I")}, Nt.LE2(I), Nt.LE2(Nat.double(I)))

# a fact of from_nat(B), for x with to_nat x = B
def C32.u(+x: U32, +B: Nat, +hx: {eq("U32.to_nat(x)", "B", "Nat")}, +hB: {lt("B", "32n")}) -> {eq("U32.to_nat((x + 32 : U32))", "Nat.add(B, 32n)", "Nat")}:
  {tr("Nat", "U32.to_nat((x + 32 : U32))", "U32.to_nat((U32.from_nat(B) + 32 : U32))", "Nat.add(B, 32n)", cong("U32", "Nat", "y => U32.to_nat((y + 32 : U32))", "x", "U32.from_nat(B)", sym("U32", "U32.from_nat(B)", "x", "Nt.hfl(x, B, hx)")), "Pk.eq.true(U32.to_nat((U32.from_nat(B) + 32 : U32)), Nat.add(B, 32n), C32(B, Nt.lt.succ(B, 32n, hB)))")}

''')
w(s)
exec(open("gen_fview6.py").read()) if __import__("os").path.exists("gen_fview6.py") else None
