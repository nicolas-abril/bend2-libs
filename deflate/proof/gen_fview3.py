# The third part of gen_fview.py: the view's steps.
F0 = lambda a: eq(a, "False{}", "Bool")
CG = [("rs", LU), ("E", "Nat")]
CST = [("ip", "U32"), ("lo", "U32"), ("hi", "U32"), ("bc", "U32")]
CW = [("I", "Nat"), ("B", "Nat"), ("z", "Nat"), ("P0", "Nat"), ("j", "Nat"), ("X", CO), ("A", CO)]
hyps = lambda V: list(zip(HN, wp("ip", "lo", "hi", "bc", V)))
cb = lambda f, a, b, p: cong("Nat", "Bool", f, a, b, p)
w('''# The steps
# ---------

def aas(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), aas(p, b, c))

# b is a - T when T + b is a
def sub.of(+T: Nat, +b: Nat, +a: Nat, +h: {Nat.add(T, b) == a : Nat}) -> {b == Nat.sub(a, T) : Nat}:
  Equal.trans(Nat, b, Nat.sub(Nat.add(T, b), T), Nat.sub(a, T), Equal.sym(Nat, Nat.sub(Nat.add(T, b), T), b, Fb.sub.add(T, b)), Equal.cong(Nat, Nat, y => Nat.sub(y, T), Nat.add(T, b), a, h))

''')
TH = [("t", "U32"), ("T", "Nat"), ("m", "Nat"), ("ht", eq("U32.to_nat(t)", "T", "Nat")), ("e", eq("Nat.add(T, m)", "31n", "Nat"))]
aV = A("a", "V")
NX = ("ip", "F.fun(lo, hi, t)", "U32.shrn(hi, U32.to_nat(t))", "(bc - t : U32)")
ctx = CG + CST + TH + [("a", CO), ("V", CO), ("ha", eq(bl("a"), "T", "Nat"))]
ctx2 = ctx + CW + hyps(aV) + [("hTB", F0("Nat.is_lt(B, T)"))]
c3 = ctx2 + [("X2", CO), ("eX", eq("X", A("a", "X2"), LB)), ("eV", eq(A("X2", byt(dd("I"))), "V", LB)), ("A2", CO), ("j2", "Nat"), ("P2", "Nat")] + list(zip(["k1", "k2", "k3", "k4"], [eq(A("A2", byt("P2")), "V", LB), eq(add("j2", "P2"), dd("I"), "Nat"), eq(add(bl("a"), add(bl("A2"), "Rd.e8(j2)")), add(bl("A"), "Rd.e8(j)"), "Nat"), lt(bl("A2"), "32n")]))
B2 = "Nat.sub(B, T)"; z2 = add("z", "T")
body = f'''  +q1 = {tr("Nat", "U32.to_nat((bc - t : U32))", "Nat.sub(U32.to_nat(bc), U32.to_nat(t))", B2, f"Arr.BP.U.sub(bc, t, {tr('Bool', 'Nat.is_lt(U32.to_nat(bc), U32.to_nat(t))', 'Nat.is_lt(B, U32.to_nat(t))', 'False{}', cb('y => Nat.is_lt(y, U32.to_nat(t))', 'U32.to_nat(bc)', 'B', 'hB'), tr('Bool', 'Nat.is_lt(B, U32.to_nat(t))', 'Nat.is_lt(B, T)', 'False{}', cb('y => Nat.is_lt(B, y)', 'U32.to_nat(t)', 'T', 'ht'), 'hTB'))})", tr("Nat", "Nat.sub(U32.to_nat(bc), U32.to_nat(t))", "Nat.sub(B, U32.to_nat(t))", B2, CN("y => Nat.sub(y, U32.to_nat(t))", "U32.to_nat(bc)", "B", "hB"), CN("y => Nat.sub(B, y)", "U32.to_nat(t)", "T", "ht")))}
  +dB = DM.add_sub(T, B, hTB)
  +q2 = {chain("Nat", add(B2, z2), (f"<aas({B2}, z, T)", add(add(B2, "z"), "T")), (f"Nt.add.comm({add(B2, 'z')}, T)", add("T", add(B2, "z"))), (f"<aas(T, {B2}, z)", add(add("T", B2), "z")), (CN("y => Nat.add(y, z)", add("T", B2), "B", "dB"), add("B", "z")), ("hz", "64n"))}
  +lX = {chain("Nat", add("T", bl("X2")), (CN(f"y => {add('y', bl('X2'))}", "T", bl("a"), sym("Nat", bl("a"), "T", "ha")), add(bl("a"), bl("X2"))), ("<RB.app.len(a, X2)", bl(A("a", "X2"))), (cong(LB, "Nat", "y => S.blen(y)", A("a", "X2"), "X", sym(LB, "X", A("a", "X2"), "eX")), bl("X")), ("hX", "B"))}
  +q3 = sub.of(T, {bl("X2")}, B, lX)
  +h6 = {tr(LB, B64("lo", "hi"), A("X", Z("z")), A(A("a", "X2"), Z("z")), "h64", C(f"y => {A('y', Z('z'))}", "X", A("a", "X2"), "eX"))}
  +q4 = {tr(LB, B64("F.fun(lo, hi, t)", "U32.shrn(hi, U32.to_nat(t))"), B64("F.fun(lo, hi, t)", "U32.shrn(hi, T)"), A("X2", Z(z2)), cong("Nat", LB, "y => " + B64("F.fun(lo, hi, t)", "U32.shrn(hi, y)"), "U32.to_nat(t)", "T", "ht"), "Fb.TAKE(lo, hi, t, T, m, ht, e, a, X2, z, ha, h6)")}
  +lA = {chain("Nat", add("T", add(bl("A2"), "Rd.e8(j2)")), (CN(f"y => {add('y', add(bl('A2'), 'Rd.e8(j2)'))}", "T", bl("a"), sym("Nat", bl("a"), "T", "ha")), add(bl("a"), add(bl("A2"), "Rd.e8(j2)"))), ("k3", add(bl("A"), "Rd.e8(j)")), ("hl", "B"))}
  (Wn{{I, {B2}, {z2}, P2, j2, X2, A2}}, {tup(["hI", "q1", "q2", "q3", "q4", "eV", "k1", "k2", f"sub.of(T, {add(bl('A2'), 'Rd.e8(j2)')}, B, lA)", "k4"])})'''
w(defn("TK.b", c3, WF(*NX, "V"), body))
PXT = f'Sigma<&2, &2, {CO}, X2 => Sigma<&2, &2, {eq("X", A("a", "X2"), LB)}, _ => {eq(A("X2", byt(dd("I"))), "V", LB)}>>'
CST_ = f'CS(rs, E, V, {dd("I")}, {add(bl("A"), "Rd.e8(j)")}, {bl("a")})'
w(defn("TK.a", ctx2 + [("!px", PXT), ("!cs", CST_)], WF(*NX, "V"), f'''  match px:
    case (+X2, +px2):
      match px2:
        case (+eX, +eV):
          match cs:
            case (+A2, +cs2):
              match cs2:
                case (+j2, +cs3):
                  match cs3:
                    case (+P2, +cs4):
''' + unp("cs4", ["k1", "k2", "k3", "k4"], lambda v, i: " " * i + call("TK.b", c3) + "\n", 22).rstrip("\n")))
hlX = lambda k, h: tr("Bool", f"Nat.is_lt({k}, {bl('a')})", f"Nat.is_lt({k}, T)", "False{}", cb(f"y => Nat.is_lt({k}, y)", bl("a"), "T", "ha"), tr("Bool", f"Nat.is_lt({k}, T)", "Nat.is_lt(B, T)", "False{}", cb("y => Nat.is_lt(y, T)", k, "B", h), "hTB"))
w(defn("TK", ctx + [("hT", F0("Nat.is_lt(U32.to_nat(bc), T)")), ("hR", F0(f"Nat.is_lt({bl('V')}, 128n)")), ("!h", WF("ip", "lo", "hi", "bc", aV))], WF(*NX, "V"),
  openw("h", lambda v, i: f'''{" " * i}+hTB = {tr("Bool", "Nat.is_lt(B, T)", "Nat.is_lt(U32.to_nat(bc), T)", "False{}", cb("y => Nat.is_lt(y, T)", "B", "U32.to_nat(bc)", sym("Nat", "U32.to_nat(bc)", "B", "hB")), "hT")}
{" " * i}+hR2 = {tr("Bool", f"Nat.is_lt({bl(aV)}, 128n)", f"Nat.is_lt({add(bl('a'), bl('V'))}, 128n)", "False{}", cb("y => Nat.is_lt(y, 128n)", bl(aV), add(bl("a"), bl("V")), "RB.app.len(a, V)"), f"Lk.ge.addl({bl('a')}, {bl('V')}, 128n, hR)")}
{" " * i}+rm = ROOM(rs, E, {dd("I")}, B, X, {aV}, hX, Nt.le.rwb(B, Nat.add(B, z), 64n, hz, Nt.le.addr(B, z)), hV, hR2)
{" " * i}+eqA = {tr(LB, A("A", byt("P0")), aV, aV, "hA", "{==}")}
{" " * i}{call("TK.a", ctx2)[:-1]}, PX(a, X, {byt(dd("I"))}, V, {hlX(bl("X"), "hX")}, hV), CONS(rs, E, a, A, j, P0, V, {dd("I")}, hj, Nt.lt.k(8n, {dd("I")}, 1n+E, rm), hA, {hlX(add(bl("A"), "Rd.e8(j)"), "hl")}, h32))
''', 2).rstrip("\n"), "Exported: t <= 31 bits a taken off the view of a ++ V"))
w(f'''# the low T bits of the buffer, when T <= 32 of the view's are there
def LK.a({params(CG + CST + [("a", CO), ("V", CO), ("R", "Nat"), ("e", eq(f"Nat.add({bl('a')}, R)", "32n", "Nat"))] + CW + [("h64", hyps(aV)[4][1])])}, px: {PXT}) -> {eq(bn(bl("a"), "lo"), "a", LB)}:
  match px:
    case (+X2, +q):
      match q:
        case (+eX, +eV):
          Fb.LOW(lo, hi, {bl("a")}, R, e, a, {A("X2", Z("z"))}, {{==}}, {chain(LB, B64("lo", "hi"), ("h64", A("X", Z("z"))), (C(f"y => {A('y', Z('z'))}", "X", A("a", "X2"), "eX"), A(A("a", "X2"), Z("z"))), (asc("a", "X2", Z("z")), A("a", A("X2", Z("z")))))})

''')
lk = CG + CST + [("a", CO), ("V", CO), ("R", "Nat"), ("e", eq(f"Nat.add({bl('a')}, R)", "32n", "Nat"))]
w(defn("LK", lk + [("hT", F0(f"Nat.is_lt(U32.to_nat(bc), {bl('a')})")), ("!h", WF("ip", "lo", "hi", "bc", aV))], eq(bn(bl("a"), "lo"), "a", LB),
  openw("h", lambda v, i: " " * i + f"LK.a({args(lk + CW)}, h64, PX(a, X, {byt(dd('I'))}, V, {tr('Bool', f'Nat.is_lt({bl(chr(88))}, {bl(chr(97))})', f'Nat.is_lt(U32.to_nat(bc), {bl(chr(97))})', 'False{}', cb(f'y => Nat.is_lt(y, {bl(chr(97))})', bl('X'), 'U32.to_nat(bc)', tr('Nat', bl('X'), 'B', 'U32.to_nat(bc)', 'hX', sym('Nat', 'U32.to_nat(bc)', 'B', 'hB'))), 'hT')}, hV))\n", 2).rstrip("\n"), "Exported: the buffer's low bits are the view's first, 32 at most"))
exec(open("gen_fview4.py").read()) if __import__("os").path.exists("gen_fview4.py") else None
