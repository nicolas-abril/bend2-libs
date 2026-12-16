# The sixth part of gen_fview.py: IN and OUT.
QP = "U32.to_nat(U32.shrn(bp, 2n))"
ss = "U32.shln(U32.and(bp, 3), 3n)"
X0 = bn("C", "buf")
def INT(W, s, c1, m1, sv): # lo', hi'
    v = f"U32.shrn({W}, {s})"
    return f"U32.or(buf, U32.shln({v}, {c1}))", f"U32.shrn(U32.shr({v}), {m1})"
L1, H1 = INT(AT(QP), f"U32.to_nat({ss})", "U32.to_nat(cnt)", "U32.to_nat((31 - cnt : U32))", 0)
INR = f"Sigma<&2, &2, {lt(QP, 'Arr.AR.P2(d)')}, _ => {WF('(U32.shrn(bp, 2n) + 1 : U32)', L1, H1, f'((cnt + 32) - {ss} : U32)', 'V')}>"
IC = CD + [("bp", "U32"), ("buf", "U32"), ("cnt", "U32"), ("P", "Nat"), ("C", "Nat"), ("V", CO), ("hP", eq("U32.to_nat(bp)", "P", "Nat")), ("hC", eq("U32.to_nat(cnt)", "C", "Nat")), ("hzb", eq("U32.shrn(buf, C)", "0", "U32")), ("hC32", lt("C", "32n")), ("hV", eq(A(X0, byt("P")), "V", LB)), ("hR", F0(f"Nat.is_lt({bl('V')}, 128n)"))]
mC = "Nat.sub(31n, C)"
for c in range(4):
    e8c, bk = 8 * c, 32 - 8 * c
    wQ = AT("Q"); Pc = f"{c}n+{dd('Q')}" if c else dd("Q")
    vv = f"U32.shrn({wQ}, {e8c}n)"; Bc = bn(f"{bk}n", vv); Zc = Z(f"{e8c}n"); Z1 = Z(f"1n+{mC}")
    zz = f"Nat.add({e8c}n, 1n+{mC})"
    st = [INT(AT(QP), f"U32.to_nat({ss})", "U32.to_nat(cnt)", "U32.to_nat((31 - cnt : U32))", 0)]
    b = lambda W, s, c1, m1: B64(*INT(W, s, c1, m1, 0))
    u31 = "U32.to_nat((31 - cnt : U32))"
    body = f'''  +rm = {"" if c else ""}{tr("Bool", f"Nat.is_lt(8n+{Pc}, 1n+E)", "Nat.is_lt(8n+P, 1n+E)", "True{}", cb("y => Nat.is_lt(8n+y, 1n+E)", Pc, "P", sym("Nat", "P", Pc, "eP")), f"ROOM(rs, E, P, C, {X0}, V, RB.bits.len(C, buf), Nt.lt.le2(C, 32n, 65n, hC32, {{==}}), hV, hR)")}
  +rq = Nt.lt.k({c}n, 8n+{dd("Q")}, 1n+E, rm)
  +hq = WR.q({args(CD)}, Q, rq)
  +e = Rd.add.sub(C, 31n, hC32)
  +e1 = Fb.e32(C, {mC}, e)
  +h0 = {chain(LB, B64("buf", "0"), (C(f"y => {A('y', bn('32n', '0'))}", bn("32n", "buf"), A(X0, Z1), tr(LB, bn("32n", "buf"), bn(f"Nat.add(C, 1n+{mC})", "buf"), A(X0, Z1), cong("Nat", LB, "y => S.bitsn(y, buf)", "32n", f"Nat.add(C, 1n+{mC})", sym("Nat", f"Nat.add(C, 1n+{mC})", "32n", "e1")), f"RB.hi(C, 1n+{mC}, buf, hzb)")), A(A(X0, Z1), bn("32n", "0"))), (C(f"y => {A(A(X0, Z1), 'y')}", bn("32n", "0"), Z("32n"), "RB.bits0(32n)"), A(A(X0, Z1), Z("32n"))), (asc(X0, Z1, Z("32n")), A(X0, A(Z1, Z("32n")))), (C(f"y => {A(X0, 'y')}", A(Z1, Z("32n")), Z(f"Nat.add(1n+{mC}, 32n)"), f"RB.zeros.add(1n+{mC}, 32n)"), A(X0, Z(f"Nat.add(1n+{mC}, 32n)"))))}
  +rf = Fb.RFL(buf, 0, {vv}, C, {mC}, e, {X0}, RB.bits.len(C, buf), h0)
  +ev = Fb.bits.shr({wQ}, {e8c}n, {bk}n, {{==}})
  +q4 = {chain(LB, b(AT(QP), f"U32.to_nat({ss})", "U32.to_nat(cnt)", u31),
     (cong("Nat", LB, "y => " + b(AT("y"), f"U32.to_nat({ss})", "U32.to_nat(cnt)", u31), QP, "Q", "hQ"), b(wQ, f"U32.to_nat({ss})", "U32.to_nat(cnt)", u31)),
     (cong("U32", LB, "y => " + b(wQ, "U32.to_nat(y)", "U32.to_nat(cnt)", u31), ss, str(e8c), "hs"), b(wQ, f"{e8c}n", "U32.to_nat(cnt)", u31)),
     (cong("Nat", LB, "y => " + b(wQ, f"{e8c}n", "y", u31), "U32.to_nat(cnt)", "C", "hC"), b(wQ, f"{e8c}n", "C", u31)),
     (cong("Nat", LB, "y => " + b(wQ, f"{e8c}n", "C", "y"), u31, mC, f"Fb.s31(cnt, C, {mC}, hC, e)"), b(wQ, f"{e8c}n", "C", mC)),
     ("rf", A(A(X0, bn("32n", vv)), Z1)),
     (C(f"y => {A(A(X0, 'y'), Z1)}", bn("32n", vv), A(Bc, Zc), "ev"), A(A(X0, A(Bc, Zc)), Z1)),
     (C(f"y => {A('y', Z1)}", A(X0, A(Bc, Zc)), A(A(X0, Bc), Zc), sym(LB, A(A(X0, Bc), Zc), A(X0, A(Bc, Zc)), asc(X0, Bc, Zc))), A(A(A(X0, Bc), Zc), Z1)),
     (asc(A(X0, Bc), Zc, Z1), A(A(X0, Bc), A(Zc, Z1))),
     (C(f"y => {A(A(X0, Bc), 'y')}", A(Zc, Z1), Z(zz), f"RB.zeros.add({e8c}n, 1n+{mC})"), A(A(X0, Bc), Z(zz))))}
  +q1 = Lk.succ.ok(d, h2, U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+{dd("Q")}, Lk.Bd(d), LEI(Q, {args(CD)}, rq), Nt.lt.le2(1n+{dd("Q")}, E, Lk.Bd(d), Nt.lt.k(6n, 1n+{dd("Q")}, E, rq), Nt.lt.le1(E, Lk.Bd(d), hEd))))
  +q2 = {chain("Nat", f"U32.to_nat(((cnt + 32) - {ss} : U32))", (cong("U32", "Nat", "y => U32.to_nat(((cnt + 32) - y : U32))", ss, str(e8c), "hs"), f"U32.to_nat(((cnt + 32) - {e8c} : U32))"), (cong("U32", "Nat", f"y => U32.to_nat(((y + 32) - {e8c} : U32))", "cnt", "U32.from_nat(C)", sym("U32", "U32.from_nat(C)", "cnt", "Nt.hfl(cnt, C, hC)")), f"U32.to_nat(((U32.from_nat(C) + 32) - {e8c} : U32))"), (f"Pk.eq.true(U32.to_nat(((U32.from_nat(C) + 32) - {e8c} : U32)), Nat.add(C, {bk}n), IB{c}(C, hC32))", f"Nat.add(C, {bk}n)"))}
  +qz = {chain("Nat", f"Nat.add(Nat.add(C, {bk}n), {zz})", (f"aas(C, {bk}n, {zz})", f"Nat.add(C, Nat.add(32n, 1n+{mC}))"), (CN("y => Nat.add(C, y)", f"Nat.add(32n, 1n+{mC})", f"Nat.add(1n+{mC}, 32n)", f"Nt.add.comm(32n, 1n+{mC})"), f"Nat.add(C, Nat.add(1n+{mC}, 32n))"), (f"<aas(C, 1n+{mC}, 32n)", f"Nat.add(Nat.add(C, 1n+{mC}), 32n)"), (CN("y => Nat.add(y, 32n)", f"Nat.add(C, 1n+{mC})", "32n", "e1"), "64n"))}
  +q3 = {chain("Nat", bl(A(X0, Bc)), (f"RB.app.len({X0}, {Bc})", add(bl(X0), bl(Bc))), (CN(f"y => {add('y', bl(Bc))}", bl(X0), "C", "RB.bits.len(C, buf)"), add("C", bl(Bc))), (CN("y => Nat.add(C, y)", bl(Bc), f"{bk}n", f"RB.bits.len({bk}n, {vv})"), f"Nat.add(C, {bk}n)"))}
  +ew = WB{c}(d, rs, Q, hq, hl)
  +hA = {tr(LB, A(X0, byt(Pc)), A(X0, byt("P")), "V", cong("Nat", LB, f"y => {A(X0, byt('y'))}", Pc, "P", sym("Nat", "P", Pc, "eP")), "hV")}
  +q6 = {chain(LB, A(A(X0, Bc), byt(dd("1n+Q"))), (asc(X0, Bc, byt(dd("1n+Q"))), A(X0, A(Bc, byt(dd("1n+Q"))))), (C(f"y => {A(X0, A('y', byt(dd('1n+Q'))))}", Bc, sb(f"{4-c}n", Pc), sym(LB, sb(f"{4-c}n", Pc), Bc, "ew")), A(X0, A(sb(f"{4-c}n", Pc), byt(dd("1n+Q"))))), (C(f"y => {A(X0, 'y')}", A(sb(f"{4-c}n", Pc), byt(dd("1n+Q"))), byt(Pc), sym(LB, byt(Pc), A(sb(f"{4-c}n", Pc), byt(dd("1n+Q"))), f"byt.k({4-c}n, rs, E, {Pc}, Nt.lt.k({4+c}n, 4n+{dd('Q')}, 1n+E, rm))")), A(X0, byt(Pc))), ("hA", "V"))}
  +q9 = {CN(f"y => Nat.add(y, {bk}n)", bl(X0), "C", "RB.bits.len(C, buf)")}
  +q10 = Nt.lt.rw({bl(X0)}, C, 32n, RB.bits.len(C, buf), hC32)
  (Nt.lt.rw({QP}, Q, Arr.AR.P2(d), hQ, hq), (Wn{{1n+Q, Nat.add(C, {bk}n), {zz}, {Pc}, {4-c}n, {A(X0, Bc)}, {X0}}}, {tup(["q1", "q2", "qz", "q3", "q4", "q6", "hA", "{==}", "q9", "q10"])}))'''
    w(defn(f"IN{c}", IC + [("Q", "Nat"), ("eP", eq("P", Pc, "Nat")), ("hQ", eq(QP, "Q", "Nat")), ("hs", eq(ss, str(e8c), "U32"))], INR, body))
w(defn("IN.c", IC + [("Q", "Nat"), ("c", "Nat"), ("hc", lt("c", "4n")), ("eP", eq("P", f"Nat.add(c, {dd('Q')})", "Nat")), ("hQ", eq(QP, "Q", "Nat")), ("hs", eq(ss, "U32.shln(Pk.c4(c), 3n)", "U32"))], INR,
  "  match c:\n" + "".join(f"    case {c}n:\n      IN{c}({args(IC)}, Q, eP, hQ, hs)\n" for c in range(4)) + f"    case 4n+(+k):\n      Pk.lt4.no({INR}, k, hc)"))
w(defn("IN", IC, INR, f'''  IN.c({args(IC)}, Pk.q4(P), Pk.r4(P), Pk.r4.lt(P), Ob.dec4(P), {tr("Nat", QP, "Pk.q4(U32.to_nat(bp))", "Pk.q4(P)", "Pk.idx.q(bp)", CN("y => Pk.q4(y)", "U32.to_nat(bp)", "P", "hP"))}, {cong("U32", "U32", "y => U32.shln(y, 3n)", "U32.and(bp, 3)", "Pk.c4(Pk.r4(P))", tr("U32", "U32.and(bp, 3)", "Pk.c4(Pk.r4(U32.to_nat(bp)))", "Pk.c4(Pk.r4(P))", "Pk.idx.r(bp)", cong("Nat", "U32", "y => Pk.c4(Pk.r4(y))", "U32.to_nat(bp)", "P", "hP")))})''', "Exported: the loop's reader from a plain one with fewer than 32 bits:\n# the rest of the input word its byte is in comes in"))
exec(open("gen_fview7.py").read()) if __import__("os").path.exists("gen_fview7.py") else None
