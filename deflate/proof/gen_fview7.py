# The last part of gen_fview.py: OUT.
R_, K_ = "U32.to_nat(rO(bc))", "U32.to_nat(kO(bc))"
PRD = lambda c: f"Bool.and(Nat.is_lt(U32.to_nat(rO({c})), 32n), Bool.and(Nat.is_eq({add(f'U32.to_nat(rO({c}))', f'Rd.e8(U32.to_nat(kO({c})))')}, B), Bool.or(Nat.is_eq(U32.to_nat(kO({c})), 0n), Nat.is_lt(23n, U32.to_nat(rO({c}))))))"
g1, g2, g3 = f"Nat.is_lt({R_}, 32n)", f"Nat.is_eq({add(R_, f'Rd.e8({K_})')}, B)", f"Bool.or(Nat.is_eq({K_}, 0n), Nat.is_lt(23n, {R_}))"
bufO = "U32.and(lo, Rd.mask(R))"
w(f'''# Back to a plain reader
# ----------------------

def e8.mono(+j: Nat, +K: Nat, +h: {lt("j", "K")}) -> {lt("8n+Rd.e8(j)", "1n+Rd.e8(K)")}:
  match j K:
    case 0n 0n:
      Nt.clash.ft({lt("8n", "1n")}, h)
    case 1n+(+a) 0n:
      Nt.clash.ft({lt("16n+Rd.e8(a)", "1n")}, h)
    case 0n 1n+(+k):
      {{==}}
    case 1n+(+a) 1n+(+k):
      e8.mono(a, k, h)

def e8.add(a: Nat, +b: Nat) -> {eq("Rd.e8(Nat.add(a, b))", "Nat.add(Rd.e8(a), Rd.e8(b))", "Nat")}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      Equal.cong(Nat, Nat, y => 8n+y, Rd.e8(Nat.add(p, b)), Nat.add(Rd.e8(p), Rd.e8(b)), e8.add(p, b))

def ORK(+K: Nat, +R: Nat, +j: Nat, +h: {lt("j", "K")}, +f: {eq("Bool.or(Nat.is_eq(K, 0n), Nat.is_lt(23n, R))", "True{}", "Bool")}) -> {lt("23n", "R")}:
  match K:
    case 0n:
      Nt.nolt0({lt("23n", "R")}, j, h)
    case 1n+(+k):
      f

# the bytes given back are among those that came from the input
def KLE(c: Bool, +a: Nat, +j: Nat, +K: Nat, +R: Nat, +B: Nat, +ha: {lt("a", "32n")}, +hB: {eq("Nat.add(a, Rd.e8(j))", "B", "Nat")}, +f2: {eq("Nat.add(R, Rd.e8(K))", "B", "Nat")}, +f3: {eq("Bool.or(Nat.is_eq(K, 0n), Nat.is_lt(23n, R))", "True{}", "Bool")}, +e: {eq("Nat.is_lt(j, K)", "c", "Bool")}) -> {F0("Nat.is_lt(j, K)")}:
  match c:
    case False{{}}:
      e
    case True{{}}:
      +h1 = Nt.lt.add2(a, 32n, Rd.e8(j), Rd.e8(j), ha, Nt.le.refl(Rd.e8(j)))
      +h2 = Nt.add.le(24n, 8n+Rd.e8(j), R, Rd.e8(K), ORK(K, R, j, e, f3), e8.mono(j, K, e))
      +h3 = Nt.lt.le2(Nat.add(a, Rd.e8(j)), Nat.add(32n, Rd.e8(j)), Nat.add(R, Rd.e8(K)), h1, h2)
      +h4 = {tr("Bool", "Nat.is_lt(B, B)", "Nat.is_lt(Nat.add(a, Rd.e8(j)), B)", "True{}", cb("y => Nat.is_lt(y, B)", "B", "Nat.add(a, Rd.e8(j))", sym("Nat", "Nat.add(a, Rd.e8(j))", "B", "hB")), tr("Bool", "Nat.is_lt(Nat.add(a, Rd.e8(j)), B)", "Nat.is_lt(Nat.add(a, Rd.e8(j)), Nat.add(R, Rd.e8(K)))", "True{}", cb("y => Nat.is_lt(Nat.add(a, Rd.e8(j)), y)", "B", "Nat.add(R, Rd.e8(K))", sym("Nat", "Nat.add(R, Rd.e8(K))", "B", "f2")), "h3"))}
      Arr.C1.Bool.clash.tf({F0("Nat.is_lt(j, K)")}, {tr("Bool", "True{}", "Nat.is_lt(B, B)", "False{}", sym("Bool", "Nat.is_lt(B, B)", "True{}", "h4"), "Pk.lt.irrefl(B)")})

# R low bits of v, as a word
def MKB(+v: U32, +R: Nat, +Q: Nat, +e: {eq("Nat.add(R, Q)", "32n", "Nat")}) -> {eq(bn("32n", "U32.and(v, Rd.mask(R))"), A(bn("R", "v"), Z("Q")), LB)}:
  +hR = Nt.lt.le2(R, 33n, 33n, Nt.le.rwb(R, Nat.add(R, Q), 32n, e, Nt.le.addr(R, Q)), {{==}})
  +eQ = sub.of(R, Q, 32n, e)
  +mk = {tr(LB, bn("32n", "Rd.mask(R)"), A("RB.ones(R)", Z("Nat.sub(32n, R)")), A("RB.ones(R)", Z("Q")), f"RBeq.ok({bn('32n', 'Rd.mask(R)')}, {A('RB.ones(R)', Z('Nat.sub(32n, R)'))}, MK(R, hR))", cong("Nat", LB, f"y => {A('RB.ones(R)', Z('y'))}", "Nat.sub(32n, R)", "Q", sym("Nat", "Q", "Nat.sub(32n, R)", "eQ")))}
  +lv = RB.bits.len(R, v)
  +lh = RB.bits.len(Q, U32.shrn(v, R))
''')
za = lambda a, b: f"RB.zand({a}, {b})"
vh = bn("Q", "U32.shrn(v, R)"); vl = bn("R", "v")
w("  " + chain(LB, bn("32n", "U32.and(v, Rd.mask(R))"), ("RB.bits.and(32n, v, Rd.mask(R))", za(bn("32n", "v"), bn("32n", "Rd.mask(R)"))),
  (C(f"y => {za(bn('32n', 'v'), 'y')}", bn("32n", "Rd.mask(R)"), A("RB.ones(R)", Z("Q")), "mk"), za(bn("32n", "v"), A("RB.ones(R)", Z("Q")))),
  (C(f"y => {za('y', A('RB.ones(R)', Z('Q')))}", bn("32n", "v"), A(vl, vh), "Fb.sp32(v, R, Q, e)"), za(A(vl, vh), A("RB.ones(R)", Z("Q")))),
  (cong("Nat", LB, f"y => {za(A(vl, vh), A('RB.ones(y)', Z('Q')))}", "R", bl(vl), sym("Nat", bl(vl), "R", "lv")), za(A(vl, vh), A(f"RB.ones({bl(vl)})", Z("Q")))),
  (f"RB.zand.ones({vl}, {vh}, {Z('Q')})", A(vl, za(vh, Z("Q")))),
  (cong("Nat", LB, f"y => {A(vl, za(vh, Z('y')))}", "Q", bl(vh), sym("Nat", bl(vh), "Q", "lh")), A(vl, za(vh, Z(bl(vh))))),
  (C(f"y => {A(vl, 'y')}", za(vh, Z(bl(vh))), Z(bl(vh)), f"RB.zand.zeros({vh})"), A(vl, Z(bl(vh)))),
  (cong("Nat", LB, f"y => {A(vl, Z('y'))}", bl(vh), "Q", "lh"), A(vl, Z("Q")))) + "\n\n")
bv = "U32.and(v, Rd.mask(R))"; bl_, bh = bn("R", bv), bn("Q", f"U32.shrn({bv}, R)")
BH = f"+v: U32, +R: Nat, +Q: Nat, +e: {eq('Nat.add(R, Q)', '32n', 'Nat')}"
mm = tr(LB, A(bl_, bh), bn("32n", bv), A(vl, Z("Q")), sym(LB, bn("32n", bv), A(bl_, bh), f"Fb.sp32({bv}, R, Q, e)"), "MKB(v, R, Q, e)")
ll = tr("Nat", bl(bl_), "R", bl(vl), f"RB.bits.len(R, {bv})", sym("Nat", bl(vl), "R", "RB.bits.len(R, v)"))
w(f'''def MKL({BH}) -> {eq(bl_, vl, LB)}:
  RB.cancel.l({bl_}, {bh}, {vl}, {Z("Q")}, {ll}, {mm})

def MKZ({BH}) -> {eq(f"U32.shrn({bv}, R)", "0", "U32")}:
  +hh = RB.cancel.r({bl_}, {bh}, {vl}, {Z("Q")}, {ll}, {mm})
  +e2 = {tr("Nat", "Nat.add(Q, R)", "Nat.add(R, Q)", "32n", "Nt.add.comm(Q, R)", "e")}
  RB.inj32(U32.shrn({bv}, R), 0, {chain(LB, bn("32n", f"U32.shrn({bv}, R)"), (f"Fb.bits.shr({bv}, R, Q, e2)", A(bh, Z("R"))), (C(f"y => {A('y', Z('R'))}", bh, Z("Q"), "hh"), A(Z("Q"), Z("R"))), ("RB.zeros.add(Q, R)", Z("Nat.add(Q, R)")), (cong("Nat", LB, "y => S.zeros(y)", "Nat.add(Q, R)", "32n", "e2"), Z("32n")), ("<RB.bits0(32n)", bn("32n", "0")))})

''')
a2 = A("A", sb("i", "P0")); PP = "Nat.add(i, P0)"
OUTT = f"Sigma<&2, &2, Nat, P => {sig([eq('U32.to_nat((U32.shln(ip, 2n) - kO(bc) : U32))', 'P', 'Nat'), eq(f'U32.shrn(U32.and(lo, Rd.mask({R_})), {R_})', '0', 'U32'), lt(R_, '32n'), eq(A(bn(R_, f'U32.and(lo, Rd.mask({R_}))'), byt('P')), 'V', LB)])}>"
oc = CD + CST + [("V", CO)] + CW + [(n, t) for n, t in zip(HN[:8] + ["hl0", "h32"], wp("ip", "lo", "hi", "bc", "V"))] + [("rm", lt(f"8n+{dd('I')}", "1n+E")), ("R", "Nat"), ("K", "Nat"), ("i", "Nat"), ("eR", eq(R_, "R", "Nat")), ("eK", eq(K_, "K", "Nat")), ("f1", lt("R", "32n")), ("f2", eq("Nat.add(R, Rd.e8(K))", "B", "Nat")), ("ei", eq("Nat.add(K, i)", "j", "Nat"))]
w(defn("OUT.b", oc, OUTT, f'''  +eP = {chain("Nat", f"Nat.add(K, {PP})", ("<aas(K, i, P0)", "Nat.add(Nat.add(K, i), P0)"), (CN("y => Nat.add(y, P0)", "Nat.add(K, i)", "j", "ei"), "Nat.add(j, P0)"), ("hj", dd("I")))}
  +s2 = SH2({args(CD)}, ip, I, hI, rm)
  +leK = Nt.le.nlt(K, {dd("I")}, Nt.le.rwb(K, Nat.add(K, {PP}), {dd("I")}, eP, Nt.le.addr(K, {PP})))
  +sh = U32.shln(ip, 2n)
  +ub = Arr.BP.U.sub(sh, kO(bc), {tr("Bool", f"Nat.is_lt(U32.to_nat(sh), {K_})", f"Nat.is_lt({dd('I')}, {K_})", "False{}", cb(f"y => Nat.is_lt(y, {K_})", "U32.to_nat(sh)", dd("I"), "s2"), tr("Bool", f"Nat.is_lt({dd('I')}, {K_})", f"Nat.is_lt({dd('I')}, K)", "False{}", cb(f"y => Nat.is_lt({dd('I')}, y)", K_, "K", "eK"), "leK"))})
  +q1 = {chain("Nat", "U32.to_nat((sh - kO(bc) : U32))", ("ub", f"Nat.sub(U32.to_nat(sh), {K_})"), (CN(f"y => Nat.sub(y, {K_})", "U32.to_nat(sh)", dd("I"), "s2"), f"Nat.sub({dd('I')}, {K_})"), (CN(f"y => Nat.sub({dd('I')}, y)", K_, "K", "eK"), f"Nat.sub({dd('I')}, K)"), (f"<sub.of(K, {PP}, {dd('I')}, eP)", PP))}
  +e8ij = {tr("Nat", "Rd.e8(j)", "Rd.e8(Nat.add(K, i))", "Nat.add(Rd.e8(K), Rd.e8(i))", CN("y => Rd.e8(y)", "j", "Nat.add(K, i)", sym("Nat", "Nat.add(K, i)", "j", "ei")), "e8.add(K, i)")}
  +x1 = {chain("Nat", f"Nat.add(Rd.e8(K), Nat.add({bl('A')}, Rd.e8(i)))", (f"<aas(Rd.e8(K), {bl('A')}, Rd.e8(i))", f"Nat.add(Nat.add(Rd.e8(K), {bl('A')}), Rd.e8(i))"), (CN("y => Nat.add(y, Rd.e8(i))", f"Nat.add(Rd.e8(K), {bl('A')})", f"Nat.add({bl('A')}, Rd.e8(K))", f"Nt.add.comm(Rd.e8(K), {bl('A')})"), f"Nat.add(Nat.add({bl('A')}, Rd.e8(K)), Rd.e8(i))"), (f"aas({bl('A')}, Rd.e8(K), Rd.e8(i))", f"Nat.add({bl('A')}, Nat.add(Rd.e8(K), Rd.e8(i)))"), (CN(f"y => Nat.add({bl('A')}, y)", "Nat.add(Rd.e8(K), Rd.e8(i))", "Rd.e8(j)", sym("Nat", "Rd.e8(j)", "Nat.add(Rd.e8(K), Rd.e8(i))", "e8ij")), f"Nat.add({bl('A')}, Rd.e8(j))"), ("hl0", "B"))}
  +x2 = {tr("Nat", "Nat.add(Rd.e8(K), R)", "Nat.add(R, Rd.e8(K))", "B", "Nt.add.comm(Rd.e8(K), R)", "f2")}
  +la = {chain("Nat", bl(a2), (f"RB.app.len(A, {sb('i', 'P0')})", add(bl("A"), bl(sb("i", "P0")))), (CN(f"y => Nat.add({bl('A')}, y)", bl(sb("i", "P0")), "Rd.e8(i)", "seg.len(i, rs, P0)"), f"Nat.add({bl('A')}, Rd.e8(i))"), (f"sub.of(Rd.e8(K), Nat.add({bl('A')}, Rd.e8(i)), B, x1)", "Nat.sub(B, Rd.e8(K))"), ("<sub.of(Rd.e8(K), R, B, x2)", "R"))}
  +leP = Nt.le.trans({PP}, {dd("I")}, E, Nt.le.rwb({PP}, Nat.add(K, {PP}), {dd("I")}, eP, Nt.le.addl(K, {PP})), Nt.lt.k(8n, {dd("I")}, 1n+E, rm))
  +eV = {chain(LB, A(a2, byt(PP)), (asc("A", sb("i", "P0"), byt(PP)), A("A", A(sb("i", "P0"), byt(PP)))), (C(f"y => {A('A', 'y')}", A(sb("i", "P0"), byt(PP)), byt("P0"), sym(LB, byt("P0"), A(sb("i", "P0"), byt(PP)), "byt.k(i, rs, E, P0, leP)")), A("A", byt("P0"))), ("hA", "V"))}
  +e32 = Rd.add.sub(R, 32n, Nt.lt.succ(R, 32n, f1))
  +e32a = {tr("Nat", add(bl(a2), "Nat.sub(32n, R)"), "Nat.add(R, Nat.sub(32n, R))", "32n", CN("y => Nat.add(y, Nat.sub(32n, R))", bl(a2), "R", "la"), "e32")}
  +hXa = {tr("Bool", f"Nat.is_lt({bl('X')}, {bl(a2)})", f"Nat.is_lt(B, {bl(a2)})", "False{}", cb(f"y => Nat.is_lt(y, {bl(a2)})", bl("X"), "B", "hX"), tr("Bool", f"Nat.is_lt(B, {bl(a2)})", "Nat.is_lt(B, R)", "False{}", cb("y => Nat.is_lt(B, y)", bl(a2), "R", "la"), "Nt.le.nlt(R, B, Nt.le.rwb(R, Nat.add(R, Rd.e8(K)), B, f2, Nt.le.addr(R, Rd.e8(K))))"))}
  +lk0 = LK.a(rs, E, ip, lo, hi, bc, {a2}, {byt(PP)}, Nat.sub(32n, R), e32a, I, B, z, P0, j, X, A, h64, PX({a2}, X, {byt(dd("I"))}, {byt(PP)}, hXa, {tr(LB, A("X", byt(dd("I"))), "V", A(a2, byt(PP)), "hV", sym(LB, A(a2, byt(PP)), "V", "eV"))}))
  +lk = {tr(LB, bn("R", "lo"), bn(bl(a2), "lo"), a2, cong("Nat", LB, "y => S.bitsn(y, lo)", "R", bl(a2), sym("Nat", bl(a2), "R", "la")), "lk0")}
  +qz = {tr("U32", f"U32.shrn(U32.and(lo, Rd.mask({R_})), {R_})", "U32.shrn(U32.and(lo, Rd.mask(R)), R)", "0", cong("Nat", "U32", "y => U32.shrn(U32.and(lo, Rd.mask(y)), y)", R_, "R", "eR"), "MKZ(lo, R, Nat.sub(32n, R), e32)")}
  +qv = {chain(LB, A(bn(R_, f"U32.and(lo, Rd.mask({R_}))"), byt(PP)), (cong("Nat", LB, f"y => {A(bn('y', 'U32.and(lo, Rd.mask(y))'), byt(PP))}", R_, "R", "eR"), A(bn("R", "U32.and(lo, Rd.mask(R))"), byt(PP))), (C(f"y => {A('y', byt(PP))}", bn("R", "U32.and(lo, Rd.mask(R))"), bn("R", "lo"), "MKL(lo, R, Nat.sub(32n, R), e32)"), A(bn("R", "lo"), byt(PP))), (C(f"y => {A('y', byt(PP))}", bn("R", "lo"), a2, "lk"), A(a2, byt(PP))), ("eV", "V"))}
  ({PP}, {tup(["q1", "qz", f"Nt.lt.rw({R_}, R, 32n, eR, f1)", "qv"])})'''))
def in7(v, i):
    s = " " * i
    L = f'''+leB = Nt.le.rwb(B, Nat.add(B, z), 64n, hz, Nt.le.addr(B, z))
+rm = ROOM(rs, E, {dd("I")}, B, X, V, hX, leB, hV, hR)
+pr = {tr("Bool", PRD("bc"), PRD("U32.from_nat(B)"), "True{}", cong("U32", "Bool", "y => " + PRD("y"), "bc", "U32.from_nat(B)", sym("U32", "U32.from_nat(B)", "bc", "Nt.hfl(bc, B, hB)")), "KO(B, leB)")}
+p2 = Arr.BP.and.r({g1}, Bool.and({g2}, {g3}), pr)
+f2 = Pk.eq.true({add(R_, f"Rd.e8({K_})")}, B, Arr.BP.and.l({g2}, {g3}, p2))
+kl = KLE(Nat.is_lt(j, {K_}), {bl("A")}, j, {K_}, {R_}, B, h32, hl0, f2, Arr.BP.and.r({g2}, {g3}, p2), {{==}})
OUT.b({args(oc[:-9])}, rm, {R_}, {K_}, Nat.sub(j, {K_}), {{==}}, {{==}}, Arr.BP.and.l({g1}, Bool.and({g2}, {g3}), pr), f2, DM.add_sub({K_}, j, kl))'''
    return "".join(s + l + "\n" for l in L.split("\n"))
w(defn("OUT", CD + CST + [("V", CO), ("hR", F0(f"Nat.is_lt({bl('V')}, 128n)")), ("!h", WF("ip", "lo", "hi", "bc", "V"))], OUTT, openw("h", in7, 2).replace("(+hl, +h32)", "(+hl0, +h32)").rstrip("\n"), "Exported: the plain reader fl_out makes views what the loop's did"))
