# ================ a copy
s1 = "Nat.add(257n, U32.to_nat(lc))"; k1 = "U32.to_nat(D.len_extra(lc))"; s2 = "U32.to_nat(dc)"; k2 = "U32.to_nat(D.dist_extra(dc))"
b1 = f"S.hbits(l1, {s1})"; x1 = f"S.bitsn({k1}, lx)"; b2 = f"S.hbits(l2, {s2})"; x2 = f"S.bitsn({k2}, dx)"
ENC = ap(b1, ap(x1, ap(b2, x2)))
LEN = "(D.len_base(lc) + lx : U32)"; DIS = "(D.dist_base(dc) + dx : U32)"
Lc = "St.tlen(lc, lx)"; Dc = "St.tdist(dc, dx)"
REP = f"St.rep({Lc}, {Dc}, os)"
KXC = [("lc", U), ("lx", U), ("dc", U), ("dx", U), ("hw", isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)")), ("hx", isT("Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)))")), ("hm", isT(f"U32.is_le(({DIS} + mfl : U32), pos)"))]
C = Kind("CT", KXC, ENC, (REP, f"(pos + {LEN} : U32)"), None)
TKX_ = [f"Nat.is_lt(U32.to_nat(lc), 29n)", f"Nat.is_lt(U32.to_nat(dc), 30n)", f"Nat.is_lt(U32.to_nat(lx), S.p2({k1}))", f"Nat.is_lt(U32.to_nat(dx), S.p2({k2}))", f"Hb.live(l1, {s1})", f"Hb.live(l2, {s2})", f"Bool.not(Nat.is_lt({ln('os')}, {Dc}))"]
CCT = [("l1", LN), ("l2", LN), ("lc", U), ("lx", U), ("dc", U), ("dx", U), ("os", LU), ("hw", isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)"))]
cct = args(CCT)
w("# A copy\n# ------\n")
for i in range(7):
    w(f"def CW{i}({params(CCT)}) -> {isT(TKX_[i])}:\n  {prj(TKX_, i, 'hw')}\n\n")
W_ = [f"CW{i}({cct})" for i in range(7)]
def ranged(name, NN, goal):
    w(f"def {name}.go(+x: Nat, +c: U32, +e: {eq('U32.to_nat(c)', 'x', N)}, +h: {lt('x', f'{NN}n')}) -> {isT(goal('c'))}:\n  match x:\n")
    for k in range(NN):
        w(f"    case {k}n:\n      {tr(BO, goal('c'), goal(str(k)), 'True{}', cong(U, BO, 'z => ' + goal('z'), 'c', str(k), f'Nt.uinj(c, {k}, Equal.trans(Nat, U32.to_nat(c), {k}n, U32.to_nat({k}), e, {{==}}))'), '{==}')}\n")
    w(f"    case {NN}n+(+y):\n      Nt.nolt0({isT(goal('c'))}, y, h)\n\n")
ranged("dpos", 30, lambda c: f"Nat.is_lt(0n, U32.to_nat(D.dist_base({c})))")
UP = "Arr.C4.Nat.up(32n, 1n)"
lb = "U32.to_nat(D.len_base(lc))"; db = "U32.to_nat(D.dist_base(dc))"
BC_ = [("e", N), ("h2e", lt("2n+e", "32n"))]
hb2t = lt(f"15n+{ln(REP)}", BD)
EC_ = CCT + BC_ + [("hb2", hb2t)]
ec_ = args(EC_)
RLC = "D.rich(False{}, (lc + 257 : U32))"
RLG = [f"Nat.is_eq(U32.to_nat((lc + 257 : U32)), {s1})", f"Bool.not(U32.is_lt({RLC}, 256))", f"Bool.not(U32.is_eq({RLC}, 256))", f"U32.is_eq(U32.and(U32.shrn({RLC}, 9n), 7), D.len_extra(lc))", f"U32.is_eq(U32.and({RLC}, 511), D.len_base(lc))"]
RDC = "D.rich(True{}, dc)"
RDG = [f"U32.is_eq(U32.shrn({RDC}, 16n), D.dist_extra(dc))", f"U32.is_eq(U32.and({RDC}, 65535), D.dist_base(dc))"]
w(f'''def TLP({params(CCT)}) -> {lt("0n", Lc)}:
  Hb.pos.add({lb}, U32.to_nat(lx), Arr.BP.and.r(Nat.is_lt({k1}, 6n), Nat.is_lt(0n, {lb}), Hb.lcok(lc, {W_[0]})))

def TDP({params(CCT)}) -> {lt("0n", Dc)}:
  Hb.pos.add({db}, U32.to_nat(dx), dpos.go(U32.to_nat(dc), dc, {{==}}, {W_[1]}))

def K1L({params(CCT)}) -> {lt(k1, "6n")}:
  Arr.BP.and.l(Nat.is_lt({k1}, 6n), Nat.is_lt(0n, {lb}), Hb.lcok(lc, {W_[0]}))

def K2L({params(CCT)}) -> {lt(k2, "14n")}:
  Hb.dcok(dc, {W_[1]})

def HDL({params(CCT)}) -> {isF(f"Nat.is_lt({ln('os')}, {Dc})")}:
  Tb.not.t(Nat.is_lt({ln('os')}, {Dc}), {W_[6]})

def HOL({params(EC_)}) -> {lt(f"15n+Nat.add({Lc}, {ln('os')})", BD)}:
  {chain(BO, f"Nat.is_lt(15n+Nat.add({Lc}, {ln('os')}), {BD})", ("<" + cong(N, BO, f"z => Nat.is_lt(15n+z, {BD})", ln(REP), f"Nat.add({Lc}, {ln('os')})", f"Hb.rep.len({Lc}, {Dc}, os)"), f"Nat.is_lt(15n+{ln(REP)}, {BD})"), ("hb2", "True{}"))}

def HOU({params(EC_)}) -> {lt(f"Nat.add({Lc}, {ln('os')})", UP)}:
  Arr.BP.lt.trans(Nat.add({Lc}, {ln('os')}), {BD}, {UP}, Nt.lt.k(15n, Nat.add({Lc}, {ln('os')}), {BD}, HOL({ec_})), Lk.Bd.lt(e, h2e))

def HOM({params(EC_)}, +M: Nat, +hM: {lt(BD, "M")}) -> {lt(f"Nat.add(Nat.add({lb}, U32.to_nat(lx)), {ln('os')})", "M")}:
  Arr.BP.lt.trans(Nat.add({Lc}, {ln('os')}), {BD}, M, Nt.lt.k(15n, Nat.add({Lc}, {ln('os')}), {BD}, HOL({ec_})), hM)

def HOS({params(EC_)}) -> {lt(f"15n+{ln('os')}", BD)}:
  Nt.lt.le2(15n+{ln('os')}, 15n+Nat.add({Lc}, {ln('os')}), {BD}, LTA({Lc}, {ln('os')}, TLP({cct})), Nt.lt.succ(15n+Nat.add({Lc}, {ln('os')}), {BD}, HOL({ec_})))

def ELN({params(EC_)}) -> {eq(f"U32.to_nat({LEN})", Lc, N)}:
  Arr.BP.U.add(D.len_base(lc), lx, Arr.V.Lt.mono(Nat.add({lb}, U32.to_nat(lx)), {ln('os')}, {UP}, HOM({ec_}, {UP}, Lk.Bd.lt(e, h2e))))

def EDS({params(EC_)}) -> {eq(f"U32.to_nat({DIS})", Dc, N)}:
  Arr.BP.U.add(D.dist_base(dc), dx, Arr.BP.le.lt.trans(Nat.add({db}, U32.to_nat(dx)), {ln('os')}, {UP}, HDL({cct}), Arr.BP.lt.trans({ln('os')}, {BD}, {UP}, Nt.lt.k(15n, {ln('os')}, {BD}, HOS({ec_})), Lk.Bd.lt(e, h2e))))

# the position after it
def ATC({params(EC_)}, +pos: U32, +hP: {eq("U32.to_nat(pos)", ln("os"), N)}) -> {eq(f"U32.to_nat((pos + {LEN} : U32))", ln(REP), N)}:
  +e0 : {eq(f"Nat.add(U32.to_nat(pos), U32.to_nat({LEN}))", f"Nat.add({Lc}, {ln('os')})", N)} = {chain(N, f"Nat.add(U32.to_nat(pos), U32.to_nat({LEN}))", (cong(N, N, f"z => Nat.add(z, U32.to_nat({LEN}))", "U32.to_nat(pos)", ln("os"), "hP"), f"Nat.add({ln('os')}, U32.to_nat({LEN}))"), (cong(N, N, f"z => Nat.add({ln('os')}, z)", f"U32.to_nat({LEN})", Lc, f"ELN({ec_})"), f"Nat.add({ln('os')}, {Lc})"), (f"Nt.add.comm({ln('os')}, {Lc})", f"Nat.add({Lc}, {ln('os')})"))}
  {chain(N, f"U32.to_nat((pos + {LEN} : U32))", (f"Arr.BP.U.add(pos, {LEN}, Nt.lt.rw(Nat.add(U32.to_nat(pos), U32.to_nat({LEN})), Nat.add({Lc}, {ln('os')}), {UP}, e0, HOU({ec_})))", f"Nat.add(U32.to_nat(pos), U32.to_nat({LEN}))"), ("e0", f"Nat.add({Lc}, {ln('os')})"), (f"<Hb.rep.len({Lc}, {Dc}, os)", ln(REP)))}

''')
# LTA before HOS
i_ = next(i for i, s in enumerate(o) if "def HOS" in s)
o[i_] = o[i_].replace("def HOS", f'''def LTA(+a: Nat, +b: Nat, +h: {lt("0n", "a")}) -> {lt("15n+b", "15n+Nat.add(a, b)")}:
  Nt.add.le.l(1n, a, b, h)

def HOS''', 1)
w(f'''# a payload not below 256 has bits from 8 on
def NE8(c: Bool, +R: U32, +h: {isF("U32.is_lt(R, 256)")}, +hc: {eq("U32.is_eq(U32.shrn(R, 8n), 0)", "c", BO)}) -> {isF("U32.is_eq(U32.shrn(R, 8n), 0)")}:
  match c:
    case False{{}}:
      hc
    case True{{}}:
      Nt.clash.ft({isF("U32.is_eq(U32.shrn(R, 8n), 0)")}, {tr(BO, "False{}", "U32.is_lt(R, 256)", "True{}", sym(BO, "U32.is_lt(R, 256)", "False{}", "h"), "Fs.ULT(R, 8n, 256, {==}, {==}, Tb.ueq(U32.shrn(R, 8n), 0, hc))")})

''')
# views along an equality
w(f'''def UPL(+x: Nat, +m: Nat, +hm: {lt("5n", "m")}, +h: {lt("x", "32n")}) -> {lt("x", "Arr.C4.Nat.up(m, 1n)")}:
  Arr.BP.lt.trans(x, Arr.AR.P2(5n), Arr.C4.Nat.up(m, 1n), h, Nt.p2up(5n, m, hm))

def WFE({params(VC)}, +V: {LB}, +W: {LB}, q: {eq("V", "W", LB)}, h: {WF("v", "V")}) -> {WF("v", "W")}:
  %q : {WF("v", "_")}
  h

# the bits after the first T of a ++ x are x
def XBT(+T: Nat, +X: Nat, +lo: U32, +c: {LB}, +x: {LB}, +hc: {eq(bl("c"), "T", N)}, +hx: {eq(bl("x"), "X", N)}, +h: {eq(f"S.bitsn({bl(ap('c', 'x'))}, lo)", ap("c", "x"), LB)}) -> {eq("S.bitsn(X, U32.shrn(lo, T))", "x", LB)}:
  RB.cancel.r(S.bitsn(T, lo), S.bitsn(X, U32.shrn(lo, T)), c, x, {tr(N, bl("S.bitsn(T, lo)"), "T", bl("c"), "RB.bits.len(T, lo)", sym(N, bl("c"), "T", "hc"))},
    {chain(LB, ap("S.bitsn(T, lo)", "S.bitsn(X, U32.shrn(lo, T))"), ("<RB.split(T, X, lo)", "S.bitsn(Nat.add(T, X), lo)"),
      (cong(N, LB, "z => S.bitsn(z, lo)", "Nat.add(T, X)", bl(ap("c", "x")), chain(N, "Nat.add(T, X)", ("<" + cong(N, N, "z => Nat.add(z, X)", bl("c"), "T", "hc"), f"Nat.add({bl('c')}, X)"), ("<" + cong(N, N, f"z => Nat.add({bl('c')}, z)", bl("x"), "X", "hx"), f"Nat.add({bl('c')}, {bl('x')})"), ("<RB.app.len(c, x)", bl(ap("c", "x"))))), f"S.bitsn({bl(ap('c', 'x'))}, lo)"), ("h", ap("c", "x")))})

''')
# code and extra bits
LU_ = "Arr.AR.A.at(dl, Lt, s)"; kk = "U32.to_nat(k)"
xb = f"S.bitsn({kk}, xv)"
EX = TSC + VC + [("k", U), ("xv", U), ("V", LB), ("hk", lt(kk, "17n")), ("hx", lt("U32.to_nat(xv)", f"S.p2({kk})")), ("hT", lt(f"Nat.add({nth}, {kk})", "32n")), ("h32", F32("v"))]
la = chain(N, bl(ap(hb_, xb)), (f"RB.app.len({hb_}, {xb})", f"Nat.add({bl(hb_)}, {bl(xb)})"), (cong(N, N, f"z => Nat.add(z, {bl(xb)})", bl(hb_), nth, "Fs.BHL(l, s)"), f"Nat.add({nth}, {bl(xb)})"), (cong(N, N, f"z => Nat.add({nth}, z)", bl(xb), kk, f"RB.bits.len({kk}, xv)"), f"Nat.add({nth}, {kk})"))
w(f'''def EXL({params(EX[:-1])}) -> {eq(bl(ap(hb_, xb)), f"Nat.add({nth}, {kk})", N)}:
  {la}

# the extra bits' value
def EXV({params(EX)}, h: {WF("v", ap(ap(hb_, xb), "V"))}) -> {eq(f"U32.and(U32.shrn(wlo(v), U32.to_nat({LU_})), Rd.mask({kk}))", "xv", U)}:
  +q : {eq(f"S.bitsn({bl(ap(hb_, xb))}, wlo(v))", ap(hb_, xb), LB)} = LKW(rs, E, v, {ap(hb_, xb)}, V, Nt.lt.rw({bl(ap(hb_, xb))}, Nat.add({nth}, {kk}), 32n, EXL({args(EX[:-1])}), hT), h32, h)
  Fs.BITV({kk}, U32.shrn(wlo(v), U32.to_nat({LU_})), xv, hk, hx, {tr(LB, f"S.bitsn({kk}, U32.shrn(wlo(v), U32.to_nat({LU_})))", f"S.bitsn({kk}, U32.shrn(wlo(v), {nth}))", xb, cong(N, LB, f"z => S.bitsn({kk}, U32.shrn(wlo(v), z))", f"U32.to_nat({LU_})", nth, call("Fs.LUV", TSC)), f"XBT({nth}, {kk}, wlo(v), {hb_}, {xb}, Fs.BHL(l, s), RB.bits.len({kk}, xv), q)")})

# both taken
def EXT({params(EX)}, +hR: {R128("V")}, h: {WF("v", ap(ap(hb_, xb), "V"))}) -> {WF(tkw("v", f"({LU_} + k : U32)"), "V")}:
  +a = {call("Fs.LUV", TSC)}
  +b : {eq(f"Nat.add(U32.to_nat({LU_}), {kk})", f"Nat.add({nth}, {kk})", N)} = {cong(N, N, f"z => Nat.add(z, {kk})", f"U32.to_nat({LU_})", nth, "a")}
  +t : {eq(f"U32.to_nat(({LU_} + k : U32))", f"Nat.add({nth}, {kk})", N)} = {tr(N, f"U32.to_nat(({LU_} + k : U32))", f"Nat.add(U32.to_nat({LU_}), {kk})", f"Nat.add({nth}, {kk})", f"Arr.BP.U.add({LU_}, k, UPL(Nat.add(U32.to_nat({LU_}), {kk}), 32n, {{==}}, Nt.lt.rw(Nat.add(U32.to_nat({LU_}), {kk}), Nat.add({nth}, {kk}), 32n, b, hT)))", "b")}
  TKW(rs, E, v, ({LU_} + k : U32), Nat.add({nth}, {kk}), {ap(hb_, xb)}, V, t, hT, EXL({args(EX[:-1])}), h32, hR, h)

''')
exec(open("gen_floop6.py").read()) if __import__("os").path.exists("gen_floop6.py") else None
