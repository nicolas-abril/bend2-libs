# Part of gen_lloop.py (exec'd by gen_lloop2.py), not a generator on its own:
# python3 -I gen_lloop.py lloop.bend, from this directory.
# what the cases give: base - 1, the largest extra, and their sum are below 2^15
TN = lambda x: f"U32.to_nat({x})"
B_, M_ = bb_("dc"), mm_("dc")
P15 = "Q"
base = "U32.to_nat(D.dist_base(dc))"
hdc = f"DLE.go({s2}, dc, {{==}}, {W_[1]})"
hz = lambda i, x: f"HZP({x}, 15n, Q, hQ, Tb.ueq(U32.shrn({x}, 15n), 0, {prj(DCL('dc'), i, 'hd')}))"
w(f'''def HZP(+x: U32, +k: Nat, +Q: Nat, +hQ: {eq("S.p2(k)", "Q", N)}, +h: {eq("U32.shrn(x, k)", "0", U)}) -> {lt("U32.to_nat(x)", "Q")}:
  %hQ : {lt("U32.to_nat(x)", "_")}
  Fs.HZ(x, k, h)

def ADP(+k: Nat, +Q: Nat, +hQ: {eq("S.p2(k)", "Q", N)}, +a: U32, +b: U32, +hk: {lt("1n+k", "32n")}, +ha: {lt("U32.to_nat(a)", "Q")}, +hb: {lt("U32.to_nat(b)", "Q")}) -> {eq("U32.to_nat((a + b : U32))", "Nat.add(U32.to_nat(a), U32.to_nat(b))", N)}:
  +h = Nt.addlt(U32.to_nat(a), U32.to_nat(b), Q, Nt.lt.le1(U32.to_nat(a), Q, ha), hb)
  +q = {tr(N, "Q", "S.p2(k)", "Arr.AR.P2(k)", sym(N, "S.p2(k)", "Q", "hQ"), "B.p2.P2(k)")}
  +h2 : {lt("Nat.add(U32.to_nat(a), U32.to_nat(b))", "Nat.double(Arr.AR.P2(k))")} = {tr(BO, "Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.double(Arr.AR.P2(k)))", "Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.double(Q))", "True{}", cong(N, BO, "z => Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.double(z))", "Arr.AR.P2(k)", "Q", sym(N, "Q", "Arr.AR.P2(k)", "q")), "h")}
  Arr.BP.U.add(a, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(1n+k), Arr.C4.Nat.up(32n, 1n), Nt.dbl.p2(k, Nat.add(U32.to_nat(a), U32.to_nat(b)), h2), Nt.p2up(1n+k, 32n, hk)))

# the extra bits are at most the mask
def XLE(+k: Nat, +x: Nat, +hk: {lt("k", "32n")}, +h: {lt("x", "S.p2(k)")}) -> {lt("x", "1n+U32.to_nat((U32.shln(1, k) - 1 : U32))")}:
  +p = Fs.KP(k, U32.shln(1, k), hk, {{==}})
  +p0 = Nt.lelt(0n, x, S.p2(k), {{==}}, h)
  +e1 = {chain(N, "U32.to_nat(U32.shln(1, k))", ("p", "S.p2(k)"), ("Hb.pos.p(S.p2(k), p0)", "1n+RB.npred(S.p2(k))"))}
  %{chain(N, "S.p2(k)", ("Hb.pos.p(S.p2(k), p0)", "1n+RB.npred(S.p2(k))"), ("<" + cong(N, N, "z => 1n+z", "U32.to_nat((U32.shln(1, k) - 1 : U32))", "RB.npred(S.p2(k))", "Lk.dec.ok(U32.shln(1, k), RB.npred(S.p2(k)), e1)"), "1n+U32.to_nat((U32.shln(1, k) - 1 : U32))"))} : {{Nat.is_lt(x, _) == True{{}} : Bool}}
  h

def DLE(+Q: Nat, +hQ: {eq('S.p2(15n)', 'Q', N)}, {params(CCT)}) -> {lt(Dc, f"1n+{P15}")}:
  +hd = {hdc}
  +hb = {hz(0, B_)}
  +hm = {hz(1, M_)}
  +hs = {hz(2, f"({B_} + {M_} : U32)")}
  +bp = Hb.pos.p({base}, Fl.dpos.go({s2}, dc, {{==}}, {W_[1]}))
  +b1 : {eq(base, f"1n+{TN(B_)}", N)} = {chain(N, base, ("bp", f"1n+RB.npred({base})"), ("<" + cong(N, N, "z => 1n+z", TN(B_), f"RB.npred({base})", f"Lk.dec.ok(D.dist_base(dc), RB.npred({base}), bp)"), f"1n+{TN(B_)}"))}
  +x1 = XLE({k2}, U32.to_nat(dx), Arr.BP.lt.trans({k2}, 14n, 32n, K2L({cct}), {{==}}), {W_[3]})
  +s1 : {lt(f"Nat.add({TN(B_)}, U32.to_nat(dx))", P15)} = Nt.lelt(Nat.add({TN(B_)}, U32.to_nat(dx)), Nat.add({TN(B_)}, {TN(M_)}), {P15}, Nt.add.le.r({TN(B_)}, U32.to_nat(dx), {TN(M_)}, x1), Nt.lt.rw(Nat.add({TN(B_)}, {TN(M_)}), {TN(f"({B_} + {M_} : U32)")}, {P15}, {sym(N, TN(f"({B_} + {M_} : U32)"), f"Nat.add({TN(B_)}, {TN(M_)})", f"ADP(15n, Q, hQ, {B_}, {M_}, {{==}}, hb, hm)")}, hs))
  Nt.lt.rw({Dc}, 1n+Nat.add({TN(B_)}, U32.to_nat(dx)), 1n+{P15}, {cong(N, N, "z => Nat.add(z, U32.to_nat(dx))", base, f"1n+{TN(B_)}", "b1")}, s1)

''')
ODC = lambda D, n: f"Bool.or(Nat.is_lt({D}, {n}), Bool.not(R.od({n})))"
w(f'''# so a copy starts at an even end when it reaches the first lane
def ODD.c(c: Bool, +k: Nat, +Q: Nat, +hQ: {eq("S.p2(1n+k)", "Q", N)}, +D: Nat, +n: Nat, +hD: {isF("Nat.is_lt(n, D)")}, +hDQ: {lt("D", "1n+Q")}, +hB: {isF("Nat.is_lt(n, Q)")}, +hc: {eq("Nat.is_lt(D, n)", "c", BO)}) -> {isT(ODC("D", "n"))}:
  match c:
    case True{{}}:
      {cong(BO, BO, "z => Bool.or(z, Bool.not(R.od(n)))", "Nat.is_lt(D, n)", "True{}", "hc")}
    case False{{}}:
      +e1 = Nt.antisym(n, D, hD, hc)
      +e2 = Nt.antisym(n, Q, hB, Nt.le.nlt(n, Q, Nt.le.rw(n, D, Q, e1, hDQ)))
      +o = {chain(BO, "R.od(n)", (cong(N, BO, "z => R.od(z)", "n", "Arr.AR.P2(1n+k)", chain(N, "n", ("e2", "Q"), ("<hQ", "S.p2(1n+k)"), ("B.p2.P2(1n+k)", "Arr.AR.P2(1n+k)"))), "R.od(Arr.AR.P2(1n+k))"), ("R.od.d0(Arr.AR.P2(k))", "False{}"))}
      {chain(BO, ODC("D", "n"), (cong(BO, BO, "z => Bool.or(z, Bool.not(R.od(n)))", "Nat.is_lt(D, n)", "False{}", "hc"), "Bool.not(R.od(n))"), (cong(BO, BO, "z => Bool.not(z)", "R.od(n)", "False{}", "o"), "True{}"))}

def HOL1({params(EC_)}) -> {lt(f"15n+Nat.add({Lc_}, {ln('os')})", BD)}:
  %Hb.rep.len({Lc_}, {Dc}, os) : {lt("15n+_", BD)}
  hb2

''')
HLc = f"Hb.pos.p({Lc_}, TLP({cct}))"
w(f'''def HOP1({params(EC_)}) -> {lt(f"15n+Nat.add(1n+{l_}, {ln('os')})", BD)}:
  %{HLc} : {lt(f"15n+Nat.add(_, {ln('os')})", BD)}
  HOL1({args(EC_)})

''')
ctxC = ALL + C.C + C.hf; aC = args(ctxC)
COPYC = (f"CPK(Tw, e, {cpt}, os, {Lc_}, {Dc}, {l_}, {HLc}, HDL({cct}), Lc.COPY(Tw, e, he, h2e, G, os, pos, {LEN}, {DIS}, {l_}, {Dc}, hP, "
  f"{tr(N, f'U32.to_nat({LEN})', Lc_, f'1n+{l_}', f'ELN({ecw})', HLc)}, EDS({ecw}), TDP({cct}), HDL({cct}), ODD.c(Nat.is_lt({Dc}, {ln('os')}), 14n, Q, hQ, {Dc}, {ln('os')}, HDL({cct}), DLE(Q, hQ, {cct}), hB, {{==}}), {okl('G','os','hG')}, {okr('G','os','hG')}, "
  f"Nt.lt.k(8n, 8n+Nat.add({l_}, {ln('os')}), {BD}, HOP1({args(EC_)}))))")
R3 = ap(x2, "V2"); R2 = ap(b2, R3); R1 = ap(x1, R2)
C.hR1 = "CRE(l1, l2, lc, lx, dc, dx, V2, hR2)"
# ---- the distance code by the plain step
DST0 = lambda r: f"Ln.dist_sym(D.huf_rdec({BR(r)}, {HF2}, True{{}}), {HF1}, {GA('G')}, cap, pos, {LEN}, last)"
DST = lambda r: toFl(DST0(r))
DS_ = lambda h: f"Ln.dist_sym({h}, {HF1}, {GA('G')}, cap, pos, {LEN}, last)"
r3 = f"Hb.rk(rs, 15n, S.nth(l2, {s2}), r)"; r4 = f"Hb.rk(rs, {k2}, {k2}, {r3})"
SV2 = f"Hb.SV(l2, {s2})"; RS2 = f"D.rich(True{{}}, {SV2})"
DF = lambda br, b: f"Ln.dist_fin({br}, {HF1}, {HF2}, {GA('G')}, cap, pos, {LEN}, {b}, last)"
CDo = lambda a: f"D.Cd{{D.Inf{{{BR(r4)}, {a}, cap, (pos + {LEN} : U32), last}}, {HS}, False{{}}}}"
sya = f"dl2, Lt2, l2, nU2, Q, hQ, ht2, {RDA}, r, hi, {s2}, {W_[5]}, {R3}, CR3(l2, dc, dx, V2, hR2), hv"
bta = f"{RDA}, {r3}, syi, {k2}, Arr.BP.lt.trans({k2}, 14n, 17n, K2L({cct}), {{==}}), dx, {W_[3]}, V2, hR2, syv"
HD2 = f"D.Hd{{{BR(r3)}, {HF2}, {RS2}}}"
dst = [(cong("D.Hd", CDT, "z => " + DS_("z"), f"D.huf_rdec({BR('r')}, {HF2}, True{{}})", HD2, f"Hb.RSY.eq({sya}, True{{}})"), DS_(HD2)),
  ("{==}", DF(f"D.br_bits(U32.to_nat(U32.shrn({RS2}, 16n)), {BR(r3)})", f"U32.and({RS2}, 65535)")),
  (cong(U, CDT, "z => " + DF(f"D.br_bits(U32.to_nat(U32.shrn(z, 16n)), {BR(r3)})", "U32.and(z, 65535)"), RS2, RDC, "er"), DF(f"D.br_bits(U32.to_nat(U32.shrn({RDC}, 16n)), {BR(r3)})", f"U32.and({RDC}, 65535)")),
  (cong(U, CDT, "z => " + DF(f"D.br_bits(U32.to_nat(z), {BR(r3)})", f"U32.and({RDC}, 65535)"), f"U32.shrn({RDC}, 16n)", "D.dist_extra(dc)", f"RDX({cct})"), DF(f"D.br_bits({k2}, {BR(r3)})", f"U32.and({RDC}, 65535)")),
  (cong(U, CDT, "z => " + DF(f"D.br_bits({k2}, {BR(r3)})", "z"), f"U32.and({RDC}, 65535)", "D.dist_base(dc)", f"RDB({cct})"), DF(f"D.br_bits({k2}, {BR(r3)})", "D.dist_base(dc)")),
  (cong("D.Br & U32", CDT, "z => " + DF("z", "D.dist_base(dc)"), f"D.br_bits({k2}, {BR(r3)})", f"({BR(r4)}, dx)", f"Hb.BT.eq({bta})"), DF(f"({BR(r4)}, dx)", "D.dist_base(dc)")),
  ("{==}", f"Ln.sl_copied({cpt}, {BR(r4)}, {HF1}, {HF2}, cap, (pos + {LEN} : U32), last)"),
  (cong("F.Cf", CDT, "z => " + f"Ln.sl_copied(z, {BR(r4)}, {HF1}, {HF2}, cap, (pos + {LEN} : U32), last)", cpt, f"F.Cf{{{GA('G2')}}}", "q1"), CDo(GA("G2")))]
w(f'''def CT.Gp({params(ctxC + RTY("r", R2))}, h: {RSt(cpt, REP)}) -> {C.G(DST("r"))}:
  match h:
    case (+G2, +r1):
      match r1:
        case (+q1, +hG2):
          +syi = Hb.SY.i({sya})
          +syv = Hb.SY.v({sya})
          +er = {cong(U, U, "z => D.rich(True{}, z)", SV2, "dc", f"Nt.uinj({SV2}, dc, Fs.SVN({SCa(2, s2, W_[5])}))")}
          (LA{{{r4}, G2}}, (f, ({lift(DST0("r"), CDo(GA("G2")), chain(CDT, DST0("r"), *dst))}, (hf, (hG2, (Hb.BT.i({bta}), Hb.BT.v({bta})))))))

def CT.G({params(ctxC + RTY("r", R2))}) -> {C.G(DST("r"))}:
  CT.Gp({args(ctxC + RTY("r", R2))}, {COPYC})

''')
# ---- the length code by the plain step, down to the distance's
hb4 = W_[4]
hvl = f"Equal.trans({LB}, Hb.rview(rs, E, r), {C.V}, {ap(b1, R1)}, hv0, CA1(l1, l2, lc, lx, dc, dx, V2))"
hR1r = geapp(x1, R2, "CR2(l2, dc, dx, V2, hR2)")
syaC, r1C, stC = symst(s1, hb4, R1, hR1r, RLC)
erC = lambda rl: cong(U, U, "z => D.rich(False{}, z)", f"Hb.SV(l1, {s1})", "(lc + 257 : U32)", f"Nt.uinj(Hb.SV(l1, {s1}), (lc + 257 : U32), {tr(N, f'U32.to_nat(Hb.SV(l1, {s1}))', s1, 'U32.to_nat((lc + 257 : U32))', f'Fs.SVN({SCa(1, s1, hb4)})', sym(N, 'U32.to_nat((lc + 257 : U32))', s1, f'Pk.eq.true(U32.to_nat((lc + 257 : U32)), {s1}, {prj(RLG, 0, rl)})'))})")
r2C = f"Hb.rk(rs, {k1}, {k1}, {r1C})"
btc = f"{RDA}, {r1C}, syi, {k1}, Arr.BP.lt.trans({k1}, 6n, 17n, K1L({cct}), {{==}}), lx, {W_[2]}, {R2}, CR2(l2, dc, dx, V2, hR2), syv"
LFN = lambda br, b: f"Ln.len_fin({br}, {HF1}, {HF2}, {GA('G')}, cap, pos, {b}, last)"
x9 = f"U32.and(U32.shrn({RLC}, 9n), 7)"; b9 = f"U32.and({RLC}, 511)"
stC += [(cong(BO, CDT, "z => " + SRUN("z", f"U32.is_eq({RLC}, 256)", BR(r1C), RLC), f"U32.is_lt({RLC}, 256)", "False{}", f"Tb.not.t(U32.is_lt({RLC}, 256), {prj(RLG, 1, 'rl')})"), SRUN("False{}", f"U32.is_eq({RLC}, 256)", BR(r1C), RLC)),
  (cong(BO, CDT, "z => " + SRUN("False{}", "z", BR(r1C), RLC), f"U32.is_eq({RLC}, 256)", "False{}", f"Tb.not.t(U32.is_eq({RLC}, 256), {prj(RLG, 2, 'rl')})"), SRUN("False{}", "False{}", BR(r1C), RLC)),
  ("{==}", LFN(f"D.br_bits(U32.to_nat({x9}), {BR(r1C)})", b9)),
  (cong(U, CDT, "z => " + LFN(f"D.br_bits(U32.to_nat(z), {BR(r1C)})", b9), x9, "D.len_extra(lc)", f"Tb.ueq({x9}, D.len_extra(lc), {prj(RLG, 3, 'rl')})"), LFN(f"D.br_bits({k1}, {BR(r1C)})", b9)),
  (cong(U, CDT, "z => " + LFN(f"D.br_bits({k1}, {BR(r1C)})", "z"), b9, "D.len_base(lc)", f"Tb.ueq({b9}, D.len_base(lc), {prj(RLG, 4, 'rl')})"), LFN(f"D.br_bits({k1}, {BR(r1C)})", "D.len_base(lc)")),
  (cong("D.Br & U32", CDT, "z => " + LFN("z", "D.len_base(lc)"), f"D.br_bits({k1}, {BR(r1C)})", f"({BR(r2C)}, lx)", f"Hb.BT.eq({btc})"), DST0(r2C))]
w(f'''def CT.D({params(ctxC + [(a if a != "hv" else "hv0", b) for a, b in RTY("r", C.V)])}) -> {C.G(CSX("r", "p"))}:
  +hv = {hvl}
  +rl = Hb.rlen(lc, {W_[0]})
  +er = {erC("rl")}
  +syi = Hb.SY.i({syaC})
  +syv = Hb.SY.v({syaC})
  {C.tr(CSX("r", "p"), DST(r2C), lift(CSTP, DST0(r2C), chain(CDT, CSTP, *stC)), f"CT.G({aC}, {r2C}, G, hG, Hb.BT.i({btc}), Hb.BT.v({btc}))")}

''')
exec(open("gen_lloop4.py").read())
