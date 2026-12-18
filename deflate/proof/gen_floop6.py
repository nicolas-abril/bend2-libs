# the copy's steps
R3 = ap(x2, "V2"); R2 = ap(b2, R3); R1 = ap(x1, R2)
C.hb = f"HOS({ec_})"
ctxC = ALL + C.C + C.hf; aC = args(ctxC)
tca = f"{TB2a}, {RDA}, r, hi, e, he, h2e, os, pos, hP, cap, last, lc, lx, dc, dx, hw, V2, hR2, hv, Nt.lt.k(15n, {ln(REP)}, {BD}, hb2)"
CR4 = lambda r: f"Hb.rk(rs, {k2}, {k2}, Hb.rk(rs, 15n, S.nth(l2, {s2}), Hb.rk(rs, {k1}, {k1}, Hb.rk(rs, 15n, S.nth(l1, {s1}), {r}))))"
w(f'''def CT.D({params(ctxC + RTY("r", C.V))}) -> {C.G(CSX("r", "p"))}:
  {C.emitD(CR4("r"), f"Hb.TCc.eq({tca}, hx, hm)", f"Hb.TC.i({tca})", f"Hb.TC.v({tca})", CDc(CR4("r"), C.os2, C.pos2, "False{}"))}

# room after the code, and after the length
def CR3({params([("l2", LN), ("dc", U), ("dx", U), ("V2", LB), ("hR2", R128("V2"))])}) -> {R128(R3)}:
  {geapp(x2, "V2", "hR2")}

def CR2({params([("l2", LN), ("dc", U), ("dx", U), ("V2", LB), ("hR2", R128("V2"))])}) -> {R128(R2)}:
  {geapp(b2, R3, "CR3(l2, dc, dx, V2, hR2)")}

def CRE({params([("l1", LN), ("l2", LN), ("lc", U), ("lx", U), ("dc", U), ("dx", U), ("V2", LB), ("hR2", R128("V2"))])}) -> {R128(C.V)}:
  {geapp(ENC, "V2", "hR2")}

def CA1({params([("l1", LN), ("l2", LN), ("lc", U), ("lx", U), ("dc", U), ("dx", U), ("V2", LB)])}) -> {eq(C.V, ap(b1, R1), LB)}:
  {chain(LB, C.V, (f"RB.app.assoc({b1}, {ap(x1, ap(b2, x2))}, V2)", ap(b1, ap(ap(x1, ap(b2, x2)), "V2"))),
     (cong(LB, LB, f"z => {ap(b1, 'z')}", ap(ap(x1, ap(b2, x2)), "V2"), ap(x1, ap(ap(b2, x2), "V2")), f"RB.app.assoc({x1}, {ap(b2, x2)}, V2)"), ap(b1, ap(x1, ap(ap(b2, x2), "V2")))),
     (cong(LB, LB, f"z => {ap(b1, ap(x1, 'z'))}", ap(ap(b2, x2), "V2"), R2, f"RB.app.assoc({b2}, {x2}, V2)"), ap(b1, R1)))}

def CA2({params([("l1", LN), ("l2", LN), ("lc", U), ("lx", U), ("dc", U), ("dx", U), ("V2", LB)])}) -> {eq(C.V, ap(ap(b1, x1), R2), LB)}:
  {tr(LB, C.V, ap(b1, R1), ap(ap(b1, x1), R2), "CA1(l1, l2, lc, lx, dc, dx, V2)", sym(LB, ap(ap(b1, x1), R2), ap(b1, R1), f"RB.app.assoc({b1}, {x1}, {R2})"))}

''')
if CYC:
    i_ = o[-1].index("def CT.D("); j_ = o[-1].index("# room after the code")
    o[-1] = o[-1][:i_] + o[-1][j_:]
    mkc = lambda V2_, hR2_, hv_: f"{TB2a}, {RDAg}, r, hi, e, he, h2e, os, pos, hP, cap, last, lc, lx, dc, dx, hw, {V2_}, {hR2_}, {hv_}, Nt.lt.k(15n, {ln(REP)}, {BD}, hb2)"
    emitDc(C, ctxC, C.V, f"Fn.XFa({FNA}, r, hi, {ENC}, V2, Y, eY, hY, hv)", ("Hb.TCc.eqg", "Hb.TC.ig", "Hb.TC.vg", ", hx, hm"), mkc, CR4("r"), CDc(CR4("r"), C.os2, C.pos2, "False{}"))
C.hR1 = "CRE(l1, l2, lc, lx, dc, dx, V2, hR2)"
# ---- the distance code by deflate.bend's own step
DST = lambda r: LPx("f", f"F.Fl{{D.dist_symc(D.huf_rdec({BR(r)}, Hb.RHF(Lt2, l2, nU2, True{{}}), True{{}}), Hb.RHF(Lt1, l1, nU1, False{{}}), {TA('os')}, cap, pos, {LEN}, last), p}}")
DS_ = lambda h: f"D.dist_symc({h}, Hb.RHF(Lt1, l1, nU1, False{{}}), {TA('os')}, cap, pos, {LEN}, last)"
HF2 = "Hb.RHF(Lt2, l2, nU2, True{})"
r3 = f"Hb.rk(rs, 15n, S.nth(l2, {s2}), r)"; r4 = f"Hb.rk(rs, {k2}, {k2}, {r3})"
SV2 = f"Hb.SV(l2, {s2})"; RS2 = f"D.rich(True{{}}, {SV2})"
DF = lambda br, base: f"D.dist_finc({br}, Hb.RHF(Lt1, l1, nU1, False{{}}), {HF2}, {TA('os')}, cap, pos, {LEN}, {base}, last)"
far4 = f"Bool.and(U32.is_ge({DIS}, 4), U32.is_ge({LEN}, 4))"
CDo = lambda o_: f"D.Cd{{D.Inf{{{BR(r4)}, {o_}, cap, (pos + {LEN} : U32), last}}, {HS}, False{{}}}}"
sya = f"dl2, Lt2, l2, nU2, Q, hQ, ht2, {RDA}, r, hi, {s2}, {W_[5]}, {R3}, CR3(l2, dc, dx, V2, hR2), hv"
bta = f"{RDA}, {r3}, syi, {k2}, Arr.BP.lt.trans({k2}, 14n, 17n, K2L({cct}), {{==}}), dx, {W_[3]}, V2, hR2, syv"
HD2 = f"D.Hd{{{BR(r3)}, {HF2}, {RS2}}}"
pick = f"D.cp_out(D.copy_pick({LEN}, {TA('os')}, pos, {DIS}, {far4}))"
cpyl = f"Ob.cpy({Lc}, os, {Dc})"
DCC = lambda c, v: f"D.dist_codec({c}, {BR(r3)}, Hb.RHF(Lt1, l1, nU1, False{{}}), {HF2}, {TA('os')}, cap, pos, {LEN}, {v}, last)"
DOK = lambda c: f"D.dist_okc({c}, {BR(r4)}, Hb.RHF(Lt1, l1, nU1, False{{}}), {HF2}, {TA('os')}, cap, pos, {LEN}, {DIS}, last)"
ILE = lambda: "hm"
dst = [(cong("D.Hd", CDT, "z => " + DS_("z"), f"D.huf_rdec({BR('r')}, {HF2}, True{{}})", HD2, f"Hb.RSY.eq({sya}, True{{}})"), DS_(HD2)),
  ("{==}", DCC(f"U32.is_lt({RS2}, 1048576)", RS2)),
  (cong(U, CDT, "z => " + DCC("U32.is_lt(z, 1048576)", "z"), RS2, RDC, "er"), DCC(f"U32.is_lt({RDC}, 1048576)", RDC)),
  (cong(BO, CDT, "c => " + DCC("c", RDC), f"U32.is_lt({RDC}, 1048576)", "True{}", f"Hb.rd20(dc, {W_[1]})"), DCC("True{}", RDC)),
  ("{==}", DF(f"D.br_bits(U32.to_nat(U32.shrn({RDC}, 16n)), {BR(r3)})", f"U32.and({RDC}, 65535)")),
  (cong(U, CDT, "z => " + DF(f"D.br_bits(U32.to_nat(z), {BR(r3)})", f"U32.and({RDC}, 65535)"), f"U32.shrn({RDC}, 16n)", "D.dist_extra(dc)", f"RDX({cct})"), DF(f"D.br_bits({k2}, {BR(r3)})", f"U32.and({RDC}, 65535)")),
  (cong(U, CDT, "z => " + DF(f"D.br_bits({k2}, {BR(r3)})", "z"), f"U32.and({RDC}, 65535)", "D.dist_base(dc)", f"RDB({cct})"), DF(f"D.br_bits({k2}, {BR(r3)})", "D.dist_base(dc)")),
  (cong("D.Br & U32", CDT, "z => " + DF("z", "D.dist_base(dc)"), f"D.br_bits({k2}, {BR(r3)})", f"({BR(r4)}, dx)", f"Hb.BT.eq({bta})"), DF(f"({BR(r4)}, dx)", "D.dist_base(dc)")),
  ("{==}", DOK(f"U32.is_le(({DIS} + mfl : U32), pos)")),
  (cong(BO, CDT, "c => " + DOK("c"), f"U32.is_le(({DIS} + mfl : U32), pos)", "True{}", ILE()), DOK("True{}")),
  ("{==}", CDo(pick)),
  (cong(AU, CDT, "z => " + CDo("z"), pick, TA(cpyl), f"Oc.cpick.ok(e, he, h2e, os, pos, {LEN}, {DIS}, {Dc}, {Lc}, hP, EDS({ec_}), ELN({ec_}), HDL({cct}), Nt.lt.k(15n, Nat.add({Lc}, {ln('os')}), {BD}, HOL({ec_})), {far4}, {{==}})"), CDo(TA(cpyl))),
  (cong(BT, CDT, "z => " + CDo("Arr.AR.toArr(z)"), f"Pk.packr(e, {cpyl})", f"Pk.packr(e, {REP})", f"Hb.PKC(e, {Lc}, os, {Dc}, HDL({cct}))"), CDo(TA(REP)))]
x0 = DS_(f"D.huf_rdec({BR('r')}, {HF2}, True{{}})")
w(f'''def RDX({params(CCT)}) -> {eq(f"U32.shrn({RDC}, 16n)", "D.dist_extra(dc)", U)}:
  Tb.ueq(U32.shrn({RDC}, 16n), D.dist_extra(dc), {prj(RDG, 0, f"Hb.rdst(dc, {W_[1]})")})

def RDB({params(CCT)}) -> {eq(f"U32.and({RDC}, 65535)", "D.dist_base(dc)", U)}:
  Tb.ueq(U32.and({RDC}, 65535), D.dist_base(dc), {prj(RDG, 1, f"Hb.rdst(dc, {W_[1]})")})

def CT.G({params(ctxC + RTY("r", R2))}) -> {C.G(DST("r"))}:
  +syi = Hb.SY.i({sya})
  +syv = Hb.SY.v({sya})
  +er = {cong(U, U, "z => D.rich(True{}, z)", SV2, "dc", f"Nt.uinj({SV2}, dc, Fs.SVN({SCa(2, s2, W_[5])}))")}
  (LA{{{r4}}}, (f, ({cong(CDT, CDT, "z => " + LPx("f", "F.Fl{z, p}"), x0, CDo(TA(REP)), chain(CDT, x0, *dst))}, (hf, {HFW("Nt.lt.succ(f, 1n+U32.to_nat(cap), hF)", f"(Hb.BT.i({bta}), Hb.BT.v({bta}))")}))))

''')
if CYC:
    sya_c = f"dl2, Lt2, l2, nU2, Q, hQ, ht2, {RDAg}, r, hi, {s2}, {W_[5]}, {ap(x2, V2r)}, CR3(l2, dc, dx, {V2r}, hR2r), hvr"
    assert bta.endswith(", V2, hR2, syv") and RDA in bta
    bta_c = bta.replace(RDA, RDAg)[:-len("V2, hR2, syv")] + f"{V2r}, hR2r, syv"
    i_ = o[-1].index("def CT.G("); j_ = o[-1].index("\n\n", i_)
    g_ = o[-1][i_:j_]
    hd_, bd_ = g_.split("\n", 1)
    c0 = [c for c in ctxC if c[0] != "hN"]
    bd_ = cyx(bd_, [(f"Hb.SY.i({sya})", f"Hb.SY.ig({sya_c})"), (f"Hb.SY.v({sya})", f"Hb.SY.vg({sya_c})"), (f"Hb.RSY.eq({sya}, ", f"Hb.RSY.eqg({sya_c}, "),
        (f"Hb.BT.eq({bta})", f"Hb.BT.eqg({bta_c})"), (f"(Hb.BT.i({bta}), Hb.BT.v({bta}))", f"(Hb.BT.ig({bta_c}), Fn.XBa({FNA}, {r4}, Hb.BT.ig({bta_c}), V2, Y, eY, hY, Hb.BT.vg({bta_c})))")])
    ng = f"""def CT.Gy({params(c0 + RTY("r", R2) + NRB)}) -> {C.G(DST("r"))}:
  +hvr = Fn.XFb({FNA}, r, hi, {b2}, {x2}, V2, Y, eY, hY, hv)
  +hR2r = Fn.RLX({LCY}, @RS@, E, B0, Y, V2, eY, hR2)
""" + bd_ + f"""

def CT.G({params(ctxC + RTY("r", R2))}) -> {C.G(DST("r"))}:
  match hN:
    case (+Y, +r1):
      match r1:
        case (+eY, +hY):
          CT.Gy({args(c0)}, r, hi, hv, Y, eY, hY)"""
    o[-1] = o[-1][:i_] + ng + o[-1][j_:]
# ---- after the length: the distance's entry
XD = OUTf(f"F.Fe{{{Fz('w', GA('G', 'os'), 'pos', '3', LEN)}, p}}")
w(f'''def CT.X3({params(ctxC + [("w", "WS"), ("G", LU)])}, h: {C.XRs("3", LEN, R2) if hasattr(C, "XRs") else f"Sigma<&2, &2, Hb.RS, r => {sig([eq(XD, FS('3', 'r', 'os', 'pos', LEN, 'p'), FLT), isT('Hb.rinv(r)'), eq('Hb.rview(rs, E, r)', R2, LB)])}>"}) -> {C.G(LPx("f", XD))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+hi, +hv):
              {C.tr(LPx("f", XD), DST("r"), cong(FLT, CDT, "z => " + LPx("f", "z"), XD, FS("3", "r", "os", "pos", LEN, "p"), "q1"), f"CT.G({aC}, r, hi, hv)")}

''')
lu2 = LUt(2, s2); T2t = f"({lu2} + D.dist_extra(dc) : U32)"
vv = Wp("v")
far = f"Bool.and(U32.is_ge({DIS}, 20), U32.is_le(({DIS} + 3 : U32), pos))"
cpt = f"F.copy({far}, {GA('G', 'os')}, pos, {LEN}, {DIS})"
CPD = lambda z: LP("f", "p", f"F.fz_copied({z}, {A_}, {', '.join(Wp(tkw('v', T2t)))}, {T1}, {T2}, (pos + {LEN} : U32))")
CPDr = lambda z: LP("f", "p", f"F.fz_copied({z}, {A_}, {vv[0]}, F.fun({vv[1]}, {vv[2]}, {T2t}), U32.shrn({vv[2]}, U32.to_nat({T2t})), ({vv[3]} - {T2t} : U32), {T1}, {T2}, (pos + {LEN} : U32))")
l_ = f"RB.npred({Lc})"
cp1 = f"Ob.cpy(1n+{l_}, os, {Dc})"
CPS = f"Sigma<&2, &2, {LU}, G2 => {sig([eq(cpt, f'F.Cf{{{GA(chr(71)+chr(50), cp1)}}}', 'F.Cf'), lt(ln('G2'), '16n')])}>"
gn = lambda a, b: f"Arr.AR.toArr(Fo.pks(e, G2, Pk.packr(e, {a}), {b}))"
w(f'''def CT.Z({params(ctxC + [("v", "WS"), ("G", LU)])}, hW: {WF(tkw("v", T2t), "V2")}, h: {CPS}) -> {C.G(CPDr(cpt))}:
  match h:
    case (+G2, +r1):
      match r1:
        case (+q1, +hG2):
          +q2 : {eq(GA("G2", cp1), GA("G2", REP), AU)} = {chain(AU, GA("G2", cp1), ("<" + cong(N, AU, f"z => {GA('G2', f'Ob.cpy(z, os, {Dc})')}", Lc, f"1n+{l_}", f"Hb.pos.p({Lc}, TLP({cct}))"), GA("G2", cpyl)),
             (cong(BT, AU, f"z => Arr.AR.toArr(Fo.pks(e, G2, z, {ln(cpyl)}))", f"Pk.packr(e, {cpyl})", f"Pk.packr(e, {REP})", f"Hb.PKC(e, {Lc}, os, {Dc}, HDL({cct}))"), gn(REP, ln(cpyl))),
             (cong(N, AU, f"z => {gn(REP, 'z')}", ln(cpyl), ln(REP), f"Hb.b8.lenn({cpyl}, {REP}, Hb.cpyrep({Lc}, os, os, {Dc}, {{==}}, HDL({cct})))"), GA("G2", REP)))}
          (LB{{{tkw("v", T2t)}, G2}}, (f, ({chain(CDT, CPDr(cpt), (cong("F.Cf", CDT, "z => " + CPDr("z"), cpt, f"F.Cf{{{GA('G2', cp1)}}}", "q1"), CPDr(f"F.Cf{{{GA('G2', cp1)}}}")), (cong(AU, CDT, "z => " + CPDr("F.Cf{z}"), GA("G2", cp1), GA("G2", REP), "q2"), CPDr(f"F.Cf{{{GA('G2', REP)}}}")))}, (Nt.lt.succ(p, f, hf), {HFW("hF", "(hG2, hW)")}))))

''')
LOOKD = lambda e: LP("f", "p", f"F.fz_dent({e}, {A_}, {', '.join(vv)}, {T1}, {GA('G', 'os')}, pos, {LEN})")
DREF = lambda z: LP("f", "p", f"F.fz_dref({z}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN})")
HT2 = HTt(2, s2, "True{}")
def lookd(c):
    st = [("{==}", LOOKD(f"Array.get(U32, {T2}, wlo(v))")),
      (cong(PA, CDT, "z => " + LOOKD("z"), f"Array.get(U32, {T2}, wlo(v))", f"({T2}, {EVt(HT2, 2, s2, 'True{}')})", f"Fs.TE({SCa(2, s2, W_[5])}, True{{}}, wlo(v), hbuf)"), LOOKD(f"({T2}, {EVt(HT2, 2, s2, 'True{}')})")),
      (cong(BO, CDT, "z => " + LOOKD(f"({T2}, {EVt('z', 2, s2, 'True{}')})"), HT2, c, "hc"), LOOKD(f"({T2}, {EVt(c, 2, s2, 'True{}')})"))]
    if c == "True{}":
        e_ = f"({T2}, Fs.EN({RDC}, {lu2}))"
        fr = f"F.fz_dent({e_}, {A_}, {', '.join(vv)}, {T1}, {GA('G', 'os')}, pos, {LEN})"
        to = CPDr(cpt)[len("F.fl_loop(f, F.fl_out(F.fz_loop(p, "):]; to = to[:to.index(f"(pos + {LEN} : U32))") + len(f"(pos + {LEN} : U32))")]
        st += [(cong(U, CDT, "z => " + LOOKD(f"({T2}, Fs.EN(z, {lu2}))"), RS2, RDC, "er"), LOOKD(e_)),
          (cong(FZT, CDT, "z => " + LP("f", "p", "z"), fr, to, f"Fs.DIST({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN}, {RDC}, {lu2}, Hr.R.lt(True{{}}, dc), hl4, D.dist_extra(dc), D.dist_base(dc), dx, RDX({cct}), Arr.BP.lt.trans({k2}, 14n, S.p2(4n), K2L({cct}), {{==}}), RDB({cct}), ev, Tb.ueq(U32.shrn({RDC}, 20n), 0, Hb.rd20s(dc, {W_[1]})), {ILE()})"), CPDr(cpt))]
    else:
        fz = Fz("v", GA("G", "os"), "pos", "3", LEN)
        st += [("{==}", LP("f", "p", fz)), (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"F.fz_loop(p, {fz})", f"F.Fe{{{fz}, p}}", f"LPS3(p, {A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN})"), LPx("f", OUTf(f"F.Fe{{{fz}, p}}")))]
    return st
hT2 = f"Nt.lt.le2(Nat.add(S.nth(l2, {s2}), {k2}), 29n, 32n, Nt.lt.add2(S.nth(l2, {s2}), 16n, {k2}, 13n, Fs.SL15({SCa(2, s2, W_[5])}), K2L({cct})), {{==}})"
exa = f"{SCa(2, s2, W_[5])}, rs, E, v, D.dist_extra(dc), dx, V2, Arr.BP.lt.trans({k2}, 14n, 17n, K2L({cct}), {{==}}), {W_[3]}, {hT2}, h32"
dh, dm = lookd("True{}"), lookd("False{}")
w(f'''def CT.Hc(c: Bool, {params(ctxC + xcv)}, +h: {WF("v", R2)}, +hbuf: {eq(f"S.bitsn(S.nth(l2, {s2}), wlo(v))", b2, LB)}, +hc: {eq(HT2, "c", BO)}) -> {C.G(DREF(RfO("v")))}:
  match c:
    case True{{}}:
      +er = {cong(U, U, "z => D.rich(True{}, z)", SV2, "dc", f"Nt.uinj({SV2}, dc, Fs.SVN({SCa(2, s2, W_[5])}))")}
      +hl4 = Fs.LU4({SCa(2, s2, W_[5])})
      +hw2 = WFE(rs, E, v, {R2}, {ap(ap(b2, x2), "V2")}, {sym(LB, ap(ap(b2, x2), "V2"), R2, f"RB.app.assoc({b2}, {x2}, V2)")}, h)
      +ev = EXV({exa}, hw2)
      {C.tr(DREF(RfO("v")), CPDr(cpt), chain(CDT, DREF(RfO("v")), *dh), f"CT.Z({aC}, v, G, EXT({exa}, hR2, hw2), Fo.COPY(e, he, h2e, os, G, pos, {LEN}, {DIS}, {l_}, {Dc}, hP, {tr(N, f'U32.to_nat({LEN})', Lc, f'1n+{l_}', f'ELN({ec_})', f'Hb.pos.p({Lc}, TLP({cct}))')}, EDS({ec_}), HOP({ec_}), hG, HDL({cct}), TDP({cct})))")}
    case False{{}}:
      {C.tr(DREF(RfO("v")), dm[-1][1], chain(CDT, DREF(RfO("v")), *dm), f"CT.X3({aC}, v, G, EXIT({args(ALL)}, v, G, os, pos, 3, {LEN}, p, {R2}, hP, {C.hb}, hG, CR2(l2, dc, dx, V2, hR2), h))")}

def CT.H({params(ctxC + [("w", "WS"), ("G", LU), ("hG", lt(ln("G"), "16n"))])}, h: {RFRv("w", R2)}) -> {C.G(DREF(RL("w", "U32.is_lt(wbc(w), 32)")))}:
  match h:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+h32, +hw_):
              {C.tr(DREF(RL("w", "U32.is_lt(wbc(w), 32)")), DREF(RfO("v")), cong("F.Rf", CDT, "z => " + DREF("z"), RL("w", "U32.is_lt(wbc(w), 32)"), RfO("v"), "q1"), f"CT.Hc({HT2}, {aC}, v, G, hG, h32, hw_, CBUF({SCa(2, s2, W_[5])}, rs, E, v, {R3}, h32, hw_), {{==}})")}

''')
i_ = next(i for i, s in enumerate(o) if "def CT.Hc" in s)
o[i_] = f'''def HOP({params(EC_)}) -> {lt(f"15n+Nat.add(1n+{l_}, {ln('os')})", BD)}:
  {chain(BO, f"Nat.is_lt(15n+Nat.add(1n+{l_}, {ln('os')}), {BD})", ("<" + cong(N, BO, f"z => Nat.is_lt(15n+Nat.add(z, {ln('os')}), {BD})", Lc, f"1n+{l_}", f"Hb.pos.p({Lc}, TLP({cct}))"), f"Nat.is_lt(15n+Nat.add({Lc}, {ln('os')}), {BD})"), (f"HOL({ec_})", "True{}"))}

''' + o[i_]
def cbody():
    s = s1; lu = LUt(1, s); hs = W_[4]
    x0 = LP("f", "p", FREF(RfO("v"), "G", "os", "pos"))
    T_ = f"({lu} + D.len_extra(lc) : U32)"
    t2 = tkw("v", T_)
    b2_ = f"({vv[3]} - {T_} : U32)"
    to = f"F.fz_dref(F.refill({A_}, {vv[0]}, F.fun({vv[1]}, {vv[2]}, {T_}), U32.shrn({vv[2]}, U32.to_nat({T_})), {b2_}, U32.is_lt({b2_}, 32)), {T1}, {T2}, {GA('G', 'os')}, pos, {LEN})"
    hT1 = f"Nt.lt.le2(Nat.add(S.nth(l1, {s1}), {k1}), 21n, 32n, Nt.lt.add2(S.nth(l1, {s1}), 16n, {k1}, 5n, Fs.SL15({SCa(1, s1, hs)}), K1L({cct})), {{==}})"
    exa1 = f"{SCa(1, s1, hs)}, rs, E, v, D.len_extra(lc), lx, {R2}, Arr.BP.lt.trans({k1}, 6n, 17n, K1L({cct}), {{==}}), {W_[2]}, {hT1}, h32"
    st = lookup(C, s, hs, "V2", "True{}", RLC)
    st += [(cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_look(({T1}, Fs.EN({RLC}, {lu})), {A_}, {', '.join(vv)}, {T2}, {GA('G', 'os')}, pos)", to,
        f"Fs.LENT({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {RLC}, {lu}, Hr.R.lt(False{{}}, (lc + 257 : U32)), hl4, NE8(U32.is_eq(U32.shrn({RLC}, 8n), 0), {RLC}, Tb.not.t(U32.is_lt({RLC}, 256), {prj(RLG, 1, 'rl')}), {{==}}), Tb.not.t(U32.is_eq({RLC}, 256), {prj(RLG, 2, 'rl')}), D.len_extra(lc), D.len_base(lc), lx, Tb.ueq(U32.and(U32.shrn({RLC}, 9n), 7), D.len_extra(lc), {prj(RLG, 3, 'rl')}), Tb.ueq(U32.and({RLC}, 511), D.len_base(lc), {prj(RLG, 4, 'rl')}), ev, Tb.ueq(U32.shrn({RLC}, 13n), 0, Hb.or.r(U32.is_eq(lc, 27), U32.is_eq(U32.shrn({RLC}, 13n), 0), Hb.rl13s(lc, {W_[0]}), h27)))"), LP("f", "p", to))]
    sv1 = f"Hb.SV(l1, {s})"
    er = cong(U, U, "z => D.rich(False{}, z)", sv1, "(lc + 257 : U32)", f"Nt.uinj({sv1}, (lc + 257 : U32), {tr(N, f'U32.to_nat({sv1})', s1, 'U32.to_nat((lc + 257 : U32))', f'Fs.SVN({SCa(1, s, hs)})', sym(N, 'U32.to_nat((lc + 257 : U32))', s1, f'Pk.eq.true(U32.to_nat((lc + 257 : U32)), {s1}, {prj(RLG, 0, chr(114)+chr(108))})'))})")
    lets = f'''      +rl = Hb.rlen(lc, {W_[0]})
      +er = {er}
      +hl4 = Fs.LU4({SCa(1, s, hs)})
'''
    hitb = lets + f'''      +hw2 = WFE(rs, E, v, {C.V}, {ap(ap(b1, x1), R2)}, CA2(l1, l2, lc, lx, dc, dx, V2), h)
      +ev = EXV({exa1}, hw2)
      {C.tr(x0, st[-1][1], chain(CDT, x0, *st), f"CT.H({aC}, {t2}, G, hG, RFX({args(RC)}, {t2}, {R2}, CR2(l2, dc, dx, V2, hR2), EXT({exa1}, CR2(l2, dc, dx, V2, hR2), hw2)))")}'''
    # code 284 (payload bit 13): an entry the loop leaves to the checked step
    fz2 = Fz("v", GA("G", "os"), "pos", "2", "0")
    RL27 = "U32.is_eq(U32.shrn(D.rich(False{}, (z + 257 : U32)), 13n), 0)"
    h13n = chain(BO, f"U32.is_eq(U32.shrn({RLC}, 13n), 0)", (cong(U, BO, "z => " + RL27, "lc", "27", "Tb.ueq(lc, 27, h27)"), RL27.replace("(z + 257", "(27 + 257")), ("{==}", "False{}"))
    ms = lookup(C, s, hs, "V2", "True{}", RLC)
    ms += [(cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_look(({T1}, Fs.EN({RLC}, {lu})), {A_}, {', '.join(vv)}, {T2}, {GA('G', 'os')}, pos)", fz2,
        f"Fs.LMISS({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {RLC}, {lu}, Hr.R.lt(False{{}}, (lc + 257 : U32)), hl4, NE8(U32.is_eq(U32.shrn({RLC}, 8n), 0), {RLC}, Tb.not.t(U32.is_lt({RLC}, 256), {prj(RLG, 1, 'rl')}), {{==}}), {h13n})"), LP("f", "p", fz2)),
        (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"F.fz_loop(p, {fz2})", f"F.Fe{{{fz2}, p}}", f"LPS2(p, {A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, 0)"), LPx("f", OUTf(f"F.Fe{{{fz2}, p}}")))]
    a_ = args(ALL + C.C + C.hf)
    missb = lets + f"      {C.tr(x0, ms[-1][1], chain(CDT, x0, *ms), f'CT.X({a_}, v, G, EXIT({args(ALL)}, v, G, os, pos, 2, 0, p, {C.V}, hP, {C.hb}, hG, {C.hR1}, h))')}"
    w(f'''def CT.Bd(c27: Bool, {params(ALL + C.C + C.hf + xcv)}, +h: {WF("v", C.V)}, +hbuf: {eq(f"S.bitsn(S.nth(l1, {s}), wlo(v))", f"S.hbits(l1, {s})", LB)}, +hc: {eq(HTt(1, s, "False{}"), "True{}", BO)}, +h27: {eq("U32.is_eq(lc, 27)", "c27", BO)}) -> {C.G(x0)}:
  match c27:
    case False{{}}:
{hitb}
    case True{{}}:
{missb}

''')
    hit = f"      CT.Bd(U32.is_eq(lc, 27), {a_}, {args(xcv)}, h, hbuf, hc, {{==}})"
    C.Bb = lambda: f"CT.Bc({HTt(1, s, 'False{}')}, {aC}, {args(xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, {R1}, h32, WFE(rs, E, v, {C.V}, {ap(b1, R1)}, CA1(l1, l2, lc, lx, dc, dx, V2), h)), {{==}})"
    Bc(C, s, hs, "V2", None, RLC, er, hit)
C.body = cbody
C.emit(None)
