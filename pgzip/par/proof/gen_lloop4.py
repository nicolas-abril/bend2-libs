# Part of gen_lloop.py (exec'd by gen_lloop3.py), not a generator on its own:
# python3 -I gen_lloop.py lloop.bend, from this directory.
# ---- in the loop, after the length: the distance's entry
XD = XX_("3", LEN)
w(f'''def CT.X3({params(ctxC + [("w", "WS"), ("G", BT), ("hG", isT(OK("G", "os")))])}, h: {XR_("3", LEN, R2)}) -> {C.G(LPx("f", XD))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+hi, +hv):
              {C.tr(LPx("f", XD), DST("r"), cong(FLT, CDT, "z => " + LPx("f", "z"), XD, FS("3", "r", "G", "pos", LEN, "p"), "q1"), f"CT.G({aC}, r, G, hG, hi, hv)")}

''')
lu2 = LUt(2, s2); T2t = f"({lu2} + D.dist_extra(dc) : U32)"
vv = Wp("v")
CPI = lambda z: f"F.fz_copied({z}, {A_}, {vv[0]}, F.fun({vv[1]}, {vv[2]}, {T2t}), U32.shrn({vv[2]}, U32.to_nat({T2t})), ({vv[3]} - {T2t} : U32), {T1}, {T2}, (pos + {LEN} : U32))"
CPDr = lambda z: LP("f", "p", CPI(z))
w(f'''def CT.Z({params(ctxC + [("v", "WS"), ("G", BT)])}, hW: {WF(tkw("v", T2t), "V2")}, h: {RSt(cpt, REP)}) -> {C.G(CPDr(cpt))}:
  match h:
    case (+G2, +r1):
      match r1:
        case (+q1, +hG2):
          (LB{{{tkw("v", T2t)}, G2}}, (f, ({cong("F.Cf", CDT, "z => " + CPDr("z"), cpt, f"F.Cf{{{GA('G2')}}}", "q1")}, (Nt.lt.succ(p, f, hf), (hG2, hW)))))

''')
LOOKD = lambda e: LP("f", "p", f"Ln.fz_dent({e}, {A_}, {', '.join(vv)}, {T1}, {GA('G')}, pos, {LEN})")
DREF = lambda z: LP("f", "p", f"Ln.fz_dref({z}, {T1}, {T2}, {GA('G')}, pos, {LEN})")
HT2 = HTt(2, s2, "True{}")
def lookd(c):
    st = [("{==}", LOOKD(f"Array.get(U32, {T2}, wlo(v))")),
      (cong(PA, CDT, "z => " + LOOKD("z"), f"Array.get(U32, {T2}, wlo(v))", f"({T2}, {EVt(HT2, 2, s2, 'True{}')})", f"Fs.TE({SCa(2, s2, W_[5])}, True{{}}, wlo(v), hbuf)"), LOOKD(f"({T2}, {EVt(HT2, 2, s2, 'True{}')})")),
      (cong(BO, CDT, "z => " + LOOKD(f"({T2}, {EVt('z', 2, s2, 'True{}')})"), HT2, c, "hc"), LOOKD(f"({T2}, {EVt(c, 2, s2, 'True{}')})"))]
    if c == "True{}":
        e_ = f"({T2}, Fs.EN({RDC}, {lu2}))"
        fr = f"Ln.fz_dent({e_}, {A_}, {', '.join(vv)}, {T1}, {GA('G')}, pos, {LEN})"
        st += [(cong(U, CDT, "z => " + LOOKD(f"({T2}, Fs.EN(z, {lu2}))"), RS2, RDC, "er"), LOOKD(e_)),
          (cong(FZT, CDT, "z => " + LP("f", "p", "z"), fr, CPI(cpt), f"Ls.DIST({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G')}, pos, {LEN}, {RDC}, {lu2}, Hr.R.lt(True{{}}, dc), hl4, D.dist_extra(dc), D.dist_base(dc), dx, RDX({cct}), Arr.BP.lt.trans({k2}, 14n, S.p2(4n), K2L({cct}), {{==}}), RDB({cct}), ev)"), CPDr(cpt))]
    else:
        fz = Fz("v", GA("G"), "pos", "3", LEN)
        st += [("{==}", LP("f", "p", fz)), (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"Ln.fz_loop(p, {fz})", f"F.Fe{{{fz}, p}}", f"LPS3(p, {A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G')}, pos, {LEN})"), LPx("f", OUTf(f"F.Fe{{{fz}, p}}")))]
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
      {C.tr(DREF(RfO("v")), CPDr(cpt), chain(CDT, DREF(RfO("v")), *dh), f"CT.Z({aC}, v, G, EXT({exa}, hR2, hw2), {COPYC})")}
    case False{{}}:
      {C.tr(DREF(RfO("v")), dm[-1][1], chain(CDT, DREF(RfO("v")), *dm), f"CT.X3({aC}, v, G, hG, EXIT({args(ALL)}, v, G, pos, 3, {LEN}, p, {R2}, CR2(l2, dc, dx, V2, hR2), h))")}

def CT.H({params(ctxC + [("w", "WS"), ("G", BT), ("hG", isT(OK("G", "os")))])}, h: {RFRv("w", R2)}) -> {C.G(DREF(RL("w", "U32.is_lt(wbc(w), 32)")))}:
  match h:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+h32, +hw_):
              {C.tr(DREF(RL("w", "U32.is_lt(wbc(w), 32)")), DREF(RfO("v")), cong("F.Rf", CDT, "z => " + DREF("z"), RL("w", "U32.is_lt(wbc(w), 32)"), RfO("v"), "q1"), f"CT.Hc({HT2}, {aC}, v, G, hG, h32, hw_, CBUF({SCa(2, s2, W_[5])}, rs, E, v, {R3}, h32, hw_), {{==}})")}

''')
def cbody():
    s = s1; lu = LUt(1, s); hs = W_[4]
    x0 = LP("f", "p", FREF(RfO("v"), "G", "pos"))
    T_ = f"({lu} + D.len_extra(lc) : U32)"
    t2 = tkw("v", T_)
    b2_ = f"({vv[3]} - {T_} : U32)"
    to = f"Ln.fz_dref(F.refill({A_}, {vv[0]}, F.fun({vv[1]}, {vv[2]}, {T_}), U32.shrn({vv[2]}, U32.to_nat({T_})), {b2_}, U32.is_lt({b2_}, 32)), {T1}, {T2}, {GA('G')}, pos, {LEN})"
    hT1 = f"Nt.lt.le2(Nat.add(S.nth(l1, {s1}), {k1}), 21n, 32n, Nt.lt.add2(S.nth(l1, {s1}), 16n, {k1}, 5n, Fs.SL15({SCa(1, s1, hs)}), K1L({cct})), {{==}})"
    exa1 = f"{SCa(1, s1, hs)}, rs, E, v, D.len_extra(lc), lx, {R2}, Arr.BP.lt.trans({k1}, 6n, 17n, K1L({cct}), {{==}}), {W_[2]}, {hT1}, h32"
    st = lookup(C, s, hs, "V2", "True{}", RLC)
    st += [(cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"Ln.fz_look(({T1}, Fs.EN({RLC}, {lu})), {A_}, {', '.join(vv)}, {T2}, {GA('G')}, pos)", to,
        f"Ls.LENT({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G')}, pos, {RLC}, {lu}, Hr.R.lt(False{{}}, (lc + 257 : U32)), hl4, NE8(U32.is_eq(U32.shrn({RLC}, 8n), 0), {RLC}, Tb.not.t(U32.is_lt({RLC}, 256), {prj(RLG, 1, 'rl')}), {{==}}), Tb.not.t(U32.is_eq({RLC}, 256), {prj(RLG, 2, 'rl')}), D.len_extra(lc), D.len_base(lc), lx, Tb.ueq({x9}, D.len_extra(lc), {prj(RLG, 3, 'rl')}), Tb.ueq({b9}, D.len_base(lc), {prj(RLG, 4, 'rl')}), ev)"), LP("f", "p", to))]
    hit = f'''      +rl = Hb.rlen(lc, {W_[0]})
      +er = {erC("rl")}
      +hl4 = Fs.LU4({SCa(1, s, hs)})
      +hw2 = WFE(rs, E, v, {C.V}, {ap(ap(b1, x1), R2)}, CA2(l1, l2, lc, lx, dc, dx, V2), h)
      +ev = EXV({exa1}, hw2)
      {C.tr(x0, st[-1][1], chain(CDT, x0, *st), f"CT.H({aC}, {t2}, G, hG, RFX({args(RC)}, {t2}, {R2}, CR2(l2, dc, dx, V2, hR2), EXT({exa1}, CR2(l2, dc, dx, V2, hR2), hw2)))")}'''
    C.Bb = lambda: f"CT.Bc({HTt(1, s, 'False{}')}, {aC}, {args(xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, {R1}, h32, WFE(rs, E, v, {C.V}, {ap(b1, R1)}, CA1(l1, l2, lc, lx, dc, dx, V2), h)), {{==}})"
    Bc(C, s, hs, RLC, None, hit)
C.body = cbody
C.emit()
# ================ the loop
w(f'''# The loop
# --------
def STV(-x: D.Cd, {params(STC)}, +W: {LB}, q: {eq("V", "W", LB)}, h: STT(x, {args(STC)})) -> STT(x, {args(STC, V="W")}):
  %q : STT(x, {args(STC, V="_")})
  h

''')
NC = [("f", N), ("os", LU), ("pos", U), ("V", LB)]
XK = XX_("0", "0", "0n")
w(f'''def NIL.Y({params(ALL + NC + [("w", "WS"), ("G", BT), ("hG", isT(OK("G", "os")))])}, h: {XR_("0", "0", "V", "0n")}) -> {RSx(LPx("f", XK), "False{}", "os", "pos", "V")}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          (r, (G, ({chain(CDT, LPx("f", XK), (cong(FLT, CDT, "z => " + LPx("f", "z"), XK, FS("0", "r", "G", "pos", "0", "0n"), "q1"), LPx("f", FS("0", "r", "G", "pos", "0", "0n"))), (f"FL0(f, {CDc('r', 'G', 'pos', 'False{}')})", CDc("r", "G", "pos", "False{}")))}, (hG, r2))))

# no tokens left: the state's reader and lanes
def NIL(-x: D.Cd, {params(ALL + NC[1:])}, +hR: {R128("V")}, h: {STx("x", "0n", "os", "pos", "V")}) -> {RSx("x", "False{}", "os", "pos", "V")}:
  match h:
    case (+s, +r1):
      match s:
        case LA{{+r, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      (r, (G, ({tr(CDT, "x", CDA("f", "0n", "r", "G", "pos"), CDc("r", "G", "pos", "False{}"), "q1", f"FL0(f, {CDc('r', 'G', 'pos', 'False{}')})")}, r4)))
        case LB{{+w, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hG, +hw_):
                          {RStr("x", CDB("f", "0n", "w", "G", "pos"), "False{}", "os", "pos", "V", "q1", f"NIL.Y({args(ALL)}, f, os, pos, V, w, G, hG, EXIT({args(ALL)}, w, G, pos, 0, 0, 0n, V, hR, hw_))")}

# an output that grows stays at 2^15 or more
def HBG(+a: Nat, +b: Nat, +Q: Nat, +h: {isF("Nat.is_lt(b, Q)")}) -> {isF("Nat.is_lt(Nat.add(a, b), Q)")}:
  Hb.ge.add(a, b, Q, h)

def HBR(+L: Nat, +D: Nat, +os: {LU}, +Q: Nat, +h: {isF(f"Nat.is_lt({ln('os')}, Q)")}) -> {isF("Nat.is_lt(Pk.lenn(St.rep(L, D, os)), Q)")}:
  %Equal.sym(Nat, Pk.lenn(St.rep(L, D, os)), Nat.add(L, Pk.lenn(os)), Hb.rep.len(L, D, os)) : {isF("Nat.is_lt(_, Q)")}
  HBG(L, Pk.lenn(os), Q, h)

''')
HBt = lambda os: isF(f"Nat.is_lt({ln(os)}, Q)")
def loop(nm, wf, enc, eb, ext, base_, cnt):
    LC = ALL + ext + [("os", LU), ("pos", U), ("R", LB), ("hR", R128("R"))]
    H = lambda ts, os, pos: [("hw", isT(f"{wf}({ts}, l1, l2, {os})")), ("hP", eq(f"U32.to_nat({pos})", ln(os), N)), ("hB", HBt(os)), ("hO", lt(f"15n+{ln(f'St.tsem({ts}, {os})')}", BD))]
    def case(os2, pos2, wt, a, pnext, K_):
        wq = f"{wf}(q, l1, l2, {os2})"
        V2 = ap(f"{enc}(l1, l2, q)", "R")
        hb2 = f"Nt.lelt(15n+{ln(os2)}, 15n+{ln(f'St.tsem(q, {os2})')}, {BD}, Hb.tsem.ge(q, {os2}), hO)"
        c2 = [c for c in K_.C if c[0] != "f"]
        vals = dict(p=pnext, hw="hw1", V2=V2, hb2="hb2", hR2="hR2")
        stv = f"STV(x, {args(STC, p='1n+' + pnext, V=ap(ap(a, f'{enc}(l1, l2, q)'), 'R'))}, {ap(a, V2)}, RB.app.assoc({a}, {enc}(l1, l2, q), R), h)"
        hw3 = BW(f"15n+{ln(os2)}", "hb2")
        pl = f"PS1(os, pos, e, h2e, hP, {hw3})" if K_ is L else f"ATC({args(EC_, hw='hw1', hb2=hw3)}, pos, hP)"
        hB2 = f"HBG(1n, {ln('os')}, Q, hB)" if K_ is L else f"HBR({Lc_}, {Dc}, os, Q, hB)"
        return f'''          +hw1 = Arr.BP.and.l({wt}, {wq}, hw)
          +hw2 = Arr.BP.and.r({wt}, {wq}, hw)
          +hb2 : {lt(f"15n+{ln(os2)}", BD)} = {hb2}
          +hR2 = {geapp(f"{enc}(l1, l2, q)", "R", "hR")}
          {nm}(q, x, {args(LC, os=os2, pos=pos2)}, hw2, {pl}, {hB2}, hO, {K_.nm}.S(x, {args(ALL + c2, **vals)}, {stv}))
'''
    g = RSx("x", eb, "St.tsem(ts, os)", "Hb.tsa(ts, pos)", "R")
    w(f'''def {nm}(+ts: List<&2, St.Tk>, -x: D.Cd, {params(LC + H("ts", "os", "pos"))}, h: {STx("x", cnt("Hb.lent(ts)"), "os", "pos", ap(f"{enc}(l1, l2, ts)", "R"))}) -> {g}:
  match ts:
    case Nil{{}}:
      {base_}
    case Con{{+t, +q}}:
      match t:
        case St.TL{{+b}}:
{case("Con{b, os}", "(pos + 1 : U32)", "Hb.tkL(l1, b)", L.a, cnt("Hb.lent(q)"), L)}        case St.TC{{+lc, +lx, +dc, +dx}}:
{case(REP, f"(pos + {LEN} : U32)", "Hb.tkC(l1, l2, lc, lx, dc, dx, os)", ENC, cnt("Hb.lent(q)"), C)}
''')
loop("LOOPK", "Wc.tswl", "Wc.enctl", "False{}", [], f"NIL(x, {args(ALL)}, os, pos, R, hR, h)", lambda z: z)
efa = dict(p="m", hlv="hw", V2="R", hb2="hO", hR2="hR")
loop("LOOPE", "Hb.tsw", "St.encts", "True{}", [("m", N)], f"EF.S(x, {args(ALL + [c for c in Z.C if c[0] != 'f'], **efa)}, h)", lambda z: f"Nat.add({z}, 1n+m)")
# ---- codes
ALLk = [c for c in ALL if c[0] != "cap"] + [("k", U)]
CDK = lambda p: CDA("1n+U32.to_nat(k)", p, "r", "G", "pos").replace("cap", "k")
Xk = f"Ln.codes(k, {BR('r')}, {GA('G')}, pos, {HS}, last)"
RK = lambda eb, ts: RSx(Xk, eb, f"St.tsem({ts}, os)", f"Hb.tsa({ts}, pos)", "R").replace("cap", "k")
akk = args(ALL, cap="k")
def top(nm, wf, enc, lp, eb, hk, ext, cnt, qk, doc):
    CC = ALLk + [("r", "Hb.RS"), ("hi", isT("Hb.rinv(r)")), ("os", LU), ("G", BT), ("hG", isT(OK("G", "os"))), ("pos", U), ("R", LB), ("hR", R128("R")), ("hv", eq("Hb.rview(rs, E, r)", ap(f"{enc}(l1, l2, ts)", "R"), LB)), ("hw", isT(f"{wf}(ts, l1, l2, os)")), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hB", HBt("os")), ("hO", lt(f"15n+{ln('St.tsem(ts, os)')}", BD))] + hk
    w(f'''# {doc}
def {nm}(+ts: List<&2, St.Tk>, {params(CC)}) -> {RK(eb, "ts")}:
  +q : {eq("U32.to_nat(k)", cnt, N)} = {qk}
  {lp}(ts, {Xk}, {akk}, {ext}os, pos, R, hR, hw, hP, hB, hO, (LA{{r, G}}, (1n+U32.to_nat(k), ({chain(CDT, Xk, ("{==}", CDK("U32.to_nat(k)")), (cong(N, CDT, "z => " + CDK("z"), "U32.to_nat(k)", cnt, "q"), CDK(cnt)))}, (Nt.lt.rw({cnt}, U32.to_nat(k), 1n+U32.to_nat(k), {sym(N, "U32.to_nat(k)", cnt, "q")}, Nt.lt.self(U32.to_nat(k))), (hG, (hi, hv)))))))

''')
top("FCK", "Wc.tswl", "Wc.enctl", "LOOPK", "False{}", [("hk", eq("U32.to_nat(k)", "Hb.lent(ts)", N))], "", "Hb.lent(ts)", "hk", "Exported: as many symbols as tokens")
mm = "Nat.sub(U32.to_nat(k), 1n+Hb.lent(ts))"
top("FCE", "Hb.tsw", "St.encts", "LOOPE", "True{}", [("hk", lt("Hb.lent(ts)", "U32.to_nat(k)"))], mm + ", ", f"Nat.add(Hb.lent(ts), 1n+{mm})",
    sym(N, f"Nat.add(Hb.lent(ts), 1n+{mm})", "U32.to_nat(k)", tr(N, f"Nat.add(Hb.lent(ts), 1n+{mm})", f"1n+Nat.add(Hb.lent(ts), {mm})", "U32.to_nat(k)", f"Arr.C4.Nat.add_succ(Hb.lent(ts), {mm})", f"Rd.add.sub(1n+Hb.lent(ts), U32.to_nat(k), hk)")), "Exported: the tokens and the end of block")
