# the loop
# the member's bytes so far Mo (the window's last |Mo| bytes, pos = |Mo| +
# mfl): the tokens fit them too (hMw), so every copy passes the floor
MLN = f"Nat.add({ln('Mo')}, U32.to_nat(mfl))"
MH = lambda wf, ts, os: [("Mo", LU), ("hMw", isT(f"{wf}({ts}, l1, l2, Mo)")), ("hMl", eq(ln(os), MLN, N))]
S2 = [c for c in STC if c[0] != "V"]
w(f'''# The loop
# --------
def STV(-x: D.Cd, {params(STC)}, +W: {LB}, q: {eq("V", "W", LB)}, h: STT(x, {args(STC)})) -> STT(x, {args(STC, V="W")}):
  %q : STT(x, {args(STC, V="_")})
  h

''')
NC = [("f", N), ("os", LU), ("pos", U), ("V", LB)]
XK = OUTf(f"F.Fe{{{Fz('w', GA('G', 'os'), 'pos', '0', '0')}, 0n}}")
XRK = f"Sigma<&2, &2, Hb.RS, r => {sig([eq(XK, FS('0', 'r', 'os', 'pos', '0', '0n'), FLT), isT('Hb.rinv(r)'), eq('Hb.rview(rs, E, r)', 'V', LB)])}>"
w(f'''def NIL.Y({params(ALL + NC + [("w", "WS"), ("G", LU)])}, h: {XRK}) -> {RSx(LPx("f", XK), "False{}", "os", "pos", "V")}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          (r, ({chain(CDT, LPx("f", XK), (cong(FLT, CDT, "z => " + LPx("f", "z"), XK, FS("0", "r", "os", "pos", "0", "0n"), "q1"), LPx("f", FS("0", "r", "os", "pos", "0", "0n"))), (f"FL0(f, {CDc('r', 'os', 'pos', 'False{}')})", CDc("r", "os", "pos", "False{}")))}, r2))

# no tokens left: the state's reader and output
def NIL(-x: D.Cd, {params(ALL + NC[1:])}, +hP: {eq("U32.to_nat(pos)", ln("os"), N)}, +hb: {lt(f"15n+{ln('os')}", BD)}, +hR: {R128("V")}, h: {STx("x", "0n", "os", "pos", "V")}) -> {RSx("x", "False{}", "os", "pos", "V")}:
  match h:
    case (+s, +r1):
      match s:
        case LA{{+r}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      (r, ({tr(CDT, "x", CDA("f", "0n", "r", "os", "pos"), CDc("r", "os", "pos", "False{}"), "q1", f"FL0(f, {CDc('r', 'os', 'pos', 'False{}')})")}, r4))
        case LB{{+w, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hG, +hw_):
                          {RStr("x", CDB("f", "0n", "w", "G", "os", "pos"), "False{}", "os", "pos", "V", "q1", f"NIL.Y({args(ALL)}, f, os, pos, V, w, G, EXIT({args(ALL)}, w, G, os, pos, 0, 0, 0n, V, hP, hb, hG, hR, hw_))")}

''')
def loop(nm, wf, enc, eb, ext, base, cnt):
    LC = ALL + ext + [("os", LU), ("pos", U), ("R", LB), ("hR", R128("R"))] + ([("hN", NRV("R"))] if CYC else [])
    H = lambda ts, os, pos: [("hw", isT(f"{wf}({ts}, l1, l2, {os})")), ("hP", eq(f"U32.to_nat({pos})", ln(os), N)), ("hO", lt(f"15n+{ln(f'St.tsem({ts}, {os})')}", BD)), ("hx", isT(f"St.tsx({ts})"))] + MH(wf, ts, os)
    def case(os2, pos2, wt, tokargs, a, pnext, K_, xt):
        wq = f"{wf}(q, l1, l2, {os2})"
        Mo2 = os2.replace("os", "Mo")
        wtM, wqM = wt.replace("os)", "Mo)"), f"{wf}(q, l1, l2, {Mo2})"
        if K_ is L:
            hml2 = cong(N, N, "z => 1n+z", ln("os"), MLN, "hMl")
            hmb = ""
        else:
            hml2 = tr(N, ln(os2), f"Nat.add({Lc}, {ln('os')})", f"Nat.add({ln(Mo2)}, U32.to_nat(mfl))", f"Hb.rep.len({Lc}, {Dc}, os)",
                      tr(N, f"Nat.add({Lc}, {ln('os')})", f"Nat.add(Nat.add({Lc}, {ln('Mo')}), U32.to_nat(mfl))", f"Nat.add({ln(Mo2)}, U32.to_nat(mfl))", f"Mf.MLS({Lc}, {ln('os')}, {ln('Mo')}, mfl, hMl)",
                         cong(N, N, "z => Nat.add(z, U32.to_nat(mfl))", f"Nat.add({Lc}, {ln('Mo')})", ln(Mo2), sym(N, ln(Mo2), f"Nat.add({Lc}, {ln('Mo')})", f"Hb.rep.len({Lc}, {Dc}, Mo)"))))
            hmb = f"""          +hm = Mf.MLE({DIS}, mfl, pos, {Dc}, {ln('Mo')}, EDS({ec_.rsplit(', hw, ', 1)[0]}, hw1, {args(BC_)}, hb2), {tr(N, "U32.to_nat(pos)", ln("os"), MLN, "hP", "hMl")}, HDL(l1, l2, lc, lx, dc, dx, Mo, hMw1))
"""
        V2 = ap(f"{enc}(l1, l2, q)", "R")
        hb2 = f"Nt.lt.le2(15n+{ln(os2)}, 1n+(15n+{ln(f'St.tsem(q, {os2})')}), {BD}, Hb.tsem.ge(q, {os2}), hO)"
        hb2 = f"Nt.lelt(15n+{ln(os2)}, 15n+{ln(f'St.tsem(q, {os2})')}, {BD}, Hb.tsem.ge(q, {os2}), hO)"
        c2 = [c for c in K_.C if c[0] != "f"]
        vals = dict(p=pnext, hw="hw1", hx="hx1", V2=V2, hb2="hb2", hR2="hR2")
        if CYC: vals["hN"] = f"Fn.NR.app({LCY}, E, B0, {enc}(l1, l2, q), R, hN)"
        stv = f"STV(x, {args(STC, p='1n+' + pnext, V=ap(ap(a, f'{enc}(l1, l2, q)'), 'R'))}, {ap(a, V2)}, RB.app.assoc({a}, {enc}(l1, l2, q), R), h)"
        return f'''          +hw1 = Arr.BP.and.l({wt}, {wq}, hw)
          +hw2 = Arr.BP.and.r({wt}, {wq}, hw)
          +hx1 = Arr.BP.and.l({xt}, St.tsx(q), hx)
          +hx2 = Arr.BP.and.r({xt}, St.tsx(q), hx)
          +hb2 : {lt(f"15n+{ln(os2)}", BD)} = {hb2}
          +hR2 = {geapp(f"{enc}(l1, l2, q)", "R", "hR")}
          +hMw1 = Arr.BP.and.l({wtM}, {wqM}, hMw)
          +hMw2 = Arr.BP.and.r({wtM}, {wqM}, hMw)
{hmb}          {nm}(q, x, {args(LC, os=os2, pos=pos2)}, hw2, {"PS1(os, pos, e, h2e, hP, hb2)" if K_ is L else f"ATC({ec_.rsplit(', hw, ', 1)[0]}, hw1, {args(BC_)}, hb2, pos, hP)"}, hO, hx2, {Mo2}, hMw2, {hml2}, {K_.nm}.S(x, {args(ALL + c2, **vals)}, {stv}))
'''
    g = RSx("x", eb, "St.tsem(ts, os)", "Hb.tsa(ts, pos)", "R")
    w(f'''def {nm}(+ts: List<&2, St.Tk>, -x: D.Cd, {params(LC + H("ts", "os", "pos"))}, h: {STx("x", cnt("Hb.lent(ts)"), "os", "pos", ap(f"{enc}(l1, l2, ts)", "R"))}) -> {g}:
  match ts:
    case Nil{{}}:
      {base}
    case Con{{+t, +q}}:
      match t:
        case St.TL{{+b}}:
{case("Con{b, os}", "(pos + 1 : U32)", "Hb.tkL(l1, b)", "", L.a, cnt("Hb.lent(q)"), L, "True{}")}        case St.TC{{+lc, +lx, +dc, +dx}}:
{case(REP, f"(pos + {LEN} : U32)", "Hb.tkC(l1, l2, lc, lx, dc, dx, os)", "", ENC, cnt("Hb.lent(q)"), C, "Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)))")}
''')
w(f'''def PS1(+os: {LU}, +pos: U32, {params(BC_)}, +hP: {eq("U32.to_nat(pos)", ln("os"), N)}, +hb: {lt(f"15n+{ln('Con{b, os}')}".replace(ln('Con{b, os}'), f"(1n+{ln('os')})"), BD)}) -> {eq("U32.to_nat((pos + 1 : U32))", f"1n+{ln('os')}", N)}:
  Nt.succ.gen(pos, {ln("os")}, hP, Arr.BP.lt.trans(1n+{ln("os")}, {BD}, {UP}, Nt.lt.k(15n, 1n+{ln("os")}, {BD}, hb), Lk.Bd.lt(e, h2e)))

''')
loop("LOOPK", "Wc.tswl", "Wc.enctl", "False{}", [], f"NIL(x, {args(ALL)}, os, pos, R, hP, hO, hR, h)", lambda z: z)
efa = dict(p="m", hlv="hw", V2="R", hb2="hO", hR2="hR")
loop("LOOPE", "Hb.tsw", "St.encts", "True{}", [("m", N)], f"EF.S(x, {args(ALL + [c for c in Z.C if c[0] != 'f'], **efa)}, h)", lambda z: f"Nat.add({z}, 1n+m)")
# ---- codes
ALLk = [c for c in ALL if c[0] != "cap"] + [("k", U)]
CDK = lambda p: CDA("1n+U32.to_nat(k)", p, "r", "os", "pos").replace("cap", "k")
Xk = f"F.codes(k, {BR('r')}, {TA('os')}, pos, {HS}, last)"
RK = lambda eb, ts: RSx(Xk, eb, f"St.tsem({ts}, os)", f"Hb.tsa({ts}, pos)", "R").replace("cap", "k")
akk = args(ALL, cap="k")
def top(nm, wf, enc, lp, eb, hk, ext, cnt, qk, hkf, doc):
    CC = ALLk + [("r", "Hb.RS"), ("hi", isT("Hb.rinv(r)")), ("os", LU), ("pos", U), ("R", LB), ("hR", R128("R"))] + ([("hN", NRV("R"))] if CYC else []) + [("hv", eq("Hb.rview(rs, E, r)", ap(f"{enc}(l1, l2, ts)", "R"), LB)), ("hw", isT(f"{wf}(ts, l1, l2, os)")), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hO", lt(f"15n+{ln('St.tsem(ts, os)')}", BD)), ("hx", isT("St.tsx(ts)"))] + MH(wf, "ts", "os") + hk
    w(f'''# {doc}
def {nm}(+ts: List<&2, St.Tk>, {params(CC)}) -> {RK(eb, "ts")}:
  +q : {eq("U32.to_nat(k)", cnt, N)} = {qk}
  {lp}(ts, {Xk}, {akk}, {ext}os, pos, R, hR, {"hN, " if CYC else ""}hw, hP, hO, hx, Mo, hMw, hMl, (LA{{r}}, (1n+U32.to_nat(k), ({chain(CDT, Xk, ("{==}", CDK("U32.to_nat(k)")), (cong(N, CDT, "z => " + CDK("z"), "U32.to_nat(k)", cnt, "q"), CDK(cnt)))}, (Nt.lt.rw({cnt}, U32.to_nat(k), 1n+U32.to_nat(k), {sym(N, "U32.to_nat(k)", cnt, "q")}, Nt.lt.self(U32.to_nat(k))), {HFW("Nt.lt.self(U32.to_nat(k))", "(hi, hv)")})))))

''')
top("FCK", "Wc.tswl", "Wc.enctl", "LOOPK", "False{}", [("hk", eq("U32.to_nat(k)", "Hb.lent(ts)", N))], "", "Hb.lent(ts)", "hk", None, "Exported: as many symbols as tokens (wcodes' CP)")
mm = "Nat.sub(U32.to_nat(k), 1n+Hb.lent(ts))"
top("FCE", "Hb.tsw", "St.encts", "LOOPE", "True{}", [("hk", lt("Hb.lent(ts)", "U32.to_nat(k)"))], mm + ", ", f"Nat.add(Hb.lent(ts), 1n+{mm})",
    sym(N, f"Nat.add(Hb.lent(ts), 1n+{mm})", "U32.to_nat(k)", tr(N, f"Nat.add(Hb.lent(ts), 1n+{mm})", f"1n+Nat.add(Hb.lent(ts), {mm})", "U32.to_nat(k)", f"Arr.C4.Nat.add_succ(Hb.lent(ts), {mm})", f"Rd.add.sub(1n+Hb.lent(ts), U32.to_nat(k), hk)")), None, "Exported: the tokens and the end of block (hblock's CL)")
