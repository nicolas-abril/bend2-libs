# the steps every token takes, the literal and the end of block
def prj(xs, i, h):
    cj = lambda ys: ys[0] if len(ys) == 1 else f"Bool.and({ys[0]}, {cj(ys[1:])})"
    if len(xs) == 1: return h
    if i == 0: return f"Arr.BP.and.l({xs[0]}, {cj(xs[1:])}, {h})"
    return prj(xs[1:], i - 1, f"Arr.BP.and.r({xs[0]}, {cj(xs[1:])}, {h})")
tkw = lambda v, t: wcon(Wp(v)[0], f"F.fun({Wp(v)[1]}, {Wp(v)[2]}, {t})", f"U32.shrn({Wp(v)[2]}, U32.to_nat({t}))", f"({Wp(v)[3]} - {t} : U32)")
VC = [("rs", LU), ("E", N), ("v", "WS")]
TKC = VC + [("t", U), ("T", N), ("a", LB), ("V", LB), ("ht", eq("U32.to_nat(t)", "T", N)), ("hT", lt("T", "32n")), ("ha", eq(bl("a"), "T", N)), ("h32", F32("v")), ("hR", R128("V")), ("!h", WF("v", ap("a", "V")))]
bv = "U32.to_nat(wbc(v))"
nlt = lambda T, hT: f"Nt.le.nlt({T}, {bv}, Nt.lt.le2({T}, 32n, 1n+{bv}, {hT}, Nt.lt.succ(32n, 1n+{bv}, Nt.ge.lt({bv}, 32n, h32))))"
TSC = [("dl", N), ("Lt", BT), ("l", LN), ("nU", U), ("Q", N), ("hQ", eq("S.p2(15n)", "Q", N)), ("ht", isT("Hb.tbv(dl, Lt, l, nU, Q)")), ("s", N), ("hs", isT("Hb.live(l, s)"))]
nth = "S.nth(l, s)"; hb_ = "S.hbits(l, s)"
w(f'''# Taking bits
# -----------
def TKW({params(TKC)}) -> {WF(tkw("v", "t"), "V")}:
  Fv.TK(rs, E, {', '.join(Wp("v"))}, t, T, Nat.sub(31n, T), ht, Rd.add.sub(T, 31n, hT), a, V, ha, {nlt("T", "hT")}, hR, h)

def LKW({params(VC)}, +a: {LB}, +V: {LB}, +hA: {lt(bl("a"), "32n")}, +h32: {F32("v")}, h: {WF("v", ap("a", "V"))}) -> {eq(f"S.bitsn({bl('a')}, wlo(v))", "a", LB)}:
  Fv.LK(rs, E, {', '.join(Wp("v"))}, a, V, Nat.sub(32n, {bl("a")}), Rd.add.sub({bl("a")}, 32n, Nt.lt.succ({bl("a")}, 32n, hA)), {nlt(bl("a"), "hA")}, h)

def N32({params(TSC)}) -> {lt(nth, "32n")}:
  Arr.BP.lt.trans({nth}, 16n, 32n, {call("Fs.SL15", TSC)}, {{==}})

# the buffer starts with the code
def CBUF({params(TSC + VC)}, +V: {LB}, +h32: {F32("v")}, h: {WF("v", ap(hb_, "V"))}) -> {eq(f"S.bitsn({nth}, wlo(v))", hb_, LB)}:
  {tr(LB, f"S.bitsn({nth}, wlo(v))", f"S.bitsn({bl(hb_)}, wlo(v))", hb_, cong(N, LB, "z => S.bitsn(z, wlo(v))", nth, bl(hb_), sym(N, bl(hb_), nth, "Fs.BHL(l, s)")), f"LKW(rs, E, v, {hb_}, V, Nt.lt.rw({bl(hb_)}, {nth}, 32n, Fs.BHL(l, s), {call('N32', TSC)}), h32, h)")}

''')
SCa = lambda i, s, hs: f"dl{i}, Lt{i}, l{i}, nU{i}, Q, hQ, ht{i}, {s}, {hs}"
def FL0D():
    w(f'''# no symbols left, or the end of block taken
def FL0(f: Nat, -c: D.Cd) -> {eq("F.fl_loop(f, F.Fl{c, 0n})", "c", CDT)}:
  match f:
    case 0n:
      {{==}}
    case 1n+(+g):
      {{==}}

def FLD(f: Nat, p: Nat, -i: D.Inf, -h: D.Hs) -> {eq("F.fl_loop(f, F.Fl{D.Cd{i, h, True{}}, p})", "D.Cd{i, h, True{}}", CDT)}:
  match f p:
    case 0n q:
      {{==}}
    case 1n+(+g) 0n:
      {{==}}
    case 1n+(+g) 1n+(+q):
      FL0(g, D.Cd{{i, h, True{{}}}})

''')
FL0D()
RDA = "d, hd, h2, rs, hl, n, hn, E, hEd"
# CYC: the slow reader's lemmas (hblock's g versions, any E below Bd(dE)) on
# the input list's view V2r, moved there and back by fnear (XF / XB)
RDAg = "d, hd, dE, hdE, rs, hl, n, hn, E, hEd"
V2r = "S.app(Y, Fv.byt(@RS@, E, B0))"
NRB = [("Y", LB), ("eY", eq("V2", f"S.app(Y, Fv.byt({LCY}, E, B0))", LB)), ("hY", lt("32n", "S.blen(Y)"))]
FNA = "d, rs, E, B0, hBd, hBE"
def emitDc(k, ctx, V, hvr, lemmas, mk, r2, ret, pre=""):
    # k.D opens the near view; k.Dy runs the slow step on the input's view
    c0 = [c for c in ctx if c[0] != "hN"]
    a_ = mk(V2r, "hR2r", "hvr")
    eqn, inn, vn, eqx = lemmas
    vp = f"Fn.XBa({FNA}, {r2}, {inn}({a_}), V2, Y, eY, hY, {vn}({a_}))"
    w(f"""def {k.nm}.Dy({params(c0 + RTY("r", V) + NRB)}) -> {k.G(CSX("r", "p"))}:
  +hvr = {hvr}
  +hR2r = Fn.RLX({LCY}, @RS@, E, B0, Y, V2, eY, hR2)
{pre}  {k.emitD(r2, f"{eqn}({a_}{eqx})", f"{inn}({a_})", vp, ret)}

def {k.nm}.D({params(ctx + RTY("r", V))}) -> {k.G(CSX("r", "p"))}:
  match hN:
    case (+Y, +r1):
      match r1:
        case (+eY, +hY):
          {k.nm}.Dy({args(c0)}, r, hi, hv, Y, eY, hY)

""")
TB2a = "dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2"
FREF = lambda x, G, os, pos: f"F.fz_ref({x}, {T1}, {T2}, {GA(G, os)}, {pos})"
RTY = lambda r, V: [("r", "Hb.RS"), ("hi", isT("Hb.rinv(r)")), ("hv", eq("Hb.rview(rs, E, r)", V, LB))]
CSX = lambda r, p: LPx("f", f"F.Fl{{D.code_stepc({INF(r, 'os', 'pos')}, {HS}), {p}}}")
class Kind:
    # nm; KX extra context; a the token's bits; tok: None for the end of block, else (os2, pos2); bound on the output
    def __init__(k, nm, KX, a, tok, bnd):
        k.nm, k.KX, k.a, k.tok = nm, KX, a, tok
        k.V = ap(a, "V2")
        k.os2, k.pos2 = tok or ("os", "pos")
        k.C = [("f", N), ("p", N), ("os", LU), ("pos", U)] + KX + [("V2", LB), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hb2", lt(f"15n+{ln(k.os2)}", BD)), ("hR2", R128("V2"))]
        if CYC: k.C.append(("hN", NRV("V2")))
        k.hf = [("hf", lt("p", "f"))] if tok else []
        if CYC and tok: k.hf.append(("hF", lt("f", "1n+U32.to_nat(cap)")))
    def G(k, x): return STx(x, "p", k.os2, k.pos2, "V2") if k.tok else RSx(x, "True{}", k.os2, k.pos2, "V2")
    def tr(k, x, y, q, h): return STtr(x, y, "p", k.os2, k.pos2, "V2", q, h) if k.tok else RStr(x, y, "True{}", k.os2, k.pos2, "V2", q, h)
    def ca(k, **kw): return args(ALL + k.C, **kw)
    def emitD(k, r2, eqp, ip_, vp, ret):  # code_step from a plain reader: new reader, proofs of the step, rinv, rview
        x = CSX("r", "p")
        if k.tok:
            body = f"(LA{{{r2}}}, (f, ({cong(CDT, CDT, 'z => ' + LPx('f', 'F.Fl{z, p}'), f'D.code_stepc({INF(chr(114), chr(111)+chr(115), chr(112)+chr(111)+chr(115))}, {HS})', ret, eqp)}, (hf, {HFW(f"Nt.lt.succ(f, 1n+U32.to_nat(cap), hF)", f"({ip_}, {vp})")}))))"
        else:
            body = f"({r2}, ({chain(CDT, x, (cong(CDT, CDT, 'z => ' + LPx('f', 'F.Fl{z, p}'), f'D.code_stepc({INF(chr(114), chr(111)+chr(115), chr(112)+chr(111)+chr(115))}, {HS})', ret, eqp), LPx('f', 'F.Fl{%s, p}' % ret)), (f'FLD(f, p, {INF(r2, k.os2, k.pos2)}, {HS})', ret))}, ({ip_}, {vp})))"
        return body
    def emit(k, hG1):
        nm = k.nm; ctx = ALL + k.C + k.hf; a_ = args(ctx)
        hb = k.hb
        # X: out of the loop at a miss
        xc = [("w", "WS"), ("G", LU)]
        xr = XR.replace("len", "\0")
        def XRs(st, len_, V): return f"Sigma<&2, &2, Hb.RS, r => {sig([eq(OUTf(f'F.Fe{{{Fz(chr(119), GA(chr(71), chr(111)+chr(115)), chr(112)+chr(111)+chr(115), st, len_)}, p}}'), FS(st, 'r', 'os', 'pos', len_, 'p'), FLT), isT('Hb.rinv(r)'), eq('Hb.rview(rs, E, r)', V, LB)])}>"
        k.XRs = XRs
        XF = OUTf(f"F.Fe{{{Fz('w', GA('G', 'os'), 'pos', '2', '0')}, p}}")
        w(f'''def {nm}.X({params(ctx + xc)}, h: {XRs("2", "0", k.V)}) -> {k.G(LPx("f", XF))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+hi, +hv):
              {k.tr(LPx("f", XF), CSX("r", "p"), cong(FLT, CDT, "z => " + LPx("f", "z"), XF, FS("2", "r", "os", "pos", "0", "p"), "q1"), f"{nm}.D({a_}, r, hi, hv)")}

''')
        k.body()
        lhs = lambda x: LP("f", "p", FREF(x, "G", "os", "pos"))
        w(f'''def {nm}.R({params(ctx + xc)}, +hG: {lt(ln("G"), "16n")}, h: {RFR.replace(", V)", f", {k.V})") if False else RFRv("w", k.V)}) -> {k.G(lhs(RL("w", "U32.is_lt(wbc(w), 32)")))}:
  match h:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+h32, +hw_):
              {k.tr(lhs(RL("w", "U32.is_lt(wbc(w), 32)")), lhs(RfO("v")), cong("F.Rf", CDT, "z => " + lhs("z"), RL("w", "U32.is_lt(wbc(w), 32)"), RfO("v"), "q1"), f"{nm}.B({a_}, v, G, hG, h32, hw_)")}

# from inside the loop
def {nm}.W({params(ctx + xc)}, +hG: {lt(ln("G"), "16n")}, h: {WF("w", k.V)}) -> {k.G(CDB("f", "1n+p", "w", "G", "os", "pos"))}:
  {nm}.R({a_}, w, G, hG, RFX({args(RC)}, w, {k.V}, {k.hR1}, h))

def {nm}.E({params(ctx + [("r", "Hb.RS")])}, h: {ENv(k.V)}) -> {k.G(CDA("1n+f", "1n+p", "r", "os", "pos"))}:
  match h:
    case (+w, +r1):
      match r1:
        case (+q1, +hw_):
          {k.tr(CDA("1n+f", "1n+p", "r", "os", "pos"), CDB("f", "1n+p", "w", "[]", "os", "pos"), "q1", f"{nm}.W({a_}, w, [], {{==}}, hw_)")}

def {nm}.Ac(c: Bool, {params(ctx + RTY("r", k.V))}, +hc: {eq(f"U32.is_lt({rc}, 32)", "c", BO)}) -> {k.G(CDA("1n+f", "1n+p", "r", "os", "pos"))}:
  match c:
    case True{{}}:
      {nm}.E({a_}, r, ENT({args(ALL)}, f, p, r, os, pos, {k.V}, hi, hv, {k.hR1}, hc))
    case False{{}}:
      {k.tr(CDA("1n+f", "1n+p", "r", "os", "pos"), CSX("r", "p"), chain(CDT, CDA("1n+f", "1n+p", "r", "os", "pos"), ("{==}", TRY(f"U32.is_lt({rc}, 32)")), (cong(BO, CDT, "z => " + TRY("z"), f"U32.is_lt({rc}, 32)", "False{}", "hc"), TRY("False{}")), ("{==}", CSX("r", "p"))), f"{nm}.D({a_}, r, hi, hv)")}

''')
        c2 = [c for c in k.C if c[0] != "f"]
        # CYC: a token's step from a plain reader with fuel f <= 1 + cap
        hFA = f"+hF: {lt('f', '2n+U32.to_nat(cap)')}, " if CYC and len(k.hf) > 1 else ""
        w(f'''# from a plain reader
def {nm}.A(+f: Nat, {params(ALL + c2)}, +hf: {lt("1n+p", "f")}, {hFA}{params(RTY("r", k.V))}) -> {k.G(CDA("f", "1n+p", "r", "os", "pos"))}:
  match f:
    case 0n:
      Nt.clash.lt0({k.G(CDA("0n", "1n+p", "r", "os", "pos"))}, 1n+p, hf)
    case 1n+(+g):
      {nm}.Ac(U32.is_lt({rc}, 32), {k.ca(f="g")}{", hf" if k.tok else ""}{", hF" if hFA else ""}, r, hi, hv, {{==}})

# from any state
def {nm}.S(-x: D.Cd, {params(ALL + c2)}, h: {STx("x", "1n+p", "os", "pos", k.V)}) -> {k.G("x")}:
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
                      match r4:
                        case (+hi, +hv):
                          {k.tr("x", CDA("f", "1n+p", "r", "os", "pos"), "q1", f"{nm}.A(f, {args(ALL + c2)}, hf, {'hF, ' if hFA else ''}r, hi, hv)")}
        case LB{{+w, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hG, +hw_):
                          {k.tr("x", CDB("f", "1n+p", "w", "G", "os", "pos"), "q1", f"{nm}.W({a_}, w, G, hG, hw_)")}

''')
def RFRv(v0, V): return f"Sigma<&2, &2, WS, v => {sig([eq(RL(v0, f'U32.is_lt(wbc({v0}), 32)'), RfO('v'), 'F.Rf'), F32('v'), WF('v', V)])}>"
def ENv(V): return f"Sigma<&2, &2, WS, w => {sig([eq(CDA('1n+f', '1n+p', 'r', 'os', 'pos'), CDB('f', '1n+p', 'w', '[]', 'os', 'pos'), CDT), WF('w', V)])}>"
def geapp(a, b, h): return tr(BO, f"Nat.is_lt({bl(ap(a, b))}, 128n)", f"Nat.is_lt(Nat.add({bl(a)}, {bl(b)}), 128n)", "False{}", cong(N, BO, "z => Nat.is_lt(z, 128n)", bl(ap(a, b)), f"Nat.add({bl(a)}, {bl(b)})", f"RB.app.len({a}, {b})"), f"Hb.ge.add({bl(a)}, {bl(b)}, 128n, {h})")
LOOK = lambda e, v, G: LP("f", "p", f"F.fz_look({e}, {A_}, {', '.join(Wp(v))}, {T2}, {GA(G, 'os')}, pos)")
PA = "Array<U32> & U32"
LUt = lambda i, s: f"Arr.AR.A.at(dl{i}, Lt{i}, {s})"
EVt = lambda c, i, s, dist: f"Fs.EV({c}, dl{i}, Lt{i}, l{i}, {dist}, {s})"
HTt = lambda i, s, dist: f"Fs.HT(l{i}, nU{i}, {dist}, {s})"
xcv = [("v", "WS"), ("G", LU), ("hG", lt(ln("G"), "16n")), ("h32", F32("v"))]
def lookup(k, s, hs, V2, c, R):  # LOOK chain to the entry (c True) or the miss
    st = [("{==}", LOOK(f"Array.get(U32, {T1}, wlo(v))", "v", "G")),
          (cong(PA, CDT, "z => " + LOOK("z", "v", "G"), f"Array.get(U32, {T1}, wlo(v))", f"({T1}, {EVt(HTt(1, s, 'False{}'), 1, s, 'False{}')})", f"Fs.TE({SCa(1, s, hs)}, False{{}}, wlo(v), hbuf)"), LOOK(f"({T1}, {EVt(HTt(1, s, 'False{}'), 1, s, 'False{}')})", "v", "G")),
          (cong(BO, CDT, "z => " + LOOK(f"({T1}, {EVt('z', 1, s, 'False{}')})", "v", "G"), HTt(1, s, "False{}"), c, "hc"), LOOK(f"({T1}, {EVt(c, 1, s, 'False{}')})", "v", "G"))]
    if c == "True{}":
        st.append((cong(U, CDT, "z => " + LOOK(f"({T1}, Fs.EN(z, {LUt(1, s)}))", "v", "G"), f"D.rich(False{{}}, Hb.SV(l1, {s}))", R, "er"), LOOK(f"({T1}, Fs.EN({R}, {LUt(1, s)}))", "v", "G")))
    else:
        fz = Fz("v", GA("G", "os"), "pos", "2", "0")
        st += [("{==}", LP("f", "p", fz)), (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"F.fz_loop(p, {fz})", f"F.Fe{{{fz}, p}}", f"LPS2(p, {A_}, {', '.join(Wp('v'))}, {T1}, {T2}, {GA('G', 'os')}, pos, 0)"), LPx("f", OUTf(f"F.Fe{{{fz}, p}}")))]
    return st
def Bc(k, s, hs, V, hV, R, er, hit):  # the body of nm.Bc: match c
    nm = k.nm; ctx = ALL + k.C + k.hf; a_ = args(ctx)
    x0 = LP("f", "p", FREF(RfO("v"), "G", "os", "pos"))
    miss = lookup(k, s, hs, V, "False{}", R)
    w(f'''def {nm}.Bc(c: Bool, {params(ctx + xcv)}, +h: {WF("v", k.V)}, +hbuf: {eq(f"S.bitsn(S.nth(l1, {s}), wlo(v))", f"S.hbits(l1, {s})", LB)}, +hc: {eq(HTt(1, s, "False{}"), "c", BO)}) -> {k.G(x0)}:
  match c:
    case True{{}}:
{hit}
    case False{{}}:
      {k.tr(x0, miss[-1][1], chain(CDT, x0, *miss), f"{nm}.X({a_}, v, G, EXIT({args(ALL)}, v, G, os, pos, 2, 0, p, {k.V}, hP, {k.hb}, hG, {k.hR1}, h))")}

def {nm}.B({params(ctx + xcv)}, +h: {WF("v", k.V)}) -> {k.G(x0)}:
  {k.Bb()}

''')
# ================ literal
sb_ = "U32.to_nat(b)"
TKL = [f"U32.is_eq(U32.shrn(b, 8n), 0)", f"Nat.is_lt({sb_}, 256n)", f"Hb.live(l1, {sb_})"]
wl = [prj(TKL, i, "hw") for i in range(3)]
L = Kind("LT", [("b", U), ("hw", isT("Hb.tkL(l1, b)"))], f"S.hbits(l1, {sb_})", ("Con{b, os}", "(pos + 1 : U32)"), None)
L.hb = f"Tb.lt.pred(15n+{ln('os')}, {BD}, hb2)"
L.hR1 = geapp(L.a, "V2", "hR2")
tla = f"{TB2a}, {RDA}, r, hi, e, he, h2e, os, pos, hP, cap, last, b, hw, V2, hR2, hv, Nt.lt.k(15n, 1n+{ln('os')}, {BD}, hb2)"
r1t = f"Hb.rk(rs, 15n, S.nth(l1, {sb_}), r)"
if not CYC:
    w(f'''# A literal
# ---------
def {L.nm}.D({params(ALL + L.C + L.hf + RTY("r", L.V))}) -> {L.G(CSX("r", "p"))}:
  {L.emitD(r1t, f"Hb.TLc.eq({tla})", f"Hb.TL.i({tla})", f"Hb.TL.v({tla})", CDc(r1t, L.os2, L.pos2, "False{}"))}

''')
else:
    w("# A literal\n# ---------\n")
    mkl = lambda V2_, hR2_, hv_: f"{TB2a}, {RDAg}, r, hi, e, he, h2e, os, pos, hP, cap, last, b, hw, {V2_}, {hR2_}, {hv_}, Nt.lt.k(15n, 1n+{ln('os')}, {BD}, hb2)"
    emitDc(L, ALL + L.C + L.hf, L.V, f"Fn.XFa({FNA}, r, hi, {L.a}, V2, Y, eY, hY, hv)", ("Hb.TLc.eqg", "Hb.TL.ig", "Hb.TL.vg", ""), mkl, r1t, CDc(r1t, L.os2, L.pos2, "False{}"))
def litbody():
    s = sb_; lu = LUt(1, s); hs = wl[2]
    V = Wp("v")
    put = f"F.put({GA('G', 'os')}, pos, b)"
    G2 = f"Fo.pg(Pk.r4({ln('os')}), G)"
    nz = lambda o_: LP("f", "p", f"F.Fz{{{A_}, {V[0]}, F.fun({V[1]}, {V[2]}, {lu}), U32.shrn({V[2]}, U32.to_nat({lu})), ({V[3]} - {lu} : U32), {T1}, {T2}, {o_}, (pos + 1 : U32), 0, 0}}")
    x0 = LP("f", "p", FREF(RfO("v"), "G", "os", "pos"))
    st = lookup(L, s, hs, "V2", "True{}", "b")
    st += [(cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_look(({T1}, Fs.EN(b, {lu})), {A_}, {', '.join(V)}, {T2}, {GA('G', 'os')}, pos)", nz(put)[len("F.fl_loop(f, F.fl_out(F.fz_loop(p, "):].split(", 0, 0}")[0] + ", 0, 0}", f"Fs.LIT({A_}, {', '.join(V)}, {T1}, {T2}, {GA('G', 'os')}, pos, b, {lu}, hR_, hl4, Tb.ueq(U32.shrn(b, 8n), 0, {wl[0]}))"), nz(put)),
           (cong(AU, CDT, "z => " + nz("z"), put, GA(G2, "Con{b, os}"), f"Fo.PUT(e, he, h2e, os, G, pos, b, hP, Nt.M255(b, {tr(BO, 'U32.is_lt(b, 256)', f'Nat.is_lt({sb_}, 256n)', 'True{}', 'Arr.AR.u32.lt(b, 256)', wl[1])}), {L.hb}, hG)"), nz(GA(G2, "Con{b, os}")))]
    esv = f"Nt.uinj(Hb.SV(l1, {s}), b, Fs.SVN({SCa(1, s, hs)}))"
    er = tr(U, f"D.rich(False{{}}, Hb.SV(l1, {s}))", "D.rich(False{}, b)", "b", cong(U, U, "z => D.rich(False{}, z)", f"Hb.SV(l1, {s})", "b", esv), f"Hr.rich.lit(b, Arr.BP.lt.trans({sb_}, 256n, 257n, {wl[1]}, {{==}}))")
    tk = f"TKW(rs, E, v, {lu}, S.nth(l1, {s}), {L.a}, V2, Fs.LUV({SCa(1, s, hs)}), N32({SCa(1, s, hs)}), Fs.BHL(l1, {s}), h32, hR2, h)"
    hit = f'''      +er = {er}
      +hl4 = Fs.LU4({SCa(1, s, hs)})
      +hR_ = B26({sb_}, 26n, {{==}}, {wl[1]})
      (LB{{{tkw("v", lu)}, {G2}}}, (f, ({chain(CDT, x0, *st)}, (Nt.lt.succ(p, f, hf), {HFW("hF", f"(Fo.pg.len(Pk.r4({ln('os')}), G, hG), {tk})")}))))'''
    L.Bb = lambda: f"{L.nm}.Bc({HTt(1, s, 'False{}')}, {args(ALL + L.C + L.hf + xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, V2, h32, h), {{==}})"
    Bc(L, s, hs, "V2", None, "b", er, hit)
L.body = litbody
w(f'''def P2LT(+a: Nat, +e: Nat, +h: {lt("a", "e")}) -> {lt("S.p2(a)", "S.p2(e)")}:
  {chain(BO, "Nat.is_lt(S.p2(a), S.p2(e))", (cong(N, BO, "z => Nat.is_lt(z, S.p2(e))", "S.p2(a)", "Arr.AR.P2(a)", "B.p2.P2(a)"), "Nat.is_lt(Arr.AR.P2(a), S.p2(e))"), (cong(N, BO, "z => Nat.is_lt(Arr.AR.P2(a), z)", "S.p2(e)", "Arr.AR.P2(e)", "B.p2.P2(e)"), "Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(e))"), (cong("Cmp", BO, "z => Cmp.is_lt(z)", "Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(e))", "Nat.cmp(a, e)", "Nt.p2.cmp(a, e)"), "Nat.is_lt(a, e)"), ("h", "True{}"))}

def B26(+x: Nat, +m: Nat, +hm: {lt("8n", "m")}, +h: {lt("x", "256n")}) -> {lt("x", "S.p2(m)")}:
  Arr.BP.lt.trans(x, S.p2(8n), S.p2(m), h, P2LT(8n, m, hm))

''')

L.emit(None)
