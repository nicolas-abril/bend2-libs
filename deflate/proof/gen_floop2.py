# refilling, leaving, entering
# CYC: Array.get's masked word (amod's GET), fviewc's RFc / INc / OUTc
MSK = lambda i: f"U32.to_nat(U32.and({i}, U32.sub(Arr.AR.A.pow(d), 1)))"
def cyx(t, subs):
    for a, b in subs:
        assert a in t, a
        t = t.replace(a, b)
    return t
def dematch(t, nm, hn):  # CYC: the hypothesis is the WF alone, named hn (no Sigma to open)
    i = t.index(f"def {nm}(")
    j = t.index("\n\n", i)
    d_ = t[i:j]
    a = d_.index("  match h:\n")
    b = d_.index("\n", d_.index("    case (+hq, +", a)) + 1
    body = "\n".join(l[4:] if l.startswith("      ") else l for l in d_[b:].split("\n"))
    return t[:i] + d_[:a].replace(" h: ", f" {hn}: ", 1) + body + t[j:]
RL = lambda v, c: f"F.refill({A_}, {', '.join(Wp(v))}, {c})"
wcon = lambda a, b, c, d_: f"WS{{{a}, {b}, {c}, {d_}}}"
w3 = [("w", "WS"), ("V", LB)]
RFR = f"Sigma<&2, &2, WS, v => {sig([eq(RL('w', 'U32.is_lt(wbc(w), 32)'), RfO('v'), 'F.Rf'), F32('v'), WF('v', 'V')])}>"
at_ = "Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(wip(w)))"
if CYC: at_ = f"Arr.AR.A.at(d, Pk.packr(d, rs), {MSK('wip(w)')})"
ip, lo, hi, bc = Wp("w")
NW = wcon(f"({ip} + 1 : U32)", f"U32.or({lo}, U32.shln({at_}, U32.to_nat({bc})))", f"U32.shrn(U32.shr({at_}), U32.to_nat((31 - {bc} : U32)))", f"({bc} + 32 : U32)")
got = f"F.rf_got(Array.get(U32, {A_}, {ip}), {ip}, {lo}, {bc})"
got2 = f"F.rf_got(({A_}, {at_}), {ip}, {lo}, {bc})"
w(f'''# Refilling
# ---------
def RFX.t({params(RC + w3)}, +hc: {isT("U32.is_lt(wbc(w), 32)")}, +h32: {lt(f"U32.to_nat({bc})", "32n")}, h: {sig([lt(f"U32.to_nat({ip})", "Arr.AR.P2(d)"), WF(NW, "V")])}) -> {RFR}:
  match h:
    case (+hq, +hw):
      +q1 : {eq(RL("w", "U32.is_lt(wbc(w), 32)"), RfO(NW), "F.Rf")} = {chain("F.Rf", RL("w", "U32.is_lt(wbc(w), 32)"), (cong(BO, "F.Rf", "z => " + RL("w", "z"), "U32.is_lt(wbc(w), 32)", "True{}", "hc"), got),
        (cong("Array<U32> & U32", "F.Rf", f"z => F.rf_got(z, {ip}, {lo}, {bc})", f"Array.get(U32, {A_}, {ip})", f"({A_}, {at_})", f"Fo.GET(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), {ip}, U32.to_nat({ip}), {{==}}, hq)"), got2), ("{==}", RfO(NW)))}
      +q2 : {isF(f"Nat.is_lt(U32.to_nat(({bc} + 32 : U32)), 32n)")} = {chain(BO, f"Nat.is_lt(U32.to_nat(({bc} + 32 : U32)), 32n)", (cong(N, BO, "z => Nat.is_lt(z, 32n)", f"U32.to_nat(({bc} + 32 : U32))", f"Nat.add(U32.to_nat({bc}), 32n)", f"Fv.C32.u({bc}, U32.to_nat({bc}), {{==}}, h32)"), f"Nat.is_lt(Nat.add(U32.to_nat({bc}), 32n), 32n)"), (f"Nt.le.nlt(32n, Nat.add(U32.to_nat({bc}), 32n), Nt.le.addl(U32.to_nat({bc}), 32n))", "False{}"))}
      ({NW}, (q1, (q2, hw)))

def RFX.c(c: Bool, {params(RC + w3)}, +hR: {R128("V")}, h: {WF("w", "V")}, +hc: {eq("U32.is_lt(wbc(w), 32)", "c", BO)}) -> {RFR}:
  match c:
    case True{{}}:
      +h32 = Nt.u.lt({bc}, 32, hc)
      RFX.t({args(RC + w3)}, hc, h32, Fv.RF(d, h2, rs, hl, E, hEd, {ip}, {lo}, {hi}, {bc}, V, h32, hR, h))
    case False{{}}:
      (w, ({cong(BO, "F.Rf", "z => " + RL("w", "z"), "U32.is_lt(wbc(w), 32)", "False{}", "hc")}, (Nt.u.nlt({bc}, 32, hc), h)))

# 32 bits or more after a refill, the same view
def RFX({params(RC + w3)}, +hR: {R128("V")}, h: {WF("w", "V")}) -> {RFR}:
  RFX.c(U32.is_lt(wbc(w), 32), {args(RC + w3)}, hR, h, {{==}})

''')
if CYC:
    o[-1] = cyx(o[-1], [(f"Fo.GET(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), {ip}, U32.to_nat({ip}), {{==}}, hq)", f"Am.GET(d, {A_}, Pk.packr(d, rs), {{==}}, Pk.packr.perf(d, rs), hd, {ip})"),
        (f"Fv.RF(d, h2, rs, hl, E, hEd, ", f"Fc.RFc(d, hd, rs, hl, E, {HEU}, "), (f"h: {sig([lt(f'U32.to_nat({ip})', 'Arr.AR.P2(d)'), WF(NW, 'V')])}", "h: " + WF(NW, 'V'))])
    o[-1] = dematch(o[-1], "RFX.t", "hw")
# ---- leaving
FS = lambda st, r, os, pos, len_, p: f"F.fl_stop({st}, {BR(r)}, {TB(1)[0]}, {TB(1)[1]}, {T1}, {TB(2)[0]}, {TB(2)[1]}, {T2}, {TA(os)}, cap, {pos}, {len_}, last, {p})"
FSo = lambda st, r, out, pos, len_, p: f"F.fl_stop({st}, {BR(r)}, {TB(1)[0]}, {TB(1)[1]}, {T1}, {TB(2)[0]}, {TB(2)[1]}, {T2}, {out}, cap, {pos}, {len_}, last, {p})"
XC = [("w", "WS"), ("G", LU), ("os", LU), ("pos", U), ("st", U), ("len", U), ("p", N), ("V", LB)]
XX = OUTf(f"F.Fe{{{Fz('w', GA('G', 'os'), 'pos', 'st', 'len')}, p}}")
XR = f"Sigma<&2, &2, Hb.RS, r => {sig([eq(XX, FS('st', 'r', 'os', 'pos', 'len', 'p'), FLT), isT('Hb.rinv(r)'), eq('Hb.rview(rs, E, r)', 'V', LB)])}>"
R_ = f"U32.to_nat(Fv.rO({bc}))"
bp_ = f"(U32.shln({ip}, 2n) - Fv.kO({bc}) : U32)"
bf_ = f"U32.and({lo}, Rd.mask({R_}))"
OTT = f"Sigma<&2, &2, Nat, P => {sig([eq(f'U32.to_nat({bp_})', 'P', N), eq(f'U32.shrn({bf_}, {R_})', '0', U), lt(R_, '32n'), eq(ap(f'S.bitsn({R_}, {bf_})', 'Fv.byt(rs, E, P)'), 'V', LB)])}>"
OH = [("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hb", lt(f"15n+{ln('os')}", BD)), ("hG", lt(ln("G"), "16n"))]
RR = f"Hb.RS{{{bp_}, {bf_}, Fv.rO({bc}), P, {R_}}}"
w(f'''# Leaving
# -------
# fl_out: a plain reader of the same view, the garbage wiped
def EXIT.a({params(ALL + XC + OH)}, h: {OTT}) -> {XR}:
  match h:
    case (+P, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +r3):
              match r3:
                case (+q3, +q4):
                  ({RR}, ({chain(FLT, XX, ("{==}", FSo("st", RR, f"F.wipe({GA('G', 'os')}, pos)", "pos", "len", "p")), (cong(AU, FLT, "z => " + FSo("st", RR, "z", "pos", "len", "p"), f"F.wipe({GA('G', 'os')}, pos)", TA("os"), "Fo.WIPE(e, he, h2e, os, G, pos, hP, hb, hG)"), FS("st", RR, "os", "pos", "len", "p")))}, (Hb.ri.mk({RR}, q1, {{==}}, q2, Nt.lt.succ({R_}, 32n, q3)), q4)))

def EXIT({params(ALL + XC + OH)}, +hR: {R128("V")}, h: {WF("w", "V")}) -> {XR}:
  EXIT.a({args(ALL + XC + OH)}, Fv.OUT(d, h2, rs, hl, E, hEd, {ip}, {lo}, {hi}, {bc}, V, hR, h))

''')
if CYC:
    o[-1] = cyx(o[-1], [("Fv.OUT(d, h2, rs, hl, E, hEd, ", "Fc.OUTc(dE, hdE, d, rs, E, hEd, ")])
for s_ in (1, 2, 3):
    z = f"F.Fz{{a, ip, lo, hi, bc, t1, t2, o, pos, {s_}, len}}"
    w(f'''def LPS{s_}(p: Nat, -a: {AU}, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -t1: {AU}, -t2: {AU}, -o: {AU}, +pos: U32, +len: U32) -> {eq(f"F.fz_loop(p, {z})", f"F.Fe{{{z}, p}}", "F.Fe")}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      {{==}}

''')
# ---- entering
EN_ = f"Sigma<&2, &2, WS, w => {sig([eq(CDA('1n+f', '1n+p', 'r', 'os', 'pos'), CDB('f', '1n+p', 'w', '[]', 'os', 'pos'), CDT), WF('w', 'V')])}>"
rp, rb, rc = "Hb.rpos(r)", "Hb.rbuf(r)", "Hb.rcnt(r)"
iq = f"U32.shrn({rp}, 2n)"; s8 = f"U32.shln(U32.and({rp}, 3), 3n)"
aI = f"Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat({iq}))"
if CYC: aI = f"Arr.AR.A.at(d, Pk.packr(d, rs), {MSK(iq)})"
NI = wcon(f"({iq} + 1 : U32)", f"U32.or({rb}, U32.shln(U32.shrn({aI}, U32.to_nat({s8})), U32.to_nat({rc})))", f"U32.shrn(U32.shr(U32.shrn({aI}, U32.to_nat({s8}))), U32.to_nat((31 - {rc} : U32)))", f"(({rc} + 32) - {s8} : U32)")
TRY = lambda c: LPx("f", f"F.fl_try({c}, 1n+p, {A_}, {rp}, n, {rb}, {rc}, {HS}, {TA('os')}, cap, pos, last)")
FIN = lambda g: LPx("f", f"F.fl_in({g}, 1n+p, {rp}, n, {rb}, {rc}, {HS}, {TA('os')}, cap, pos, last)")
EC = [("f", N), ("p", N), ("r", "Hb.RS"), ("os", LU), ("pos", U), ("V", LB)]
w(f'''# Entering
# --------
def ENT.a({params(ALL + EC)}, +hc: {isT(f"U32.is_lt({rc}, 32)")}, h: {sig([lt(f"U32.to_nat({iq})", "Arr.AR.P2(d)"), WF(NI, "V")])}) -> {EN_}:
  match h:
    case (+hq, +hw):
      ({NI}, ({chain(CDT, CDA("1n+f", "1n+p", "r", "os", "pos"), ("{==}", TRY(f"U32.is_lt({rc}, 32)")), (cong(BO, CDT, "z => " + TRY("z"), f"U32.is_lt({rc}, 32)", "True{}", "hc"), TRY("True{}")), ("{==}", FIN(f"Array.get(U32, {A_}, {iq})")),
        (cong("Array<U32> & U32", CDT, "z => " + FIN("z"), f"Array.get(U32, {A_}, {iq})", f"({A_}, {aI})", f"Fo.GET(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), {iq}, U32.to_nat({iq}), {{==}}, hq)"), FIN(f"({A_}, {aI})")), ("{==}", CDB("f", "1n+p", NI, "[]", "os", "pos")))}, hw))

# fl_in: the loop's reader of the same view
def ENT({params(ALL + EC)}, +hi: {isT("Hb.rinv(r)")}, +hv: {eq("Hb.rview(rs, E, r)", "V", LB)}, +hR: {R128("V")}, +hc: {isT(f"U32.is_lt({rc}, 32)")}) -> {EN_}:
  +hC = Hb.ri.C(r, hi)
  ENT.a({args(ALL + EC)}, hc, Fv.IN(d, h2, rs, hl, E, hEd, {rp}, {rb}, {rc}, Hb.rP(r), Hb.rC(r), V, Hb.ri.P(r, hi), hC, Hb.ri.z(r, hi), {tr(BO, lt("Hb.rC(r)", "32n").split(" == ")[0][1:], lt(f"U32.to_nat({rc})", "32n").split(" == ")[0][1:], "True{}", cong(N, BO, "z => Nat.is_lt(z, 32n)", "Hb.rC(r)", f"U32.to_nat({rc})", sym(N, f"U32.to_nat({rc})", "Hb.rC(r)", "hC")), f"Nt.u.lt({rc}, 32, hc)")}, hv, hR))

''')
if CYC:
    o[-1] = cyx(o[-1], [(f"Fo.GET(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), {iq}, U32.to_nat({iq}), {{==}}, hq)", f"Am.GET(d, {A_}, Pk.packr(d, rs), {{==}}, Pk.packr.perf(d, rs), hd, {iq})"),
        (f"Fv.IN(d, h2, rs, hl, E, hEd, ", f"Fc.INc(d, hd, rs, hl, E, {HEU}, "), (f"h: {sig([lt(f'U32.to_nat({iq})', 'Arr.AR.P2(d)'), WF(NI, 'V')])}", "h: " + WF(NI, 'V'))])
    o[-1] = dematch(o[-1], "ENT.a", "hw")
