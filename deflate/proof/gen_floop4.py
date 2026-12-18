# ================ end of block
Z = Kind("EF", [("hlv", isT("Hb.live(l1, 256n)"))], "S.hbits(l1, 256n)", None, None)
Z.hb = "hb2"; Z.hR1 = geapp(Z.a, "V2", "hR2")
zla = f"{TB2a}, {RDA}, r, hi, e, he, h2e, os, pos, hP, cap, last, hlv, V2, hR2, hv"
r1z = "Hb.rk(rs, 15n, S.nth(l1, 256n), r)"
if not CYC:
    w(f'''# The end of block
# ----------------
def {Z.nm}.D({params(ALL + Z.C + RTY("r", Z.V))}) -> {Z.G(CSX("r", "p"))}:
  {Z.emitD(r1z, f"Hb.EBc.eq({zla})", f"Hb.EB.i({zla})", f"Hb.EB.v({zla})", CDc(r1z, "os", "pos", "True{}"))}

''')
else:
    w("# The end of block\n# ----------------\n")
    mkz = lambda V2_, hR2_, hv_: f"{TB2a}, {RDAg}, r, hi, e, he, h2e, os, pos, hP, cap, last, hlv, {V2_}, {hR2_}, {hv_}"
    emitDc(Z, ALL + Z.C, Z.V, f"Fn.XFa({FNA}, r, hi, {Z.a}, V2, Y, eY, hY, hv)", ("Hb.EBc.eqg", "Hb.EB.ig", "Hb.EB.vg", ""), mkz, r1z, CDc(r1z, "os", "pos", "True{}"))
def eobbody():
    s = "256n"; lu = LUt(1, s); hs = "hlv"; V = Wp("v"); ctx = ALL + Z.C
    x0 = LP("f", "p", FREF(RfO("v"), "G", "os", "pos"))
    nz = lambda z: LP("f", "p", z)
    t2 = tkw("v", lu)
    fz = Fz(t2, GA("G", "os"), "pos", "1", "0")
    st = lookup(Z, s, hs, "V2", "True{}", "256")
    st += [(cong(FZT, CDT, "z => " + nz("z"), f"F.fz_look(({T1}, Fs.EN(256, {lu})), {A_}, {', '.join(V)}, {T2}, {GA('G', 'os')}, pos)", fz, f"Fs.EOBT({A_}, {', '.join(V)}, {T1}, {T2}, {GA('G', 'os')}, pos, 256, {lu}, hR_, hl4, {{==}}, {{==}})"), nz(fz)),
           (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"F.fz_loop(p, {fz})", f"F.Fe{{{fz}, p}}", f"LPS1(p, {A_}, {', '.join(Wp(t2))}, {T1}, {T2}, {GA('G', 'os')}, pos, 0)"), LPx("f", OUTf(f"F.Fe{{{fz}, p}}")))]
    XF = OUTf(f"F.Fe{{{Fz('w', GA('G', 'os'), 'pos', '1', '0')}, p}}")
    w(f'''def EF.Y({params(ctx + [("w", "WS"), ("G", LU)])}, h: {Z.XRs("1", "0", "V2")}) -> {Z.G(LPx("f", XF))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          (r, ({chain(CDT, LPx("f", XF), (cong(FLT, CDT, "z => " + LPx("f", "z"), XF, FS("1", "r", "os", "pos", "0", "p"), "q1"), LPx("f", FS("1", "r", "os", "pos", "0", "p"))), (f"FL0(f, {CDc('r', 'os', 'pos', 'True{}')})", CDc("r", "os", "pos", "True{}")))}, r2))

''')
    esv = f"Nt.uinj(Hb.SV(l1, {s}), 256, Fs.SVN({SCa(1, s, hs)}))"
    er = tr(U, f"D.rich(False{{}}, Hb.SV(l1, {s}))", "D.rich(False{}, 256)", "256", cong(U, U, "z => D.rich(False{}, z)", f"Hb.SV(l1, {s})", "256", esv), "{==}")
    tk = f"TKW(rs, E, v, {lu}, S.nth(l1, {s}), {Z.a}, V2, Fs.LUV({SCa(1, s, hs)}), N32({SCa(1, s, hs)}), Fs.BHL(l1, {s}), h32, hR2, h)"
    hit = f'''      +er = {er}
      +hl4 = Fs.LU4({SCa(1, s, hs)})
      +hR_ = Nt.lt.rw(U32.to_nat(256), S.p2(8n), S.p2(26n), {{==}}, P2LT(8n, 26n, {{==}}))
      {Z.tr(x0, st[-1][1], chain(CDT, x0, *st), f"EF.Y({args(ctx)}, {t2}, G, EXIT({args(ALL)}, {t2}, G, os, pos, 1, 0, p, V2, hP, hb2, hG, hR2, {tk}))")}'''
    Z.Bb = lambda: f"{Z.nm}.Bc({HTt(1, s, 'False{}')}, {args(ALL + Z.C + xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, V2, h32, h), {{==}})"
    Bc(Z, s, hs, "V2", None, "256", er, hit)
Z.body = eobbody
Z.emit(None)
