# what the loop does on an entry
FZ = "F.Fz"
R5 = "+ip: U32, +lo: U32, +hi: U32, +bc: U32"
AA = "-a: Array<U32>, " + R5 + ", -T1: Array<U32>, -T2: Array<U32>, -out: Array<U32>, +pos: U32"
def walk(T, t0, ts):  # ts: list of (A, f, x, y, p) rewriting f(x) to f(y), or ("=", t)
    st, t = [], t0
    for z in ts:
        if z[0] == "=": st.append(("{==}", z[1])); continue
        A_, f, x, y, p = z
        st.append((cong(A_, T, "zz => " + f("zz"), x, y, p), f(y)))
    return st
LK = lambda e: f"F.fz_look((T1, {e}), a, ip, lo, hi, bc, T2, out, pos)"
# ---- literal
e = E("R")
SYM = lambda c, v: f"F.fz_sym({c}, a, ip, lo, hi, bc, T1, T2, out, pos, {v})"
LITR = lambda l, b: f"F.Fz{{a, ip, F.fun(lo, hi, {l}), U32.shrn(hi, U32.to_nat({l})), (bc - {l} : U32), T1, T2, F.put(out, pos, {b}), (pos + 1 : U32), 0, 0}}"
el, ep = f"U32.and({e}, 15)", f"U32.shrn({e}, 4n)"
st = walk(FZ, LK(e), [("=", SYM(f"U32.is_lt({e}, 4096)", e)),
    (BO, lambda z: SYM(z, e), f"U32.is_lt({e}, 4096)", "True{}", "c1"), ("=", LITR(el, ep)),
    (U, lambda z: LITR(z, ep), el, "lU", "Hr.ent.len(R, lU, hl)"), (U, lambda z: LITR("lU", z), ep, "R", "Hr.ent.pay(R, lU, hR, hl)")])
w(f'''
# The loop on an entry
# --------------------
def LIT({AA}, {EH}, +h8: {eq("U32.shrn(R, 8n)", "0", U)}) -> {eq(LK(e), LITR("lU", "R"), FZ)}:
  +c1 = ULT({e}, 12n, 4096, {{==}}, {{==}}, {chain(U, f"U32.shrn({e}, 12n)", ("E12(R, lU, hR, hl)", "U32.shrn(R, 8n)"), ("h8", "0"))})
''' + schain(FZ, LK(e), st) + "\n\n")
# ---- end of block and length
LENF = lambda c, d, v: f"F.fz_len({c}, {d}, a, ip, lo, hi, bc, T1, T2, out, pos, {v})"
NL = eq("U32.is_eq(U32.shrn(R, 8n), 0)", "False{}", BO)
c1 = f'''  +c1 = UGE({e}, 12n, 4096, {{==}}, {{==}}, {chain(BO, f"U32.is_eq(U32.shrn({e}, 12n), 0)", (cong(U, BO, "z => U32.is_eq(z, 0)", f"U32.shrn({e}, 12n)", "U32.shrn(R, 8n)", "E12(R, lU, hR, hl)"), "U32.is_eq(U32.shrn(R, 8n), 0)"), ("h8", "False{}"))})
  +c2 = @C2@
  +c3 = {chain(BO, f"U32.is_eq({ep}, 256)", (cong(U, BO, "z => U32.is_eq(z, 256)", ep, "R", "Hr.ent.pay(R, lU, hR, hl)"), "U32.is_eq(R, 256)"), ("hE", "eb"))}
'''
pre = lambda eb: [("=", SYM(f"U32.is_lt({e}, 4096)", e)), (BO, lambda z: SYM(z, e), f"U32.is_lt({e}, 4096)", "False{}", "c1"),
    ("=", LENF(f"U32.is_lt({e}, 131072)", f"U32.is_eq({ep}, 256)", e)),
    (BO, lambda z: LENF(z, f"U32.is_eq({ep}, 256)", e), f"U32.is_lt({e}, 131072)", "True{}", "c2"),
    (BO, lambda z: LENF("True{}", z, e), f"U32.is_eq({ep}, 256)", eb, "c3")]
EOBR = lambda l: f"F.Fz{{a, ip, F.fun(lo, hi, {l}), U32.shrn(hi, U32.to_nat({l})), (bc - {l} : U32), T1, T2, out, pos, 1, 0}}"
st = walk(FZ, LK(e), pre("True{}") + [("=", EOBR(el)), (U, EOBR, el, "lU", "Hr.ent.len(R, lU, hl)")])
w(f"def EOBT({AA}, {EH}, +h8: {NL}, +hE: {eq('U32.is_eq(R, 256)', 'True{}', BO)}) -> {eq(LK(e), EOBR('lU'), FZ)}:\n" + c1.replace('"eb"', "True{}").replace(", eb, ", ", True{}, ").replace("@C2@", "LHIT(R, lU, hR, hl, " + chain(U, "U32.shrn(R, 13n)", (cong(U, U, "z => U32.shrn(z, 13n)", "R", "256", "Tb.ueq(R, 256, hE)"), "U32.shrn(256, 13n)"), ("{==}", "0")) + ")") + schain(FZ, LK(e), st) + "\n\n")
msk = lambda l, x: f"U32.and(U32.shrn(lo, U32.to_nat({l})), Rd.mask(U32.to_nat({x})))"
def LENR(l, x, b, v):
    t = f"({l} + {x} : U32)"
    b2 = f"(bc - {t} : U32)"
    return f"F.fz_dref(F.refill(a, ip, F.fun(lo, hi, {t}), U32.shrn(hi, U32.to_nat({t})), {b2}, U32.is_lt({b2}, 32)), T1, T2, out, pos, ({b} + {v} : U32))"
x7 = f"U32.and(U32.shrn({e}, 13n), 7)"
b5 = f"U32.and(U32.shrn({e}, 4n), 511)"
st = walk(FZ, LK(e), pre("False{}") + [("=", LENR(el, x7, b5, msk(el, x7))),
    (U, lambda z: LENR(z, x7, b5, msk(z, x7)), el, "lU", "Hr.ent.len(R, lU, hl)"),
    (U, lambda z: LENR("lU", z, b5, msk("lU", z)), x7, "x", "ex"),
    (U, lambda z: LENR("lU", "x", z, msk("lU", "x")), b5, "lb", "eb"),
    (U, lambda z: LENR("lU", "x", "lb", z), msk("lU", "x"), "lx", "ev")])
w(f"def LENT({AA}, {EH}, +h8: {NL}, +hE: {eq('U32.is_eq(R, 256)', 'False{}', BO)}, +x: U32, +lb: U32, +lx: U32, +hx: {eq('U32.and(U32.shrn(R, 9n), 7)', 'x', U)}, +hb: {eq('U32.and(R, 511)', 'lb', U)}, +ev: {eq(msk('lU', 'x'), 'lx', U)}, +h13: {eq('U32.shrn(R, 13n)', '0', U)}) -> {eq(LK(e), LENR('lU', 'x', 'lb', 'lx'), FZ)}:\n" + c1.replace(", eb, ", ", False{}, ").replace("@C2@", "LHIT(R, lU, hR, hl, h13)")
  + f'''  +ex = {chain(U, x7, (cong(U, U, "z => U32.and(z, 7)", f"U32.shrn({e}, 13n)", "U32.shrn(R, 9n)", "E13(R, lU, hR, hl)"), "U32.and(U32.shrn(R, 9n), 7)"), ("hx", "x"))}
  +eb = {chain(U, b5, (cong(U, U, "z => U32.and(z, 511)", ep, "R", "Hr.ent.pay(R, lU, hR, hl)"), "U32.and(R, 511)"), ("hb", "lb"))}
''' + schain(FZ, LK(e), st) + "\n\n")
# ---- a length entry the loop leaves to the checked step (code 284's,
# payload bit 13): the miss state, as for an entry past the table
MISSR = "F.Fz{a, ip, lo, hi, bc, T1, T2, out, pos, 2, 0}"
st = walk(FZ, LK(e), [("=", SYM(f"U32.is_lt({e}, 4096)", e)), (BO, lambda z: SYM(z, e), f"U32.is_lt({e}, 4096)", "False{}", "c1"),
    ("=", LENF(f"U32.is_lt({e}, 131072)", f"U32.is_eq({ep}, 256)", e)),
    (BO, lambda z: LENF(z, f"U32.is_eq({ep}, 256)", e), f"U32.is_lt({e}, 131072)", "False{}", "c2"), ("=", MISSR)])
w(f"def LMISS({AA}, {EH}, +h8: {NL}, +h13: {eq('U32.is_eq(U32.shrn(R, 13n), 0)', 'False{}', BO)}) -> {eq(LK(e), MISSR, FZ)}:\n" + c1.split("  +c2")[0]
  + f"""  +c2 = UGE({e}, 17n, 131072, {{==}}, {{==}}, {chain(BO, f"U32.is_eq(U32.shrn({e}, 17n), 0)", (cong(U, BO, "z => U32.is_eq(z, 0)", f"U32.shrn({e}, 17n)", "U32.shrn(R, 13n)", "E17(R, lU, hR, hl)"), "U32.is_eq(U32.shrn(R, 13n), 0)"), ("h13", "False{}"))})
""" + schain(FZ, LK(e), st) + "\n\n")
# ---- distance
AD = "-a: Array<U32>, " + R5 + ", -T1: Array<U32>, -T2: Array<U32>, -out: Array<U32>, +pos: U32, +len: U32"
DK = lambda e: f"F.fz_dent((T2, {e}), a, ip, lo, hi, bc, T1, out, pos, len)"
DI = lambda c, v, d: f"F.fz_dist({c}, a, ip, lo, hi, bc, T1, T2, out, pos, len, {v}, {d})"
far = lambda d: f"Bool.and(U32.is_ge({d}, 20), U32.is_le(({d} + 3 : U32), pos))"
def DISR(l, x, d):
    t = f"({l} + {x} : U32)"
    return f"F.fz_copied(F.copy({far(d)}, out, pos, len, {d}), a, ip, F.fun(lo, hi, {t}), U32.shrn(hi, U32.to_nat({t})), (bc - {t} : U32), T1, T2, (pos + len : U32))"
x15 = f"U32.and(U32.shrn({e}, 20n), 15)"
b16 = f"U32.and(U32.shrn({e}, 4n), 65535)"
DEX = lambda l, x, b: f"({b} + {msk(l, x)} : U32)"
DC = lambda c1, c2, d: DI(f"Bool.and({c1}, {c2})", e, d)
LEP = lambda d: f"U32.is_le(({d} + mfl : U32), pos)"
HT = f"U32.is_lt({e}, 16777216)"
D_ = "(db + dx : U32)"
st = walk(FZ, DK(e), [("=", DC(HT, LEP(DEX(el, x15, b16)), DEX(el, x15, b16))),
    (U, lambda z: DC(HT, LEP(DEX(z, x15, b16)), DEX(z, x15, b16)), el, "lU", "Hr.ent.len(R, lU, hl)"),
    (U, lambda z: DC(HT, LEP(DEX("lU", z, b16)), DEX("lU", z, b16)), x15, "x", "ex"),
    (U, lambda z: DC(HT, LEP(DEX("lU", "x", z)), DEX("lU", "x", z)), b16, "db", "eb"),
    (U, lambda z: DC(HT, LEP(f"(db + {z} : U32)"), f"(db + {z} : U32)"), msk("lU", "x"), "dx", "ev"),
    (BO, lambda z: DC(z, LEP(D_), D_), HT, "True{}", "DHIT(R, lU, hR, hl, h20)"),
    (BO, lambda z: DC("True{}", z, D_), LEP(D_), "True{}", "hp"),
    ("=", DISR(el, x15, D_)),
    (U, lambda z: DISR(z, x15, D_), el, "lU", "Hr.ent.len(R, lU, hl)"),
    (U, lambda z: DISR("lU", z, D_), x15, "x", "ex")])
w(f"def DIST({AD}, {EH}, +x: U32, +db: U32, +dx: U32, +hx: {eq('U32.shrn(R, 16n)', 'x', U)}, +hx4: {lt('U32.to_nat(x)', 'S.p2(4n)')}, +hb: {eq('U32.and(R, 65535)', 'db', U)}, +ev: {eq(msk('lU', 'x'), 'dx', U)}, +h20: {eq('U32.shrn(R, 20n)', '0', U)}, +hp: {eq(LEP(D_), 'True{}', BO)}) -> {eq(DK(e), DISR('lU', 'x', D_), FZ)}:\n"
  + f'''  +ex = {chain(U, x15, (cong(U, U, "z => U32.and(z, 15)", f"U32.shrn({e}, 20n)", "U32.shrn(R, 16n)", "E20(R, lU, hR, hl)"), "U32.and(U32.shrn(R, 16n), 15)"), (cong(U, U, "z => U32.and(z, 15)", "U32.shrn(R, 16n)", "x", "hx"), "U32.and(x, 15)"), ("ANDS(4n, x, {==}, hx4)", "x"))}
  +eb = {chain(U, b16, (cong(U, U, "z => U32.and(z, 65535)", ep, "R", "Hr.ent.pay(R, lU, hR, hl)"), "U32.and(R, 65535)"), ("hb", "db"))}
''' + schain(FZ, DK(e), st) + "\n\n")
