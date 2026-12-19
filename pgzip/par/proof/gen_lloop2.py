# Part of gen_lloop.py (exec'd by gen_lloop.py), not a generator on its own:
# python3 -I gen_lloop.py lloop.bend, from this directory.
# ================ a copy
s1 = "Nat.add(257n, U32.to_nat(lc))"; k1 = "U32.to_nat(D.len_extra(lc))"; s2 = "U32.to_nat(dc)"; k2 = "U32.to_nat(D.dist_extra(dc))"
b1 = f"S.hbits(l1, {s1})"; x1 = f"S.bitsn({k1}, lx)"; b2 = f"S.hbits(l2, {s2})"; x2 = f"S.bitsn({k2}, dx)"
ENC = ap(b1, ap(x1, ap(b2, x2)))
LEN = "(D.len_base(lc) + lx : U32)"; DIS = "(D.dist_base(dc) + dx : U32)"
Lc_ = "St.tlen(lc, lx)"; Dc = "St.tdist(dc, dx)"
REP = f"St.rep({Lc_}, {Dc}, os)"
KXC = [("lc", U), ("lx", U), ("dc", U), ("dx", U), ("hw", isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)")), ("hB", isF(lt(ln("os"), "Q")[1:].split(" == ")[0]))]
C = Kind("CT", KXC, ENC, (REP, f"(pos + {LEN} : U32)"))
CCT = [("l1", LN), ("l2", LN), ("lc", U), ("lx", U), ("dc", U), ("dx", U), ("os", LU), ("hw", isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)"))]
cct = args(CCT)
W_ = [f"CW{i}({cct})" for i in range(7)]
BC_ = [("e", N), ("h2e", lt("2n+e", "32n"))]
EC_ = CCT + BC_ + [("hb2", lt(f"15n+{ln(REP)}", BD))]
ecw = args(EC_, hb2=BW(f"15n+{ln(REP)}", "hb2"))
RLC = "D.rich(False{}, (lc + 257 : U32))"
RLG = [f"Nat.is_eq(U32.to_nat((lc + 257 : U32)), {s1})", f"Bool.not(U32.is_lt({RLC}, 256))", f"Bool.not(U32.is_eq({RLC}, 256))", f"U32.is_eq(U32.and(U32.shrn({RLC}, 9n), 7), D.len_extra(lc))", f"U32.is_eq(U32.and({RLC}, 511), D.len_base(lc))"]
RDC = "D.rich(True{}, dc)"
l_ = f"RB.npred({Lc_})"
cp1 = f"Ob.cpy(1n+{l_}, os, {Dc})"
FARL = f"U32.is_ge({DIS}, 10)"
cpt = f"Ln.copy({FARL}, {GA('G')}, pos, {LEN}, {DIS})"
bb_ = lambda c: f"(D.dist_base({c}) - 1 : U32)"
mm_ = lambda c: f"(U32.shln(1, U32.to_nat(D.dist_extra({c}))) - 1 : U32)"
DCL = lambda c: [f"U32.is_eq(U32.shrn({x}, 15n), 0)" for x in (bb_(c), mm_(c), f"({bb_(c)} + {mm_(c)} : U32)")]
DCG = lambda c: f"Bool.and({DCL(c)[0]}, Bool.and({DCL(c)[1]}, {DCL(c)[2]}))"
w(f'''# A copy
# ------
# the bytes as lists: rep speaks of each byte's low 8 bits only
def rp8(+T: {BT}, +e: Nat, +t: {BT}, +bs: {LU}) -> Bool:
  match bs:
    case Nil{{}}:
      True{{}}
    case Con{{+b, +r}}:
      Bool.and(U32.is_eq(R.look(T, R.lane(e, t, {ln("r")})), b), rp8(T, e, t, r))

def R8(+T: {BT}, +e: Nat, +t: {BT}, +os: {LU}) -> {eq("R.rep(T, e, t, os)", "rp8(T, e, t, Hb.b8(os))", BO)}:
  match os:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      {chain(BO, "Bool.and(U32.is_eq(R.look(T, R.lane(e, t, Pk.lenn(r))), U32.and(b, 255)), R.rep(T, e, t, r))",
        (cong(N, BO, "z => Bool.and(U32.is_eq(R.look(T, R.lane(e, t, z)), U32.and(b, 255)), R.rep(T, e, t, r))", "Pk.lenn(r)", "Pk.lenn(Hb.b8(r))", sym(N, "Pk.lenn(Hb.b8(r))", "Pk.lenn(r)", "Hb.b8.len(r)")), "Bool.and(U32.is_eq(R.look(T, R.lane(e, t, Pk.lenn(Hb.b8(r)))), U32.and(b, 255)), R.rep(T, e, t, r))"),
        (cong(BO, BO, "z => Bool.and(U32.is_eq(R.look(T, R.lane(e, t, Pk.lenn(Hb.b8(r)))), U32.and(b, 255)), z)", "R.rep(T, e, t, r)", "rp8(T, e, t, Hb.b8(r))", "R8(T, e, t, r)"), "Bool.and(U32.is_eq(R.look(T, R.lane(e, t, Pk.lenn(Hb.b8(r)))), U32.and(b, 255)), rp8(T, e, t, Hb.b8(r)))"))}

def RB8(+T: {BT}, +e: Nat, +t: {BT}, +xs: {LU}, +ys: {LU}, +h: {eq("Hb.b8(xs)", "Hb.b8(ys)", LU)}) -> {eq("R.rep(T, e, t, xs)", "R.rep(T, e, t, ys)", BO)}:
  {chain(BO, "R.rep(T, e, t, xs)", ("R8(T, e, t, xs)", "rp8(T, e, t, Hb.b8(xs))"), (cong(LU, BO, "z => rp8(T, e, t, z)", "Hb.b8(xs)", "Hb.b8(ys)", "h"), "rp8(T, e, t, Hb.b8(ys))"), ("<R8(T, e, t, ys)", "R.rep(T, e, t, ys)"))}

# Ob's copy and the stream's stand for the same bytes
def CPK(+Tw: {BT}, +e: Nat, -x: F.Cf, +os: {LU}, +L: Nat, +D: Nat, +l: Nat, +hl: {eq("L", "1n+l", N)}, +hD: {isF("Nat.is_lt(Pk.lenn(os), D)")}, h: {RSt("x", "Ob.cpy(1n+l, os, D)")}) -> {RSt("x", "St.rep(L, D, os)")}:
  match h:
    case (+G, +r1):
      match r1:
        case (+q, +hG):
          (G, (q, {tr(BO, OK("G", "St.rep(L, D, os)"), OK("G", "Ob.cpy(1n+l, os, D)"), "True{}", cong(BO, BO, "z => Bool.and(Arr.AR.perf(e, G), z)", "R.rep(Tw, e, G, St.rep(L, D, os))", "R.rep(Tw, e, G, Ob.cpy(1n+l, os, D))", tr(BO, "R.rep(Tw, e, G, St.rep(L, D, os))", "R.rep(Tw, e, G, Ob.cpy(L, os, D))", "R.rep(Tw, e, G, Ob.cpy(1n+l, os, D))", "RB8(Tw, e, G, St.rep(L, D, os), Ob.cpy(L, os, D), Equal.sym(List<&2, U32>, Hb.b8(Ob.cpy(L, os, D)), Hb.b8(St.rep(L, D, os)), Hb.cpyrep(L, os, os, D, {==}, hD)))", cong(N, BO, "z => R.rep(Tw, e, G, Ob.cpy(z, os, D))", "L", "1n+l", "hl"))), "hG")}))

''')
# distances are at most 32768
w(f'''# distances reach at most 2^15 back, so one from 2^15 bytes or more either
# falls short of the first or starts at an even end
def DLE.go(+x: Nat, +c: U32, +e: {eq('U32.to_nat(c)', 'x', N)}, +h: {lt('x', '30n')}) -> {isT(DCG('c'))}:
  match x:
''')
for k in range(30):
    w(f"    case {k}n:\n      {tr(BO, DCG('c'), DCG(str(k)), 'True{}', cong(U, BO, 'z => ' + DCG('z'), 'c', str(k), f'Nt.uinj(c, {k}, Equal.trans(Nat, U32.to_nat(c), {k}n, U32.to_nat({k}), e, {{==}}))'), '{==}')}\n")
w(f"    case 30n+(+y):\n      Nt.nolt0({isT(DCG('c'))}, y, h)\n\n")
exec(open("gen_lloop3.py").read())
