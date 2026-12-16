# the tables on a buffer that starts with a live symbol's code
def conj(xs): return xs[0] if len(xs) == 1 else f"Bool.and({xs[0]}, {conj(xs[1:])})"
def proj(xs, i, h):
    if len(xs) == 1: return h
    r = conj(xs[1:])
    if i == 0: return f"Arr.BP.and.l({xs[0]}, {r}, {h})"
    return proj(xs[1:], i - 1, f"Arr.BP.and.r({xs[0]}, {r}, {h})")
def isT(b): return eq(b, "True{}", BO)
TV = ["Nat.is_lt(dl, 32n)", "Arr.AR.perf(dl, Lt)", "K.mirr(dl, Lt, l, 0n)", "Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl))", "Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))", "Nat.is_eq(U32.to_nat(nU), S.lenl(l))", "S.hvalid(l, Q)"]
LN = "List<&2, Nat>"
TBC = [("dl", N), ("Lt", "Arr.D.BT"), ("l", LN), ("nU", U), ("Q", N), ("hQ", eq("S.p2(15n)", "Q", N)), ("ht", isT("Hb.tbv(dl, Lt, l, nU, Q)"))]
SC = TBC + [("s", N), ("hs", isT("Hb.live(l, s)"))]
LV = ["Nat.is_lt(s, S.lenl(l))", "Bool.not(Nat.is_eq(S.nth(l, s), 0n))"]
nth = "S.nth(l, s)"
lets = "\n".join(f"  +{n} = {proj(TV, i, 'ht')}" for i, n in enumerate(["td", "tp", "tm", "tdl", "t9", "tn0", "tv"])) + f'''
  +tn = Pk.eq.true(U32.to_nat(nU), S.lenl(l), tn0)
  +t15 = Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), Q), tv)
  +hsl = {proj(LV, 0, "hs")}
  +K = RB.npred({nth})
  +eK : {eq(nth, "1n+K", N)} = Hb.nzp({nth}, {proj(LV, 1, "hs")})
'''
AT = lambda z: f"Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, {z}), S.hcnt(l, s, {z})))"
LUx = "Arr.AR.A.at(dl, Lt, s)"
w(f'''
# Looking up
# ----------
# the code lengths of a live symbol
def SL15({params(SC)}) -> {lt(nth, "16n")}:
{lets}  K.le15.nth(l, t15, s)

# the table's copy of the length
def LUV({params(SC)}) -> {eq(f"U32.to_nat({LUx})", nth, N)}:
{lets}  K.mirr.at(dl, Lt, l, tm, s, hsl)

def P24(+x: Nat, +h: {lt("x", "16n")}) -> {lt("x", "S.p2(4n)")}:
  h

def LU4({params(SC)}) -> {lt(f"U32.to_nat({LUx})", "S.p2(4n)")}:
  Nt.lt.rw(U32.to_nat({LUx}), {nth}, S.p2(4n), {call("LUV", SC)}, P24({nth}, {call("SL15", SC)}))

def SVN({params(SC)}) -> {eq("U32.to_nat(Hb.SV(l, s))", "s", N)}:
{lets}  {chain(N, "U32.to_nat(Hb.SV(l, s))", (cong(N, N, f"z => U32.to_nat({AT('z')})", nth, "1n+K", "eK"), f"U32.to_nat({AT('1n+K')})"), ("T.HW.sym(l, t15, t9, s, hsl, K, eK)", "s"))}

def BHL(+l: {LN}, +s: Nat) -> {eq("S.blen(S.hbits(l, s))", nth, N)}:
  W.blen.msb({nth}, S.hcode(l, s))

def AS(x: Nat, +B: Nat, +h: {lt("x", "1n+B")}) -> {eq("Nat.add(x, Nat.sub(B, x))", "B", N)}:
  Rd.add.sub(x, B, h)

# rich_build's fast table
def FA(+Lt: Arr.D.BT, +l: {LN}, +nU: U32, +dist: Bool) -> Array<U32>:
  D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))

# it holds s's entry
def HT(+l: {LN}, +nU: U32, +dist: Bool, +s: Nat) -> Bool:
  Ft.lv9(D.tk_of(dist, nU), {nth})

# its answer
def EV(+c: Bool, +dl: Nat, +Lt: Arr.D.BT, +l: {LN}, +dist: Bool, +s: Nat) -> U32:
  Bool.pick(U32, c, EN(D.rich(dist, Hb.SV(l, s)), {LUx}), 2147483648)

''')
kd = "D.tk_of(dist, nU)"
FTA = f"Arr.AR.toArr(Ft.FTt({kd}, l, dl, Lt))"
FAa = "FA(Lt, l, nU, dist)"
PA = "Array<U32> & U32"
PV = lambda z, a, t, m: f"({a}, Bool.pick(U32, Ft.lv9({kd}, {z}), {t}, {m}))"
TEnt = lambda z: f"D.tk_ent({kd}, {LUx}, {AT(z)})"
miss = f"D.tk_miss({kd})"
g0 = f"Array.get(U32, {FAa}, buf)"
r1 = f"U32.or(U32.shln(D.rich(dist, Hb.SV(l, s)), 4n), {LUx})"
st = [(cong("Array<U32>", PA, "z => Array.get(U32, z, buf)", FAa, FTA, "e"), f"Array.get(U32, {FTA}, buf)"),
      (f"Hr.TLK({kd}, dl, td, Lt, tp, l, tm, tdl, t9, Q, hQ, tv, s, hsl, K, eK, buf, {'REST'}, h15)", PV("1n+K", FTA, TEnt("1n+K"), miss)),
      ("<" + cong("Array<U32>", PA, "z => " + PV("1n+K", "z", TEnt("1n+K"), miss), FAa, FTA, "e"), PV("1n+K", FAa, TEnt("1n+K"), miss)),
      ("<" + cong(N, PA, "z => " + PV("z", FAa, TEnt("z"), miss), nth, "1n+K", "eK"), PV(nth, FAa, TEnt(nth), miss)),
      (cong(U, PA, "z => " + PV(nth, FAa, "z", miss), TEnt(nth), r1, f"Hr.TKE(dist, nU, {LUx}, Hb.SV(l, s))"), PV(nth, FAa, r1, miss)),
      (cong(U, PA, "z => " + PV(nth, FAa, r1, "z"), miss, "2147483648", "Hr.TKM(dist, nU)"), f"({FAa}, EV(HT(l, nU, dist, s), dl, Lt, l, dist, s))")]
rest = f"S.bitsn(Nat.sub(15n, {nth}), U32.shrn(buf, {nth}))"
TEC = SC + [("dist", BO), ("buf", U), ("hb", eq(f"S.bitsn({nth}, buf)", "S.hbits(l, s)", LB))]
w(f'''def TE({params(TEC)}) -> {eq(g0, f"({FAa}, EV(HT(l, nU, dist, s), dl, Lt, l, dist, s))", PA)}:
{lets}  +e : {eq(FAa, FTA, "Array<U32>")} = Ft.FT.eq({kd}, dl, td, Lt, tp, l, tm, tdl, nU, tn)
  +h15 : {eq("S.bitsn(15n, buf)", f"S.app(S.hbits(l, s), {rest})", LB)} = {chain(LB, "S.bitsn(15n, buf)",
    ("<" + cong(N, LB, "z => S.bitsn(z, buf)", f"Nat.add({nth}, Nat.sub(15n, {nth}))", "15n", f"AS({nth}, 15n, {call('SL15', SC)})"), f"S.bitsn(Nat.add({nth}, Nat.sub(15n, {nth})), buf)"),
    (f"RB.split({nth}, Nat.sub(15n, {nth}), buf)", f"S.app(S.bitsn({nth}, buf), {rest})"),
    (cong(LB, LB, f"z => S.app(z, {rest})", f"S.bitsn({nth}, buf)", "S.hbits(l, s)", "hb"), f"S.app(S.hbits(l, s), {rest})"))}
{schain(PA, g0, st).replace("REST", rest)}

''')
