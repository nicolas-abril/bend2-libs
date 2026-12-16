# The end of gen_fout.py: the near copy, the copy, the wipe.
RO_ = "Lk.rev_onto"
w('''# A near copy, byte by byte
# -------------------------

# the garbage put back into the list
def go.eq(+d: Nat, G: List<&2, U32>, +os: List<&2, U32>) -> {pks(d, G, Pk.packr(d, os), Pk.lenn(os)) == Pk.packr(d, Lk.rev_onto(G, os)) : Arr.D.BT}:
  match G:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      go.eq(d, r, Con{b, os})

def go.len(G: List<&2, U32>, +os: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(G, os)) == Nat.add(Pk.lenn(G), Pk.lenn(os)) : Nat}:
  match G:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(r, Con{b, os})), Nat.add(Pk.lenn(r), 1n+Pk.lenn(os)), 1n+Nat.add(Pk.lenn(r), Pk.lenn(os)), go.len(r, Con{b, os}), Arr.C4.Nat.add_succ(Pk.lenn(r), Pk.lenn(os)))

def go.sp(G: List<&2, U32>, +os: List<&2, U32>, +p: Nat, +h: {Nat.is_lt(p, Pk.lenn(os)) == True{} : Bool}) -> {Pk.Sp(Lk.rev_onto(G, os), p) == Pk.Sp(os, p) : U32}:
  match G:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Equal.trans(U32, Pk.Sp(Lk.rev_onto(r, Con{b, os}), p), Pk.Sp(Con{b, os}, p), Pk.Sp(os, p), go.sp(r, Con{b, os}, p, Oc.lt.up(p, Pk.lenn(os), h)), Oc.SpS(b, os, p, h))

''')
RGo = "Lk.rev_onto(G, os)"
bval = Sp("os", J0)
BC = HD + [("os", LU), ("G", LU), ("pos", "U32"), ("dist", "U32"), ("Dd", "Nat"), ("hP", eq("U32.to_nat(pos)", n, "Nat")), ("hDd", eq("U32.to_nat(dist)", "Dd", "Nat")), ("hD", F0(f"Nat.is_lt({n}, Dd)")), ("h1", lt("0n", "Dd")), ("hb", lt(f"15n+{n}", BD)), ("hG", lt(ln("G"), "16n"))]
bat = lambda a: f"Words.byte_at({a}, (pos - dist : U32))"
w(defn("BA", BC, eq(bat(A0), f"({A0}, {bval})", AP), f'''  +L = {RGo}
  +jp = Rd.tk.cnt(pos, dist, {n}, Dd, hP, hDd, hD)
  +lt0 = Oc.sub.lt2(Dd, {n}, 0n, h1, hD)
  +bl = Nt.lt.rw({ln("L")}, Nat.add({ln("G")}, {n}), {BD}, go.len(G, os), Nt.lelt(Nat.add({ln("G")}, {n}), 15n+{n}, {BD}, Nt.add.le.l({ln("G")}, 15n, {n}, hG), hb))
  +bp = Arr.BP.lt.trans({J0}, {n}, {BD}, lt0, Nt.lt.k(15n, {n}, {BD}, hb))
{schain(AP, bat(A0), [(f"Lk.bt(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, (pos - dist : U32), {J0}, jp, bp)", f"({A0}, Pk.M.byte(d, {GT('G', 'os')}, {J0}))"), (cong(BT, AP, f"t => ({A0}, Pk.M.byte(d, t, {J0}))", GT("G", "os"), T_("L"), "go.eq(d, G, os)"), f"({A0}, Pk.M.byte(d, {T_('L')}, {J0}))"), (cong("U32", AP, f"z => ({A0}, z)", f"Pk.M.byte(d, {T_('L')}, {J0})", Sp("L", J0), f"Pk.Read(d, L, {J0}, Pk.q4.lt({J0}, {P2}, bp), bl)"), f"({A0}, {Sp('L', J0)})"), (cong("U32", AP, f"z => ({A0}, z)", Sp("L", J0), bval, f"go.sp(G, os, {J0}, lt0)"), f"({A0}, {bval})")])}''', "the byte Dd back"))
w('''# the garbage after n bytes
def gn(n: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +Dd: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      G
    case 1n+(+p):
      gn(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, pg(Pk.r4(Pk.lenn(os)), G), Dd)

def gn.len(n: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +Dd: Nat, +h: {Nat.is_lt(Pk.lenn(G), 16n) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(gn(n, os, G, Dd)), 16n) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      gn.len(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, pg(Pk.r4(Pk.lenn(os)), G), Dd, pg.len(Pk.r4(Pk.lenn(os)), G, h))

''')
NC = [("!n", "Nat")] + [(a, t) if a != "hb" else ("hb", lt(f"15n+Nat.add(n, {n})", BD)) for a, t in BC]
B2 = f"Con{{{bval}, os}}"; pgG = f"pg({c_}, G)"
w(defn("NEAR", NC, eq(f"F.cp_bytes(n, {CF(A0)}, pos, dist)", CF(AR("gn(n, os, G, Dd)", cpy("n", "os"))), CFT), f'''  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      +hb1 : {lt(f"16n+Nat.add(p, {n})", BD)} = hb
      +hb0 = Pk.lt.pred(15n+{n}, {BD}, Nt.lelt(16n+{n}, 16n+Nat.add(p, {n}), {BD}, Nt.le.addl(p, {n}), hb1))
      +hps = Lk.succ.ok(d, h2, pos, {n}, hP, Nt.lt.k(14n, 1n+{n}, {BD}, hb0))
      +hbn : {lt(f"15n+Nat.add(p, 1n+{n})", BD)} = Nt.lt.rw(15n+Nat.add(p, 1n+{n}), 16n+Nat.add(p, {n}), {BD}, {cong("Nat", "Nat", "y => 15n+y", f"Nat.add(p, 1n+{n})", f"1n+Nat.add(p, {n})", f"Arr.C4.Nat.add_succ(p, {n})")}, hb1)
{schain(CFT, f"F.cp_bytes(p, F.cb_put({bat(A0)}, pos), (pos + 1 : U32), dist)", [
 (cong(AP, CFT, "r => F.cp_bytes(p, F.cb_put(r, pos), (pos + 1 : U32), dist)", bat(A0), f"({A0}, {bval})", "BA(d, hd, h2, os, G, pos, dist, Dd, hP, hDd, hD, h1, hb0, hG)"), f"F.cp_bytes(p, {CF(f'F.put({A0}, pos, {bval})')}, (pos + 1 : U32), dist)"),
 (cong(AU, CFT, f"z => F.cp_bytes(p, {CF('z')}, (pos + 1 : U32), dist)", f"F.put({A0}, pos, {bval})", AR(pgG, B2), f"PUT(d, hd, h2, os, G, pos, {bval}, hP, Ob.and255({bval}, Rd.Sp.hi(os, {J0})), hb0, hG)"), f"F.cp_bytes(p, {CF(AR(pgG, B2))}, (pos + 1 : U32), dist)"),
 (f"NEAR(p, d, hd, h2, {B2}, {pgG}, (pos + 1 : U32), dist, Dd, hps, hDd, Ob.le.succ({n}, Dd, hD), h1, hbn, pg.len({c_}, G, hG))", CF(AR(f"gn(p, {B2}, {pgG}, Dd)", cpy("p", B2))))], 6)}''', "Exported: a near copy"))
w('''# A copy
# ------

def le.of(a: Nat, b: Nat, +h: {Cmp.is_le(Nat.cmp(a, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.of(p, q, h)

''')
cd_ = "Bool.and(U32.is_ge(dist, 20), U32.is_le((dist + 3 : U32), pos))"
KC = CT + [("hD", F0(f"Nat.is_lt({n}, Dd)")), ("h1", lt("0n", "Dd"))]
r1, r2 = "U32.is_ge(dist, 20)", "U32.is_le((dist + 3 : U32), pos)"
w(defn("COPY.b", [("!b", "Bool")] + KC + [("hc", eq(cd_, "b", "Bool"))], FRES(f"F.copy(b, {A0}, pos, len, dist)"), f'''  match b:
    case True{{}}:
      +g1 = Arr.BP.and.l({r1}, {r2}, hc)
      +g2 = Arr.BP.and.r({r1}, {r2}, hc)
      +h20 = Nt.not.f2(Nat.is_lt(Dd, 20n), {tr("Bool", "Bool.not(Nat.is_lt(Dd, 20n))", "Bool.not(Nat.is_lt(U32.to_nat(dist), U32.to_nat(20)))", "True{}", cb("y => Bool.not(Nat.is_lt(y, 20n))", "Dd", "U32.to_nat(dist)", sym("Nat", "U32.to_nat(dist)", "Dd", "hDd")), tr("Bool", "Bool.not(Nat.is_lt(U32.to_nat(dist), U32.to_nat(20)))", r1, "True{}", sym("Bool", r1, "Bool.not(Nat.is_lt(U32.to_nat(dist), U32.to_nat(20)))", "Nt.uge(dist, 20)"), "g1"))})
      +bD = Nt.lelt(3n+Dd, 3n+{n}, {BD}, Nt.ge.lt({n}, Dd, hD), Nt.lt.k({Lc}, 3n+{n}, {BD}, Nt.lt.rw(Nat.add({Lc}, 3n+{n}), 3n+Nat.add({Lc}, {n}), {BD}, addc3({Lc}, {n}), Nt.lt.k(12n, 3n+Nat.add({Lc}, {n}), {BD}, hb))))
      +e3 = UA3(d, h2, dist, Dd, hDd, bD)
      +h3 = le.of(3n+Dd, {n}, {chain("Bool", f"Cmp.is_le(Nat.cmp(3n+Dd, {n}))", ("<" + cb(f"y => Cmp.is_le(Nat.cmp(y, {n}))", "U32.to_nat((dist + 3 : U32))", "3n+Dd", "e3"), f"Cmp.is_le(Nat.cmp(U32.to_nat((dist + 3 : U32)), {n}))"), ("<" + cb("y => Cmp.is_le(Nat.cmp(U32.to_nat((dist + 3 : U32)), y))", "U32.to_nat(pos)", n, "hP"), "Cmp.is_le(Nat.cmp(U32.to_nat((dist + 3 : U32)), U32.to_nat(pos)))"), ("Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(U32.to_nat((dist + 3 : U32)), U32.to_nat(pos)), U32.cmp((dist + 3 : U32), pos), Arr.BP.U.cmp((dist + 3 : U32), pos))", r2), ("g2", "True{}"))})
      FAR({args(CT)}, h20, h3)
    case False{{}}:
      (gn({Lc}, os, G, Dd), ({tr(CFT, f"F.cp_bytes(U32.to_nat(len), {CF(A0)}, pos, dist)", f"F.cp_bytes({Lc}, {CF(A0)}, pos, dist)", CF(AR(f"gn({Lc}, os, G, Dd)", cpy(Lc, "os"))), cong("Nat", CFT, f"m => F.cp_bytes(m, {CF(A0)}, pos, dist)", "U32.to_nat(len)", Lc, "hL"), f"NEAR({Lc}, d, hd, h2, os, G, pos, dist, Dd, hP, hDd, hD, h1, hb, hG)")}, gn.len({Lc}, os, G, Dd, hG)))'''))
s = o.pop()
w('''def not.f2(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

''')
w(s.replace("Nt.not.f2", "not.f2"))
w(defn("COPY", KC, FRES(f"F.copy({cd_}, {A0}, pos, len, dist)"), f"  COPY.b({cd_}, {args(KC)}, {{==}})", "Exported: a copy, some garbage after it"))
# wipe
w('''# The wipe
# --------

def dn(k: Nat, +G: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(G), 1n+k) == True{} : Bool}) -> {drop(k, G) == [] : List<&2, U32>}:
  match k G:
    case 0n Nil{}:
      {==}
    case 0n Con{+b, +r}:
      Nt.nolt0({Con{b, r} == [] : List<&2, U32>}, Pk.lenn(r), h)
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+b, +r}:
      dn(p, r, h)

''')
ZC = [("d", "Nat"), ("hd", lt("d", "32n")), ("os", LU), ("R", LU), ("K", "Nat"), ("i", "U32"), ("hi", eq("U32.to_nat(i)", "K", "Nat")), ("hk", lt("K", P2)), ("hn", lt(n, f"1n+{dd('K')}"))]
To = T_("os")
Zz = tr(BT, put(To, "K", "0"), put(To, "K", at(To, "K")), To, cong("U32", BT, f"z => {put(To, 'K', 'z')}", "0", at(To, "K"), sym("U32", at(To, "K"), "0", "wz(d, os, K, hk, hn)")), f"pz(d, {To}, K)")
w(defn("Z1", [z for z in ZC if z[0] != "R"], eq(f"Array.set(U32, {arr(To)}, i, 0)", arr(To), AU), "  " + chain(AU, f"Array.set(U32, {arr(To)}, i, 0)", (f"SET(d, hd, {To}, Pk.packr.perf(d, os), i, K, 0, hi, hk)", arr(put(To, "K", "0"))), (cong(BT, AU, f"z => {arr('z')}", put(To, "K", "0"), To, Zz), arr(To))), "a zero word past the end is there already"))
w(defn("Z0", ZC + [("hr", RNG(dd("K"), "R"))], eq(f"Array.set(U32, {arr(pks(To, dd('K'), 'R'))}, i, 0)", arr(pks(To, dd("1n+K"), "drop(4n, R)")), AU), "  " + chain(AU, f"Array.set(U32, {arr(pks(To, dd('K'), 'R'))}, i, 0)", (f"SET(d, hd, {pks(To, dd('K'), 'R')}, pks.perf(d, R, {To}, {dd('K')}, Pk.packr.perf(d, os)), i, K, 0, hi, hk)", arr(put(pks(To, dd("K"), "R"), "K", "0"))), (cong(BT, AU, f"z => {arr('z')}", put(pks(To, dd("K"), "R"), "K", "0"), pks(put(To, "K", "0"), dd("1n+K"), "drop(4n, R)"), f"pks.S0(d, R, {To}, K, 0, hk, Pk.packr.perf(d, os), hr)"), arr(pks(put(To, "K", "0"), dd("1n+K"), "drop(4n, R)"))), (cong(BT, AU, f"z => {arr(pks('z', dd('1n+K'), 'drop(4n, R)'))}", put(To, "K", "0"), To, Zz), arr(pks(To, dd("1n+K"), "drop(4n, R)")))), "a zero word over garbage"))
WC = HD + [("os", LU), ("G", LU), ("Q", "Nat"), ("q", "U32"), ("e", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("ee", eq("U32.to_nat(e)", f"Pk.q4(14n+{n})", "Nat")), ("hb", lt(f"15n+{n}", BD)), ("hG", lt(ln("G"), "16n"))]
WG = lambda s_: f"F.wipe_got(Array.get(U32, {A0}, q), q, {s_}, e)"
for c in range(4):
    k = 4 - c; sn = f"U32.to_nat({8*c})"; ml = f"U32.sub(U32.shln(1, {sn}), 1)"
    g0 = at(GT("G", "os"), "Q"); oq = at(To, "Q"); cc = cdd(c, "Q")
    v0 = f"U32.and({g0}, {ml})"
    R = [None, f"drop({k}n, G)"]; R += [D4(R[1])]; R += [D4(R[2])]; R += [D4(R[3])]; R += [D4(R[4])]
    st = lambda i: arr(pks(To, dd(f"{i}n+Q"), R[i]))
    hr2 = tr("Bool", f"rng(d, G, {cc})", f"rng(d, G, {n})", "True{}", cb("y => rng(d, G, y)", cc, n, sym("Nat", n, cc, "hn")), "hr")
    qs_ = ["q"] + [f"(q + {i} : U32)" for i in (1, 2, 3)]
    def wr(a, i):
        for m in range(i, 4): a = f"Array.set(U32, {a}, {qs_[m]}, 0)"
        return f"Array.set(U32, {a}, e, 0)"
    eK = 3 + (c + 2) // 4
    L = [f"  +hr = RG15(d, G, {n}, hG, hb)", f"  +r1 = rng.S{c}(d, G, Q, {hr2})", f"  +r2 = rng.S0(d, {R[1]}, 1n+Q, r1)", f"  +r3 = rng.S0(d, {R[2]}, 2n+Q, r2)", f"  +r4 = rng.S0(d, {R[3]}, 3n+Q, r3)"]
    L.append(f"  +hbc = Nt.lt.rw({15+c}n+{dd('Q')}, 15n+{n}, {BD}, {cong('Nat', 'Nat', 'y => 15n+y', cc, n, sym('Nat', n, cc, 'hn'))}, hb)")
    top = (15 + c) // 4; tr_ = (15 + c) % 4
    L.append(f"  +hq{top} = Nt.lt.rw({top}n+Q, Pk.q4({15+c}n+{dd('Q')}), {P2}, {sym('Nat', f'Pk.q4({15+c}n+{dd(chr(81))})', f'{top}n+Q', cong('Nat', 'Nat', f'y => {top}n+y', f'Pk.q4({pl(tr_, dd(chr(81)))})', 'Q', f'Pk.q4.c{tr_}(Q)'))}, Pk.q4.lt({15+c}n+{dd('Q')}, {P2}, hbc))")
    for i in reversed(range(top)): L.append(f"  +hq{i} = Pk.lt.pred({pl(i, 'Q')}, {P2}, hq{i+1})")
    L.append(f"  +bQ = Nt.lelt(3n+Q, 3n+{dd('Q')}, {BD}, Nt.le.trans(Q, Nat.double(Q), {dd('Q')}, Nt.LE2(Q), Nt.LE2(Nat.double(Q))), Nt.lt.k({12+c}n, 3n+{dd('Q')}, {BD}, hbc))")
    L.append(f"  +b2 = Pk.lt.pred(2n+Q, {BD}, bQ)"); L.append(f"  +b1 = Pk.lt.pred(1n+Q, {BD}, b2)")
    er = (14 + c) % 4
    L.append(f"  +eK = {tr('Nat', 'U32.to_nat(e)', f'Pk.q4(14n+{n})', f'{eK}n+Q', 'ee', tr('Nat', f'Pk.q4(14n+{n})', f'Pk.q4({14+c}n+{dd(chr(81))})', f'{eK}n+Q', cong('Nat', 'Nat', 'y => Pk.q4(14n+y)', n, cc, 'hn'), cong('Nat', 'Nat', f'y => {eK}n+y', f'Pk.q4({pl(er, dd(chr(81)))})', 'Q', f'Pk.q4.c{er}(Q)')))}")
    le = lambda K: f"Nt.le.rw({n}, {cc}, {dd(K)}, hn, Nt.add.le.l({c}n, {4*int(K.split('n+')[0])}n, {dd('Q')}, {{==}}))"
    steps = [(cong(AP, AU, f"r => F.wipe_got(r, q, {8*c}, e)", f"Array.get(U32, {A0}, q)", f"({A0}, {g0})", f"GET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, eq, hq0)"), wr(f"Array.set(U32, {A0}, q, {v0})", 1)),
      (cong(AU, AU, f"z => {wr('z', 1)}", f"Array.set(U32, {A0}, q, {v0})", arr(put(GT("G", "os"), "Q", v0)), f"SET(d, hd, {GT('G', 'os')}, {gperf('G', 'os')}, q, Q, {v0}, eq, hq0)"), wr(arr(put(GT("G", "os"), "Q", v0)), 1)),
      (cong("U32", AU, f"z => {wr(arr(put(GT('G', 'os'), 'Q', 'z')), 1)}", v0, oq, f"MK{c}(d, os, G, Q, hq0, hn, hr)"), wr(arr(put(GT("G", "os"), "Q", oq)), 1)),
      (cong(BT, AU, f"z => {wr(arr('z'), 1)}", put(GT("G", "os"), "Q", oq), pks(To, dd("1n+Q"), R[1]), chain(BT, put(GT("G", "os"), "Q", oq), (cong("Nat", BT, f"y => {put(pks(To, 'y', 'G'), 'Q', oq)}", n, cc, "hn"), put(pks(To, cc, "G"), "Q", oq)), (f"pks.S{c}(d, G, {To}, Q, {oq}, hq0, Pk.packr.perf(d, os), {hr2})", pks(put(To, "Q", oq), dd("1n+Q"), R[1])), (cT(f"z => {pks('z', dd('1n+Q'), R[1])}", put(To, "Q", oq), To, f"pz(d, {To}, Q)"), pks(To, dd("1n+Q"), R[1])))), wr(st(1), 1))]
    for i in (1, 2, 3):
        steps.append((cong(AU, AU, f"z => {wr('z', i+1)}", f"Array.set(U32, {st(i)}, {qs_[i]}, 0)", st(i + 1), f"Z0(d, hd, os, {R[i]}, {i}n+Q, {qs_[i]}, UA{i}(d, h2, q, Q, eq, {['', 'b1', 'b2', 'bQ'][i]}), hq{i}, {le(f'{i}n+Q')}, r{i})"), wr(st(i + 1), i + 1)))
    nil = lambda i, K: chain(AU, arr(pks(To, dd(f"{i}n+Q"), R[i])), *( [(cong(LU, AU, f"z => {arr(pks(To, dd(f'{i}n+Q'), 'z'))}", R[i], f"drop({K}n, G)", d16p(i)), arr(pks(To, dd(f"{i}n+Q"), f"drop({K}n, G)"))), (cong(LU, AU, f"z => {arr(pks(To, dd(f'{i}n+Q'), 'z'))}", f"drop({K}n, G)", "[]", f"dn({K}n, G, Nt.lt.le2({ln('G')}, 16n, {K+1}n, hG, {{==}}))"), arr(To))]))
    def d16p(i): return f"d16.eq(G, {k}n)" if i == 4 else tr(LU, R[5], f"drop(4n, drop({16-c}n, G))", f"drop({20-c}n, G)", cong(LU, LU, "z => drop(4n, z)", R[4], f"drop({16-c}n, G)", f"d16.eq(G, {k}n)"), f"drop.add({16-c}n, 4n, G)")
    if eK == 3:
        steps.append((cong(AU, AU, "z => Array.set(U32, z, e, 0)", st(4), arr(To), nil(4, 16 - c)), f"Array.set(U32, {arr(To)}, e, 0)"))
        steps.append((f"Z1(d, hd, os, 3n+Q, e, eK, hq3, {le('3n+Q')})", arr(To)))
    else:
        steps.append((f"Z0(d, hd, os, {R[4]}, 4n+Q, e, eK, hq4, {le('4n+Q')}, r4)", st(5)))
        steps.append((nil(5, 20 - c), arr(To)))
    L.append(schain(AU, WG(str(8 * c)), steps))
    w(defn(f"WIPE{c}", WC + [("hn", eq(n, cc, "Nat"))], eq(WG(str(8 * c)), arr(To), AU), "\n".join(L)))
w(defn("WIPEd", WC + [("c", "Nat"), ("hc", lt("c", "4n")), ("hn", eq(n, f"Nat.add(c, {dd('Q')})", "Nat"))], eq(WG(MEQ("c")), arr(To), AU), "  match c:\n" + FS4(lambda c: f"WIPE{c}({args(WC)}, hn)") + f"    case 4n+(+k):\n      Pk.lt4.no({eq(WG(MEQ('4n+k')), arr(To), AU)}, k, hc)"))
WW = HD + [("os", LU), ("G", LU), ("pos", "U32"), ("hP", eq("U32.to_nat(pos)", n, "Nat")), ("hb", lt(f"15n+{n}", BD)), ("hG", lt(ln("G"), "16n"))]
eE = "U32.shrn((pos + 14 : U32), 2n)"
W_ = lambda s_: f"F.wipe_got(Array.get(U32, {A0}, U32.shrn(pos, 2n)), U32.shrn(pos, 2n), {s_}, {eE})"
w(defn("WIPE", WW, eq(f"F.wipe({A0}, pos)", arr(To), AU), f'''  +eof = {cong("U32", "U32", "y => U32.shln(y, 3n)", of, f"Pk.c4({c_})", tr("U32", of, "Pk.c4(Pk.r4(U32.to_nat(pos)))", f"Pk.c4({c_})", "Pk.idx.r(pos)", cong("Nat", "U32", "y => Pk.c4(Pk.r4(y))", "U32.to_nat(pos)", n, "hP")))}
  +eq1 = {tr("Nat", "U32.to_nat(U32.shrn(pos, 2n))", "Pk.q4(U32.to_nat(pos))", Q_, "Pk.idx.q(pos)", cong("Nat", "Nat", "y => Pk.q4(y)", "U32.to_nat(pos)", n, "hP"))}
  +ee = {tr("Nat", f"U32.to_nat({eE})", "Pk.q4(U32.to_nat((pos + 14 : U32)))", f"Pk.q4(14n+{n})", "Pk.idx.q((pos + 14 : U32))", cong("Nat", "Nat", "y => Pk.q4(y)", "U32.to_nat((pos + 14 : U32))", f"14n+{n}", f"UA14(d, h2, pos, {n}, hP, Pk.lt.pred(14n+{n}, {BD}, hb))"))}
  {tr(AU, W_(so), W_(MEQ(c_)), arr(To), cong("U32", AU, f"z => {W_('z')}", so, MEQ(c_), "eof"), f"WIPEd(d, hd, h2, os, G, {Q_}, U32.shrn(pos, 2n), {eE}, eq1, ee, hb, hG, {c_}, Pk.r4.lt({n}), Ob.dec4({n}))")}''', "Exported: the wipe leaves the output alone in the window"))
