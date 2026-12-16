# The fifth part of gen_fout.py: puts, copies and the wipe.
w('''# More than four words
# --------------------

def c16(+os: List<&2, U32>, +Dd: Nat) -> List<&2, U32>:
  Ob.cpy(4n, Ob.cpy(4n, Ob.cpy(4n, Ob.cpy(4n, os, Dd), Dd), Dd), Dd)

def d16(+G: List<&2, U32>) -> List<&2, U32>:
  drop(4n, drop(4n, drop(4n, drop(4n, G))))

def cq(n: Nat, +os: List<&2, U32>, +Dd: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      os
    case 1n+(+p):
      cq(p, c16(os, Dd), Dd)

def dq(n: Nat, +G: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      G
    case 1n+(+p):
      dq(p, d16(G))

def IV.four(+d: Nat, +Dd: Nat, +cs: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +Q: Nat, +J: Nat, +i: IV(d, Dd, cs, os, G, Q, J)) -> IV(d, Dd, cs, c16(os, Dd), d16(G), 4n+Q, 4n+J):
  +o1 = Ob.cpy(4n, os, Dd)
  +o2 = Ob.cpy(4n, o1, Dd)
  +o3 = Ob.cpy(4n, o2, Dd)
  +g1 = drop(4n, G)
  +g2 = drop(4n, g1)
  +g3 = drop(4n, g2)
  IV.up(d, Dd, cs, o3, g3, 3n+Q, 3n+J, IV.up(d, Dd, cs, o2, g2, 2n+Q, 2n+J, IV.up(d, Dd, cs, o1, g1, 1n+Q, 1n+J, IV.up(d, Dd, cs, os, G, Q, J, i))))

def add16(+a: Nat, +b: Nat) -> {Nat.add(a, 16n+b) == 16n+Nat.add(a, b) : Nat}:
  Equal.trans(Nat, Nat.add(a, 16n+b), Nat.add(16n+b, a), 16n+Nat.add(a, b), Nt.add.comm(a, 16n+b), Equal.cong(Nat, Nat, y => 16n+y, Nat.add(b, a), Nat.add(a, b), Nt.add.comm(b, a)))

def AB16(+X: Nat, +Y: Nat, +B: Nat, +h: {Nat.is_lt(16n+Nat.add(X, Y), 1n+B) == True{} : Bool}) -> {Nat.is_lt(15n+Y, B) == True{} : Bool}:
  Nt.le.trans(16n+Y, 16n+Nat.add(X, Y), B, Nt.le.addl(X, Y), h)

''')
CF = lambda a: f"F.Cf{{{a}}}"; CFT = "F.Cf"
XX = lambda n: f"Ob.dd(Ob.dd({n}))"
mctx = [("!n", "Nat")] + HD + [("Dd", "Nat"), ("cs", "Nat"), ("hc", lt("cs", "4n")), ("h4", F0("Nat.is_lt(Dd, 4n)")), ("os", LU), ("G", LU), ("Q", "Nat"), ("J", "Nat"), ("q", "U32"), ("j", "U32"), ("eq", eq("U32.to_nat(q)", "Q", "Nat")), ("ej", eq("U32.to_nat(j)", "J", "Nat")), ("hb", lt(f"Nat.add({XX('n')}, {dd('Q')})", f"1n+{BD}")), ("hjq", lt("4n+J", "Q")), ("i", "IV(d, Dd, cs, os, G, Q, J)")]
A0 = AR("G", "os"); A4 = AR("d16(G)", "c16(os, Dd)")
def opened(ind):
    f4 = f"F.cp_four({A0}, q, j, {s8}, 0, 4294967295)"
    nm = [m[0].lstrip("!") for m in mctx]
    return f'''{f"+hbb = AB16({XX('p')}, {dd('Q')}, {BD}, hb)"}
{" " * ind}+hq = Pk.q4.lt({dd("Q")}, {P2}, Nt.lt.k(15n, {dd("Q")}, {BD}, hbb))
{" " * ind}+hqQ = Nt.lt.rw(Q, Pk.q4({dd("Q")}), {P2}, Equal.sym(Nat, Pk.q4({dd("Q")}), Q, Pk.q4.c0(Q)), hq)
{" " * ind}+ho = {sym("U32", at(T_("os"), "Q"), "0", "RO0(d, os, Q, hqQ, hn)")}
{" " * ind}FOUR0(d, hd, h2, Dd, cs, hc, h4, os, G, Q, J, q, j, eq, ej, 0, ho, hbb, hjq, hn, hS, hD, hr)'''
fctx = [m for m in mctx if m[0] not in ("!n", "hb", "i")] + [("p", "Nat"), ("hb", lt(f"16n+Nat.add({XX('p')}, {dd('Q')})", f"1n+{BD}")), ("!i", "IV(d, Dd, cs, os, G, Q, J)")]
w(defn("FOUR", fctx, eq(f"F.cp_four({A0}, q, j, {s8}, 0, 4294967295)", A4, AU), unp("i", IH, opened, 2)))
w(defn("MORE", mctx, eq(f"F.cp_more(n, {CF(A0)}, q, j, {s8})", CF(AR("dq(n, G)", "cq(n, os, Dd)")), CFT), f'''  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      +hbb = AB16({XX("p")}, {dd("Q")}, {BD}, hb)
      +bq = Nt.lt.k(11n, 4n+{dd("Q")}, {BD}, hbb)
      +hbQ = Nt.lelt(4n+Q, 4n+{dd("Q")}, {BD}, Nt.le.trans(Q, Nat.double(Q), {dd("Q")}, Nt.LE2(Q), Nt.LE2(Nat.double(Q))), bq)
      +bJ = Nt.lelt(4n+J, Q, {BD}, Nt.lt.le1(4n+J, Q, hjq), Nt.lt.k(4n, Q, {BD}, hbQ))
      {tr(CFT, f"F.cp_more(p, {CF(f'F.cp_four({A0}, q, j, {s8}, 0, 4294967295)')}, (q + 4 : U32), (j + 4 : U32), {s8})", f"F.cp_more(p, {CF(A4)}, (q + 4 : U32), (j + 4 : U32), {s8})", CF(AR("dq(p, d16(G))", "cq(p, c16(os, Dd), Dd)")), cong(AU, CFT, f"z => F.cp_more(p, {CF('z')}, (q + 4 : U32), (j + 4 : U32), {s8})", f"F.cp_four({A0}, q, j, {s8}, 0, 4294967295)", A4, f"FOUR({args(fctx)})"), f"MORE(p, d, hd, h2, Dd, cs, hc, h4, c16(os, Dd), d16(G), 4n+Q, 4n+J, (q + 4 : U32), (j + 4 : U32), UA4(d, h2, q, Q, eq, hbQ), UA4(d, h2, j, J, ej, bJ), Nt.lt.rw(Nat.add({XX('p')}, 16n+{dd('Q')}), 16n+Nat.add({XX('p')}, {dd('Q')}), 1n+{BD}, add16({XX('p')}, {dd('Q')}), hb), hjq, IV.four(d, Dd, cs, os, G, Q, J, i))")}'''))
w('''# The lists a copy leaves
# -----------------------

def drop.add(a: Nat, +b: Nat, +G: List<&2, U32>) -> {drop(b, drop(a, G)) == drop(Nat.add(a, b), G) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      match G:
        case Nil{}:
          drop.nil(b)
        case Con{+x, +r}:
          drop.add(p, b, r)

def c16.eq(+os: List<&2, U32>, +Dd: Nat, +k: Nat) -> {Ob.cpy(4n, Ob.cpy(4n, Ob.cpy(4n, Ob.cpy(k, os, Dd), Dd), Dd), Dd) == Ob.cpy(Nat.add(k, 12n), os, Dd) : List<&2, U32>}:
  +o = Ob.cpy(k, os, Dd)
  +e1 = Equal.sym(List<&2, U32>, Ob.cpy(8n, o, Dd), Ob.cpy(4n, Ob.cpy(4n, o, Dd), Dd), Oc.cpy.add(4n, 4n, o, Dd))
  Equal.trans(List<&2, U32>, Ob.cpy(4n, Ob.cpy(4n, Ob.cpy(4n, o, Dd), Dd), Dd), Ob.cpy(4n, Ob.cpy(8n, o, Dd), Dd), Ob.cpy(Nat.add(k, 12n), os, Dd), Equal.cong(List<&2, U32>, List<&2, U32>, z => Ob.cpy(4n, z, Dd), Ob.cpy(4n, Ob.cpy(4n, o, Dd), Dd), Ob.cpy(8n, o, Dd), e1),
    Equal.trans(List<&2, U32>, Ob.cpy(4n, Ob.cpy(8n, o, Dd), Dd), Ob.cpy(12n, o, Dd), Ob.cpy(Nat.add(k, 12n), os, Dd), Equal.sym(List<&2, U32>, Ob.cpy(12n, o, Dd), Ob.cpy(4n, Ob.cpy(8n, o, Dd), Dd), Oc.cpy.add(8n, 4n, o, Dd)), Equal.sym(List<&2, U32>, Ob.cpy(Nat.add(k, 12n), os, Dd), Ob.cpy(12n, o, Dd), Oc.cpy.add(k, 12n, os, Dd))))

def d16.eq(+G: List<&2, U32>, +k: Nat) -> {drop(4n, drop(4n, drop(4n, drop(k, G)))) == drop(Nat.add(k, 12n), G) : List<&2, U32>}:
  +o = drop(k, G)
  Equal.trans(List<&2, U32>, drop(4n, drop(4n, drop(4n, o))), drop(4n, drop(8n, o)), drop(Nat.add(k, 12n), G), Equal.cong(List<&2, U32>, List<&2, U32>, z => drop(4n, z), drop(4n, drop(4n, o)), drop(8n, o), drop.add(4n, 4n, o)),
    Equal.trans(List<&2, U32>, drop(4n, drop(8n, o)), drop(12n, o), drop(Nat.add(k, 12n), G), drop.add(8n, 4n, o), drop.add(k, 12n, G)))

def cq.eq(n: Nat, +os: List<&2, U32>, +Dd: Nat) -> {cq(n, os, Dd) == Ob.cpy(Ob.dd(Ob.dd(n)), os, Dd) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, cq(p, c16(os, Dd), Dd), Ob.cpy(Ob.dd(Ob.dd(p)), c16(os, Dd), Dd), Ob.cpy(16n+Ob.dd(Ob.dd(p)), os, Dd), cq.eq(p, c16(os, Dd), Dd),
        Equal.trans(List<&2, U32>, Ob.cpy(Ob.dd(Ob.dd(p)), c16(os, Dd), Dd), Ob.cpy(Ob.dd(Ob.dd(p)), Ob.cpy(16n, os, Dd), Dd), Ob.cpy(16n+Ob.dd(Ob.dd(p)), os, Dd), Equal.cong(List<&2, U32>, List<&2, U32>, z => Ob.cpy(Ob.dd(Ob.dd(p)), z, Dd), c16(os, Dd), Ob.cpy(16n, os, Dd), c16.eq(os, Dd, 4n)),
          Equal.sym(List<&2, U32>, Ob.cpy(16n+Ob.dd(Ob.dd(p)), os, Dd), Ob.cpy(Ob.dd(Ob.dd(p)), Ob.cpy(16n, os, Dd), Dd), Oc.cpy.add(16n, Ob.dd(Ob.dd(p)), os, Dd))))

def dq.eq(n: Nat, +G: List<&2, U32>) -> {dq(n, G) == drop(Ob.dd(Ob.dd(n)), G) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, dq(p, d16(G)), drop(Ob.dd(Ob.dd(p)), d16(G)), drop(16n+Ob.dd(Ob.dd(p)), G), dq.eq(p, d16(G)),
        Equal.trans(List<&2, U32>, drop(Ob.dd(Ob.dd(p)), d16(G)), drop(Ob.dd(Ob.dd(p)), drop(16n, G)), drop(16n+Ob.dd(Ob.dd(p)), G), Equal.cong(List<&2, U32>, List<&2, U32>, z => drop(Ob.dd(Ob.dd(p)), z), d16(G), drop(16n, G), d16.eq(G, 4n)), drop.add(16n, Ob.dd(Ob.dd(p)), G)))

# x bytes copied too many, then F: garbage
def xg(x: Nat, +os: List<&2, U32>, +Dd: Nat, +G: List<&2, U32>) -> List<&2, U32>:
  match x:
    case 0n:
      G
    case 1n+(+p):
      +b = Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd))
      Con{b, xg(p, Con{b, os}, Dd, G)}

def xg.eq(+d: Nat, x: Nat, +os: List<&2, U32>, +Dd: Nat, +G: List<&2, U32>) -> {pks(d, G, Pk.packr(d, Ob.cpy(x, os, Dd)), Pk.lenn(Ob.cpy(x, os, Dd))) == pks(d, xg(x, os, Dd, G), Pk.packr(d, os), Pk.lenn(os)) : Arr.D.BT}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      xg.eq(d, p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, Dd, G)

def drop.lt(L: Nat, +G: List<&2, U32>, +B: Nat, +h: {Nat.is_lt(Pk.lenn(G), B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(drop(L, G)), B) == True{} : Bool}:
  match L:
    case 0n:
      h
    case 1n+(+p):
      match G:
        case Nil{}:
          h
        case Con{+b, +r}:
          drop.lt(p, r, B, Pk.lt.pred(Pk.lenn(r), B, h))

# its length: what a copy overwrote makes room for what it left
def xg.len(x: Nat, +B: Nat, +os: List<&2, U32>, +os2: List<&2, U32>, +Dd: Nat, +L: Nat, +G: List<&2, U32>, +hx: {Nat.is_lt(x, B) == True{} : Bool}, +h: {Nat.is_lt(Pk.lenn(G), B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(xg(x, os, Dd, drop(Nat.add(x, L), G))), B) == True{} : Bool}:
  match x B:
    case 0n B:
      drop.lt(L, G, B, h)
    case 1n+(+p) 0n:
      Nt.nolt0({Nat.is_lt(Pk.lenn(xg(1n+p, os, Dd, drop(Nat.add(1n+p, L), G))), 0n) == True{} : Bool}, 1n+p, hx)
    case 1n+(+p) 1n+(+C):
      match G:
        case Nil{}:
          xg.len.nil(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, Dd, C, hx)
        case Con{+g, +r}:
          xg.len(p, C, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, os2, Dd, L, r, hx, h)

''')
s = o.pop()
s = s.replace("# its length: what", '''def xg.len.nil(x: Nat, +os: List<&2, U32>, +Dd: Nat, +B: Nat, +hx: {Nat.is_lt(x, B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(xg(x, os, Dd, [])), B) == True{} : Bool}:
  match x B:
    case 0n B:
      hx
    case 1n+(+p) 0n:
      Nt.nolt0({Nat.is_lt(Pk.lenn(xg(1n+p, os, Dd, [])), 0n) == True{} : Bool}, 1n+p, hx)
    case 1n+(+p) 1n+(+C):
      xg.len.nil(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, Dd, C, hx)

# its length: what''').replace(" +os2: List<&2, U32>,", "").replace("Dd)), os}, os2,", "Dd)), os},")
w(s)
# arithmetic
w('''# n <= 15: no more words
def NM0(N: Nat, +h: {Cmp.is_gt(Nat.cmp(N, 15n)) == False{} : Bool}) -> {Pk.q4(Pk.q4(N)) == 0n : Nat}:
''')
def nm(i, ind):
    s = " " * ind; v = "N" if i == 0 else f"N{i}"
    if i == 16: return f"{s}Arr.C1.Bool.clash.tf({eq('Pk.q4(Pk.q4(16n+N16))', '0n', 'Nat')}, h)\n"
    return f"{s}match {v}:\n{s}  case 0n:\n{s}    {{==}}\n{s}  case 1n+(+N{i+1}):\n" + nm(i + 1, ind + 4)
w(nm(0, 2).replace("{==}", "{==}") + "\n")
def ALT(c, l="l", m="m"): return f"Sigma<&2, &2, Nat, x => Sigma<&2, &2, {eq(f'{16-c}n+{XX(m)}', f'Nat.add(x, 1n+{l})', 'Nat')}, _ => {lt('x', '16n')}>>"
w('''def prd4(+c: Nat, +a: Nat) -> Nat:
  match c:
    case 0n:
      a
    case 1n+(+p):
      prd4(p, Nt.prd(a))

''')
for c in range(4):
    body = "  match r r1:\n"
    for r in range(4):
        for r1 in range(4):
            kk = 1 + r + 4 * r1   # c + (1 + l) == kk + X
            x = 16 - kk
            body += f"    case {r}n {r1}n:\n"
            if kk >= c + 1:
                e = cong("Nat", "Nat", f"y => prd4({c+1}n, y)", f"{c+1}n+l", f"{kk}n+{XX('m')}", "h")
                body += f"      ({x}n, ({cong('Nat', 'Nat', f'y => {x+1}n+y', f'{kk-c-1}n+{XX(chr(109))}' if kk-c-1 else XX('m'), 'l', sym('Nat', 'l', f'{kk-c-1}n+{XX(chr(109))}' if kk-c-1 else XX('m'), e))}, {{==}}))\n"
            else:
                e = cong("Nat", "Nat", f"y => prd4({c+1}n, y)", f"{c+1}n+l", f"{kk}n+{XX('1n+m1')}", "h")
                body += f"      match m:\n        case 0n:\n          Nt.clash0({ALT(c, 'l', '0n')}, {c-kk}n+l, {cong('Nat', 'Nat', f'y => prd4({kk}n, y)', f'{kk}n', f'{c+1}n+l', sym('Nat', f'{c+1}n+l', f'{kk}n', 'h'))})\n        case 1n+(+m1):\n          ({x}n, ({cong('Nat', 'Nat', f'y => {x+1}n+y', f'{16+kk-c-1}n+{XX(chr(109)+chr(49))}', 'l', sym('Nat', 'l', f'{16+kk-c-1}n+{XX(chr(109)+chr(49))}', e))}, {{==}}))\n"
    w(f"def AL{c}.k(+r: Nat, +r1: Nat, +m: Nat, +l: Nat, +hr: {lt('r', '4n')}, +hr1: {lt('r1', '4n')}, +h: {eq(f'{c+1}n+l', f'1n+Nat.add(r, Ob.dd(Nat.add(r1, Ob.dd(m))))', 'Nat')}) -> {ALT(c)}:\n" + body + "".join(f"    case {a} {b}:\n      Pk.lt4.no({ALT(c)}, {v}, {hh})\n" for a, b, v, hh in [(f"{i}n", "4n+(+b)", "b", "hr1") for i in range(4)] + [("4n+(+a)", "r1", "a", "hr")]) + "\n")
    Nn = "N"
    w(defn(f"AL{c}", [("N", "Nat"), ("l", "Nat"), ("h", eq(f"{c+1}n+l", "1n+N", "Nat"))], ALT(c, "l", "Pk.q4(Pk.q4(N))"), f'''  +e = {chain("Nat", "N", ("Ob.dec4(N)", "Nat.add(Pk.r4(N), Ob.dd(Pk.q4(N)))"), (cong("Nat", "Nat", "y => Nat.add(Pk.r4(N), Ob.dd(y))", "Pk.q4(N)", "Nat.add(Pk.r4(Pk.q4(N)), Ob.dd(Pk.q4(Pk.q4(N))))", "Ob.dec4(Pk.q4(N))"), "Nat.add(Pk.r4(N), Ob.dd(Nat.add(Pk.r4(Pk.q4(N)), Ob.dd(Pk.q4(Pk.q4(N))))))"))}
  AL{c}.k(Pk.r4(N), Pk.r4(Pk.q4(N)), Pk.q4(Pk.q4(N)), l, Pk.r4.lt(N), Pk.r4.lt(Pk.q4(N)), {tr("Nat", f"{c+1}n+l", "1n+N", "1n+Nat.add(Pk.r4(N), Ob.dd(Nat.add(Pk.r4(Pk.q4(N)), Ob.dd(Pk.q4(Pk.q4(N))))))", "h", cong("Nat", "Nat", "y => 1n+y", "N", "Nat.add(Pk.r4(N), Ob.dd(Nat.add(Pk.r4(Pk.q4(N)), Ob.dd(Pk.q4(Pk.q4(N))))))", "e"))})'''))
if os.path.exists("gen_fout6.py"): exec(open("gen_fout6.py").read())
