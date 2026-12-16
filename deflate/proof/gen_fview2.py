# The second half of gen_fview.py: the view and its steps.
CO = 'List<&2, Bool>'
G = "+rs: List<&2, U32>, +E: Nat"
ST = "+ip: U32, +lo: U32, +hi: U32, +bc: U32"
dd = lambda x: f"Ob.dd({x})"
B64 = lambda l, h: f"Fb.B64({l}, {h})"
Z = lambda n: f"S.zeros({n})"
L32 = lt("S.blen(A)", "32n")
def wp(ip, lo, hi, bc, V, I="I", B="B", z="z", P0="P0", j="j", X="X", A_="A"):
    return [eq(f"U32.to_nat({ip})", I, "Nat"), eq(f"U32.to_nat({bc})", B, "Nat"), eq(add(B, z), "64n", "Nat"), eq(bl(X), B, "Nat"),
            eq(B64(lo, hi), A(X, Z(z)), LB), eq(A(X, byt(dd(I))), V, LB), eq(A(A_, byt(P0)), V, LB), eq(add(j, P0), dd(I), "Nat"),
            eq(add(bl(A_), f"Rd.e8({j})"), B, "Nat"), lt(bl(A_), "32n")]
def sig(ts): return ts[0] if len(ts) == 1 else f"Sigma<&2, &2, {ts[0]}, _ => {sig(ts[1:])}>"
def tup(ts): return ts[0] if len(ts) == 1 else f"({ts[0]}, {tup(ts[1:])})"
def unp(var, names, body, ind):  # open a nested pair named var
    s = " " * ind
    if len(names) == 1: return body(var, ind)
    r = f"r{len(names)}"
    last = len(names) == 2
    return f"{s}match {var}:\n{s}  case (+{names[0]}, +{names[1] if last else r}):\n" + (body(None, ind + 4) if last else unp(r, names[1:], body, ind + 4))
HN = ["hI", "hB", "hz", "hX", "h64", "hV", "hA", "hj", "hl", "h32"]
WT = "Wn{+I, +B, +z, +P0, +j, +X, +A}"
def openw(h, body, ind):  # open a WF named h
    s = " " * ind
    return f"{s}match {h}:\n{s}  case (+w, +p):\n{s}    match w:\n{s}      case {WT}:\n" + unp("p", HN, body, ind + 8)
WF = lambda ip, lo, hi, bc, V: f"WF(rs, E, {ip}, {lo}, {hi}, {bc}, {V})"
w(f'''# The view
# --------

# the witness of a view: I the next word, B the bits X in the buffer (z
# zeros above them); A and the bytes from P0 to word I's are the same bits
type Wn is Data:
  Wn{{I: Nat, B: Nat, z: Nat, P0: Nat, j: Nat, X: List<&2, Bool>, A: List<&2, Bool>}}

def WP({G}, {ST}, +V: {CO}, +w: Wn) -> Data:
  match w:
    case {WT}:
      {sig(wp("ip", "lo", "hi", "bc", "V"))}

# Exported: the loop's reader views V
def WF({G}, {ST}, +V: {CO}) -> Data:
  Sigma<&2, &2, Wn, w => WP(rs, E, ip, lo, hi, bc, V, w)>

# Room
# ----

def e8.ge(+x: Nat, +h: {eq("Nat.is_lt(Rd.e8(x), 64n)", "False{}", "Bool")}) -> {eq("Nat.is_lt(x, 8n)", "False{}", "Bool")}:
''')
def e8ge2(i, ind):
    s = " " * ind; v = "x" if i == 0 else f"x{i}"
    T = eq(f"Nat.is_lt({i}n, 8n)" if i else "Nat.is_lt(0n, 8n)", "False{}", "Bool")
    if i == 8: return f"{s}Nt.lt0(x8)\n"
    return f"{s}match {v}:\n{s}  case 0n:\n{s}    Arr.C1.Bool.clash.tf({T}, h)\n{s}  case 1n+(+x{i+1}):\n" + e8ge2(i + 1, ind + 4)
w(e8ge2(0, 2))
w(f'''
def sub.ge(+E: Nat, +P: Nat, +h: {eq("Nat.is_lt(Nat.sub(E, P), 8n)", "False{}", "Bool")}) -> {lt("8n+P", "1n+E")}:
  match E P:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({lt("8n", "1n")}, h)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({lt("9n+q", "1n")}, h)
    case 1n+(+e) 0n:
      Nt.ge.lt(1n+e, 8n, h)
    case 1n+(+e) 1n+(+q):
      sub.ge(e, q, h)

def ge.part(c: Bool, +B: Nat, +y: Nat, +hB: {lt("B", "65n")}, +h: {eq(f"Nat.is_lt({add('B','y')}, 128n)", "False{}", "Bool")}, +hc: {eq("Nat.is_lt(y, 64n)", "c", "Bool")}) -> {eq("Nat.is_lt(y, 64n)", "False{}", "Bool")}:
  match c:
    case False{{}}:
      hc
    case True{{}}:
      +e = Nt.lt.add2(y, 64n, B, 64n, hc, hB)
      +e2 = Nt.lt.rw({add('B','y')}, {add('y','B')}, 128n, Nt.add.comm(B, y), e)
      Arr.C1.Bool.clash.tf({eq("Nat.is_lt(y, 64n)", "False{}", "Bool")}, {tr("Bool", "True{}", f"Nat.is_lt({add('B','y')}, 128n)", "False{}", sym("Bool", f"Nat.is_lt({add('B','y')}, 128n)", "True{}", "e2"), "h")})

# 128 bits of view: 8 bytes past the buffer are the input's
def ROOM({G}, +P: Nat, +B: Nat, +X: {CO}, +V: {CO}, +hX: {eq(bl("X"), "B", "Nat")}, +hB: {lt("B", "65n")}, +hV: {eq(A("X", byt("P")), "V", LB)}, +h: {eq(f"Nat.is_lt({bl('V')}, 128n)", "False{}", "Bool")}) -> {lt(f"8n+{'P'}", "1n+E")}:
  +eL = {chain("Nat", bl("V"), (cong(LB, "Nat", "y => S.blen(y)", "V", A("X", byt("P")), sym(LB, A("X", byt("P")), "V", "hV")), bl(A("X", byt("P")))), (f"RB.app.len(X, {byt('P')})", add(bl("X"), bl(byt("P")))), (CN(f"y => {add('y', bl(byt('P')))}", bl("X"), "B", "hX"), add("B", bl(byt("P")))), (CN("y => Nat.add(B, y)", bl(byt("P")), f"Rd.e8(Nat.sub(E, {'P'}))", f"seg.len(Nat.sub(E, {'P'}), rs, {'P'})"), add("B", f"Rd.e8(Nat.sub(E, {'P'}))")))}
  +y = Rd.e8(Nat.sub(E, {"P"}))
  +h2 = {tr("Bool", f"Nat.is_lt({add('B','y')}, 128n)", f"Nat.is_lt({bl('V')}, 128n)", "False{}", cong("Nat", "Bool", "q => Nat.is_lt(q, 128n)", add("B", "y"), bl("V"), sym("Nat", bl("V"), add("B", "y"), "eL")), "h")}
  sub.ge(E, {"P"}, e8.ge(Nat.sub(E, {"P"}), ge.part(Nat.is_lt(y, 64n), B, y, hB, h2, {{==}})))

# Taking bits
# -----------

# X starts with a when X ++ Y is a ++ V and X is no shorter
def PX(+a: {CO}, +X: {CO}, +Y: {CO}, +V: {CO}, +hl: {eq(f"Nat.is_lt({bl('X')}, {bl('a')})", "False{}", "Bool")}, +h: {eq(A("X", "Y"), A("a", "V"), LB)}) -> Sigma<&2, &2, {CO}, X2 => Sigma<&2, &2, {eq("X", A("a", "X2"), LB)}, _ => {eq(A("X2", "Y"), "V", LB)}>>:
  match a X:
    case Nil{{}} Nil{{}}:
      ([], ({{==}}, h))
    case Nil{{}} Con{{+x, +xs}}:
      (Con{{x, xs}}, ({{==}}, h))
    case Con{{+b, +bs}} Nil{{}}:
      Arr.C1.Bool.clash.tf(Sigma<&2, &2, {CO}, X2 => Sigma<&2, &2, {eq("[]", A("Con{b, bs}", "X2"), LB)}, _ => {eq(A("X2", "Y"), "V", LB)}>>, hl)
    case Con{{+b, +bs}} Con{{+x, +xs}}:
      PX.up(b, bs, x, xs, Y, V, {cong(LB, "Bool", "y => RB.hd(y)", A("Con{x, xs}", "Y"), A("Con{b, bs}", "V"), "h")}, PX(bs, xs, Y, V, hl, {cong(LB, LB, "y => RB.tl(y)", A("Con{x, xs}", "Y"), A("Con{b, bs}", "V"), "h")}))

# what is left of A ++ the bytes from P0 when l bits are gone: A2 ++ those
# from P2, and the count
def CR({G}, +V: {CO}, +Dd: Nat, +S0: Nat, +l: Nat, +A2: {CO}, +j2: Nat, +P2: Nat) -> Data:
  {sig([eq(A("A2", byt("P2")), "V", LB), eq(add("j2", "P2"), "Dd", "Nat"), eq(add("l", add(bl("A2"), "Rd.e8(j2)")), "S0", "Nat"), lt(bl("A2"), "32n")])}

def CS({G}, +V: {CO}, +Dd: Nat, +S0: Nat, +l: Nat) -> Data:
  Sigma<&2, &2, {CO}, A2 => Sigma<&2, &2, Nat, j2 => Sigma<&2, &2, Nat, P2 => CR(rs, E, V, Dd, S0, l, A2, j2, P2)>>>

def CS.up({G}, +V: {CO}, +Dd: Nat, +S0: Nat, +l: Nat, c: CS(rs, E, V, Dd, S0, l)) -> CS(rs, E, V, Dd, 1n+S0, 1n+l):
  match c:
    case (+A2, +c2):
      match c2:
        case (+j2, +c3):
          match c3:
            case (+P2, +c4):
{unp("c4", ["h1", "h2", "h3", "h4"], lambda v, i: " " * i + f"(A2, (j2, (P2, (h1, (h2, ({CN('y => 1n+y', add('l', add(bl('A2'), 'Rd.e8(j2)')), 'S0', 'h3')}, h4))))))" + chr(10), 14)}
def CONS({G}, +a: {CO}, +A: {CO}, +j: Nat, +P0: Nat, +V: {CO}, +Dd: Nat, +hd: {eq(add("j", "P0"), "Dd", "Nat")}, +hE: {lt("Dd", "1n+E")}, +h: {eq(A("A", byt("P0")), A("a", "V"), LB)}, +hl: {eq(f"Nat.is_lt({add(bl('A'), 'Rd.e8(j)')}, {bl('a')})", "False{}", "Bool")}, +h32: {lt(bl("A"), "32n")}) -> CS(rs, E, V, Dd, {add(bl('A'), 'Rd.e8(j)')}, {bl('a')}):
  match a:
    case Nil{{}}:
      (A, (j, (P0, (h, (hd, ({{==}}, h32))))))
    case Con{{+b, +bs}}:
      match A:
        case Con{{+x, +xs}}:
          CS.up(rs, E, V, Dd, {add(bl('xs'), 'Rd.e8(j)')}, {bl('bs')}, CONS(rs, E, bs, xs, j, P0, V, Dd, hd, hE, {cong(LB, LB, "y => RB.tl(y)", A("Con{x, xs}", byt("P0")), A("Con{b, bs}", "V"), "h")}, hl, Pk.lt.pred({bl("xs")}, 32n, h32)))
        case Nil{{}}:
          match j:
            case 0n:
              Arr.C1.Bool.clash.tf(CS(rs, E, V, Dd, 0n, 1n+{bl('bs')}), hl)
            case 1n+(+i):
              +v = Pk.Sp(rs, P0)
              +x7 = S.bitsn(7n, U32.shrn(v, 1n))
              +hP = Nt.lt.k(i, P0, E, Nt.le.rwb(1n+Nat.add(i, P0), E, E, {{==}}, {tr("Bool", "Nat.is_lt(1n+Nat.add(i, P0), 1n+E)", "Nat.is_lt(Dd, 1n+E)", "True{}", cong("Nat", "Bool", "y => Nat.is_lt(y, 1n+E)", "1n+Nat.add(i, P0)", "Dd", "hd"), "hE")}))
              +h2 = {tr(LB, A("x7", byt("1n+P0")), "RB.tl(" + byt("P0") + ")", A("bs", "V"), cong(LB, LB, "y => RB.tl(y)", A(bn("8n", "v"), byt("1n+P0")), byt("P0"), sym(LB, byt("P0"), A(bn("8n", "v"), byt("1n+P0")), "byt.s(rs, E, P0, hP)")), cong(LB, LB, "y => RB.tl(y)", byt("P0"), A("Con{b, bs}", "V"), "h"))}
              CS.up(rs, E, V, Dd, 7n+Rd.e8(i), {bl('bs')}, CONS(rs, E, bs, x7, i, 1n+P0, V, Dd, {tr("Nat", add("i", "1n+P0"), "1n+Nat.add(i, P0)", "Dd", "Arr.C4.Nat.add_succ(i, P0)", "hd")}, hE, h2, hl, {{==}}))

''')
s = o.pop()
s = s.replace("# what is left of A ++", f'''@@''', 1) if False else s
i = s.index("# X starts with a when")
up = f'''def PX.up(+b: Bool, +bs: {CO}, +x: Bool, +xs: {CO}, +Y: {CO}, +V: {CO}, +hh: {eq("x", "b", "Bool")}, r: Sigma<&2, &2, {CO}, X2 => Sigma<&2, &2, {eq("xs", A("bs", "X2"), LB)}, _ => {eq(A("X2", "Y"), "V", LB)}>>) -> Sigma<&2, &2, {CO}, X2 => Sigma<&2, &2, {eq("Con{x, xs}", A("Con{b, bs}", "X2"), LB)}, _ => {eq(A("X2", "Y"), "V", LB)}>>:
  match r:
    case (+X2, +q):
      match q:
        case (+e1, +e2):
          (X2, ({tr(LB, "Con{x, xs}", "Con{b, xs}", "Con{b, S.app(bs, X2)}", cong("Bool", LB, "y => Con{y, xs}", "x", "b", "hh"), cong(LB, LB, "y => Con{b, y}", "xs", "S.app(bs, X2)", "e1"))}, e2))

'''
w(s[:i] + up + s[i:])
exec(open("gen_fview3.py").read()) if __import__("os").path.exists("gen_fview3.py") else None
