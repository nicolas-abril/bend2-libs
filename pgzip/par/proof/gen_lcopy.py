# writes lcopy.bend: copies on lanes
import sys
def ch(T, *xs):
    # x0, e1, x1, e2, x2, ... -> a proof of {x0 == xn}
    if len(xs) == 3: return xs[1]
    return f"Equal.trans({T}, {xs[0]}, {xs[2]}, {xs[-1]}, {xs[1]}, {ch(T, *xs[2:])})"
def cong(A, B, f, a, b, e): return f"Equal.cong({A}, {B}, {f}, {a}, {b}, {e})"
def sym(T, a, b, e): return f"Equal.sym({T}, {a}, {b}, {e})"
def eqn(a, b, T): return "{" + f"{a} == {b} : {T}" + "}"
def tr(b): return eqn(b, "True{}", "Bool")
def fa(b): return eqn(b, "False{}", "Bool")
L = "List<&2, U32>"; A = "Array<U32>"; P = "Array<U32> & U32"; BT = "Arr.D.BT"
out = []
def d(name, params, ty, body): out.append(f"def {name}({', '.join(params)}) -> {ty}:\n" + "\n".join("  " + l for l in body) + "\n")
def com(s): out.append("\n".join("# " + l if l else "#" for l in s.split("\n")))
def lt(a, b): return f"Nat.is_lt({a}, {b})"
def at(k, t="t"): return f"Arr.AR.A.at(e, {t}, {k})"
def put(t, k, v): return f"Arr.AR.A.put(e, {t}, {k}, {v})"
def arr(t): return f"Arr.AR.toArr({t})"
def N(i, x): return x if i == 0 else f"{i}n+{x}"
def U(i, x): return x if i == 0 else f"({x} + {i} : U32)"
P2 = "Arr.AR.P2(e)"
HE = "+he: " + tr(lt("e", "32n")); H2 = "+h2: " + tr(lt("2n+e", "32n"))
out.append('''# Copies on lanes: the words a copy writes, then what they stand for.
# Written by gen_lcopy.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/divmod.bend as DM
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/outcopy.bend as Oc
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/fast.bend as F
import ../lane.bend as Ln
import ./lrep.bend as R
''')

com("a word index is a byte index of a smaller array's")
d("pb", ["+e: Nat", "+x: Nat", "+h: " + tr(lt("x", P2))], tr(lt("x", "Lk.Bd(e)")),
  [f"Nt.ltB(x, x, Lk.Bd(e), Nt.le.refl(x), Nt.lt.le2(x, {P2}, Lk.Bd(e), h, Nt.le.trans({P2}, Nat.double({P2}), Lk.Bd(e), Nt.LE2({P2}), Nt.LE2(Nat.double({P2})))))"])

d("bdp", ["+e: Nat"], tr(lt(P2, "Lk.Bd(e)")), ["Arr.AR.p2.lt(e, 2n+e, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)))"])
com("a set at w + i, a get at w + i")
def ix(i, p, n, hb):  # to_nat(p + i) == i+n
    return None
for i in range(5):
    up = (lambda e: e) if i == 0 else None
    pf = "hq" if i == 0 else f"Fo.UA{i}(e, h2, q, w, hq, pb(e, {i}n+w, h))"
    d(f"set{i}", ["+e: Nat", HE, H2, "+t: " + BT, "+hp: " + tr("Arr.AR.perf(e, t)"), "+q: U32", "+w: Nat", "+hq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+v: U32", "+h: " + tr(lt(N(i, "w"), P2))],
      eqn(f"Array.set(U32, {arr('t')}, {U(i, 'q')}, v)", arr(put("t", N(i, "w"), "v")), A), [f"Fo.SET(e, he, t, hp, {U(i, 'q')}, {N(i, 'w')}, v, {pf}, h)"])
    d(f"get{i}", ["+e: Nat", HE, H2, "+t: " + BT, "+hp: " + tr("Arr.AR.perf(e, t)"), "+q: U32", "+w: Nat", "+hq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+h: " + tr(lt(N(i, "w"), P2))],
      eqn(f"Array.get(U32, {arr('t')}, {U(i, 'q')})", f"({arr('t')}, {at(N(i, 'w'))})", P), [f"Fo.GET(e, he, t, hp, {U(i, 'q')}, {N(i, 'w')}, {pf}, h)"])

com("the four words of a turn")
vs = ["v0", "v1", "v2", "v3"]
def tree(n, t="t", w="w", v=vs):
    for i in range(n): t = put(t, N(i, w), v[i])
    return t
d("tree4", ["+e: Nat", "+t: " + BT, "+w: Nat"] + [f"+{v}: U32" for v in vs], BT, [tree(4)])
def perf(n): 
    e = "hp"
    for i in range(n): e = f"Arr.AR.perf.put(e, {tree(i)}, {N(i,'w')}, {vs[i]}, {e})"
    return e
d("tree4.perf", ["+e: Nat", "+t: " + BT, "+w: Nat"] + [f"+{v}: U32" for v in vs] + ["+hp: " + tr("Arr.AR.perf(e, t)")], tr("Arr.AR.perf(e, tree4(e, t, w, v0, v1, v2, v3))"), [perf(4)])

a = [at(N(i, "J")) for i in range(5)]
V0 = f"U32.or(old, U32.and(F.fun({a[0]}, {a[1]}, s), mask))"
V = [V0] + [f"F.fun({a[i]}, {a[i+1]}, s)" for i in range(1, 4)]
def sets(t, frm):
    for i in range(frm, 4): t = f"Array.set(U32, {t}, {U(i, 'q')}, {V[i]})"
    return t
fs = ["cp_s0", "cp_s1", "cp_s2", "cp_s3", "cp_set"]
def call(i, r):
    j = "" if i == 4 else "j, "
    return f"F.{fs[i]}({r}, q, {j}s, old, mask{''.join(', ' + x for x in a[:i])})"
steps = [f"F.cp_four({arr('t')}, q, j, s, old, mask)"]
for i in range(5):
    g = f"Array.get(U32, {arr('t')}, {U(i, 'j')})"; r = f"({arr('t')}, {a[i]})"
    hk = f"Nt.lt.k({4-i}n, {N(i,'J')}, {P2}, hJ)" if i < 4 else "hJ"
    steps += [cong(P, A, f"r => {call(i, 'r')}", g, r, f"get{i}(e, he, h2, t, hp, j, J, ej, {hk})"), call(i + 1, f"Array.get(U32, {arr('t')}, {U(i+1, 'j')})") if i < 4 else sets(arr('t'), 0)]
def perfV(n):
    e = "hp"
    for i in range(n): e = f"Arr.AR.perf.put(e, {tree(i, v=V)}, {N(i,'w')}, {V[i]}, {e})"
    return e
for i in range(4):
    cur = tree(i, v=V); nxt = tree(i + 1, v=V); hk = f"Nt.lt.k({3-i}n, {N(i,'w')}, {P2}, hw)" if i < 3 else "hw"
    steps += [cong(A, A, "z => " + sets("z", i + 1), f"Array.set(U32, {arr(cur)}, {U(i, 'q')}, {V[i]})", arr(nxt), f"set{i}(e, he, h2, {cur}, {perfV(i)}, q, w, eq, {V[i]}, {hk})"), sets(arr(nxt), i + 1)]
d("FOUR", ["+e: Nat", HE, H2, "+t: " + BT, "+hp: " + tr("Arr.AR.perf(e, t)"), "+q: U32", "+w: Nat", "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+j: U32", "+J: Nat", "+ej: " + eqn("U32.to_nat(j)", "J", "Nat"), "+hw: " + tr(lt("3n+w", P2)), "+hJ: " + tr(lt("4n+J", P2)), "+s: U32", "+old: U32", "+mask: U32"],
  eqn(steps[0], arr(f"tree4(e, t, w, {', '.join(V)})"), A), [ch(A, *steps)])

com("The bytes\n---------")
com("m bytes into a copy, the word of the lanes m past the first it reads")
d("sub.addl", ["m: Nat", "+D: Nat", "+n: Nat", "+h: " + fa(lt("n", "D"))], eqn("Nat.sub(Nat.add(m, n), D)", "Nat.add(m, Nat.sub(n, D))", "Nat"),
  ["match m:", "  case 0n:", "    {==}", "  case 1n+(+p):", "    " + ch("Nat", "Nat.sub(1n+Nat.add(p, n), D)", "Oc.sub.s1(D, Nat.add(p, n), Oc.ge.add(p, n, D, h))", "1n+Nat.sub(Nat.add(p, n), D)", cong("Nat", "Nat", "z => 1n+z", "Nat.sub(Nat.add(p, n), D)", "Nat.add(p, Nat.sub(n, D))", "sub.addl(p, D, n, h)"), "1n+Nat.add(p, Nat.sub(n, D))")])
osm = "Ob.cpy(m, os, D)"; j = "Nat.sub(Pk.lenn(os), D)"; lo = "Pk.lenn(os)"
def lk(g, lane_k, pf, k, hk):
    # look(T, g) == Sp(osm, k), g is lane k of t
    return ch("U32", f"R.look(T, {g})", cong("U32", "U32", "z => R.look(T, z)", g, f"R.lane(e, t, {k})", pf), f"R.look(T, R.lane(e, t, {k}))", f"R.rep.at(T, e, t, os, h, {k}, {hk})", f"Pk.Sp(os, {k})", sym("U32", f"Pk.Sp({osm}, {k})", f"Pk.Sp(os, {k})", f"R.sp.cpy(m, os, D, {k}, {hk})"), f"Pk.Sp({osm}, {k})")
mj = f"Nat.add(m, {j})"
d("cwm", ["+T: " + BT, "+e: Nat", "+t: " + BT, "+os: " + L, "+tc: " + BT, "+m: Nat", "+w: Nat", "+D: Nat",
          "+hp: " + tr("Arr.AR.perf(e, tc)"), "+hw: " + tr(lt("w", P2)), "+h: " + tr("R.rep(T, e, t, os)"), "+hc: " + tr(f"R.rep(T, e, tc, {osm})"),
          "+hn: " + eqn(f"Nat.add(m, {lo})", "Nat.double(w)", "Nat"), "+hm: " + tr(lt("1n+m", "D")), "+hD: " + fa(lt(lo, "D"))],
  tr(f"R.rep(T, e, {put('tc', 'w', f'R.pr(e, t, {mj})')}, Ob.cpy(2n, {osm}, D))"),
  [f"+ln = Oc.lenn.cpy(m, os, D)",
   f"+h2 = Nt.le.nlt(2n, D, Nt.le.trans(2n, 2n+m, D, Nt.le.addr(2n, m), hm))",
   f"+k1 = Oc.sub.lt2(D, {lo}, 1n+m, hm, hD)",
   f"+k0 = Pk.lt.pred({mj}, {lo}, k1)",
   f"R.cword(T, e, tc, {osm}, w, D, {mj}, R.pr(e, t, {mj}), hp, hw, {ch('Nat', f'Pk.lenn({osm})', 'ln', f'Nat.add(m, {lo})', 'hn', 'Nat.double(w)')}, hc, h2, " +
   f"Nt.le.nlt(D, Pk.lenn({osm}), Nt.le.rwb(D, Nat.add(m, {lo}), Pk.lenn({osm}), {sym('Nat', f'Pk.lenn({osm})', f'Nat.add(m, {lo})', 'ln')}, Nt.ge.lt(Nat.add(m, {lo}), D, Oc.ge.add(m, {lo}, D, hD)))), " +
   ch("Nat", f"Nat.sub(Pk.lenn({osm}), D)", cong("Nat", "Nat", "z => Nat.sub(z, D)", f"Pk.lenn({osm})", f"Nat.add(m, {lo})", "ln"), f"Nat.sub(Nat.add(m, {lo}), D)", f"sub.addl(m, D, {lo}, hD)", mj) + ", " +
   lk(f"U32.and(R.pr(e, t, {mj}), 65535)", None, f"R.pr.lo(e, t, {mj})", mj, "k0") + ", " + lk(f"U32.shrn(R.pr(e, t, {mj}), 16n)", None, f"R.pr.hi(e, t, {mj})", f"1n+{mj}", "k1") + ")"])

com("The first word of a turn: what is before the output's end stays")
d("or.lohi", [f"+x{i}: Word(8n)" for i in range(4)] + [f"+y{i}: Word(8n)" for i in range(4)], eqn("U32.or(By.b4(x0, x1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), y2, y3))", "By.b4(x0, x1, y2, y3)", "U32"),
  [ch("U32", "U32.or(By.b4(x0, x1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), y2, y3))", "Ob.or.b4(x0, x1, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), y2, y3)", "By.b4(Word.or(8n, x0, Word.zero(8n)), Word.or(8n, x1, Word.zero(8n)), Word.or(8n, Word.zero(8n), y2), Word.or(8n, Word.zero(8n), y3))", "Ob.b4c(Word.or(8n, x0, Word.zero(8n)), Word.or(8n, x1, Word.zero(8n)), Word.or(8n, Word.zero(8n), y2), Word.or(8n, Word.zero(8n), y3), x0, x1, y2, y3, Ob.orz.r(x0), Ob.orz.r(x1), Ob.orz.l(y2), Ob.orz.l(y3))", "By.b4(x0, x1, y2, y3)")])
def b4(x): return f"By.b4({', '.join(f'By.byte{i}({x})' for i in range(4))})"
def bs(x): return ", ".join(f"By.byte{i}({x})" for i in range(4))
Z = "Word.zero(8n)"
mlo = "U32.sub(U32.shln(1, U32.to_nat(16)), 1)"; mhi = "U32.sub(0, U32.shln(1, U32.to_nat(16)))"
def d0(o, v): return f"U32.or(U32.and({o}, {mlo}), U32.and({v}, {mhi}))"
jn = f"By.b4(By.byte0(o), By.byte1(o), By.byte2(v), By.byte3(v))"
lo2 = f"By.b4(By.byte0(o), By.byte1(o), {Z}, {Z})"; hi2 = f"By.b4({Z}, {Z}, By.byte2(v), By.byte3(v))"
d("odd.word", ["+o: U32", "+v: U32"], eqn(d0("o", "v"), jn, "U32"),
  [ch("U32", d0("o", "v"), cong("U32", "U32", f"z => U32.or(z, U32.and(v, {mhi}))", f"U32.and(o, {mlo})", lo2, ch("U32", f"U32.and(o, {mlo})", cong("U32", "U32", f"z => U32.and(z, {mlo})", "o", b4("o"), "By.split(o)"), f"U32.and({b4('o')}, {mlo})", f"Fo.mlo2({bs('o')})", lo2)),
      f"U32.or({lo2}, U32.and(v, {mhi}))", cong("U32", "U32", f"z => U32.or({lo2}, z)", f"U32.and(v, {mhi})", hi2, ch("U32", f"U32.and(v, {mhi})", cong("U32", "U32", f"z => U32.and(z, {mhi})", "v", b4("v"), "By.split(v)"), f"U32.and({b4('v')}, {mhi})", f"Fo.mhi2({bs('v')})", hi2)),
      f"U32.or({lo2}, {hi2})", f"or.lohi({bs('o')}, {bs('v')})", jn)])
d("odd.lo", ["+o: U32", "+v: U32"], eqn(f"U32.and({d0('o','v')}, 65535)", "U32.and(o, 65535)", "U32"),
  [ch("U32", f"U32.and({d0('o','v')}, 65535)", cong("U32", "U32", "z => U32.and(z, 65535)", d0("o", "v"), jn, "odd.word(o, v)"), f"U32.and({jn}, 65535)", "R.lo.b4(By.byte0(o), By.byte1(o), By.byte2(v), By.byte3(v))", lo2,
      sym("U32", "U32.and(o, 65535)", lo2, ch("U32", "U32.and(o, 65535)", cong("U32", "U32", "z => U32.and(z, 65535)", "o", b4("o"), "By.split(o)"), f"U32.and({b4('o')}, 65535)", f"R.lo.b4({bs('o')})", lo2)), "U32.and(o, 65535)")])
h2v = f"By.b4(By.byte2(v), By.byte3(v), {Z}, {Z})"
d("odd.hi", ["+o: U32", "+v: U32"], eqn(f"U32.shrn({d0('o','v')}, 16n)", "U32.shrn(v, 16n)", "U32"),
  [ch("U32", f"U32.shrn({d0('o','v')}, 16n)", cong("U32", "U32", "z => U32.shrn(z, 16n)", d0("o", "v"), jn, "odd.word(o, v)"), f"U32.shrn({jn}, 16n)", "R.hi.b4(By.byte0(o), By.byte1(o), By.byte2(v), By.byte3(v))", h2v,
      sym("U32", "U32.shrn(v, 16n)", h2v, ch("U32", "U32.shrn(v, 16n)", cong("U32", "U32", "z => U32.shrn(z, 16n)", "v", b4("v"), "By.split(v)"), f"U32.shrn({b4('v')}, 16n)", f"R.hi.b4({bs('v')})", h2v)), "U32.shrn(v, 16n)")])
m0 = "U32.sub(U32.shln(1, U32.to_nat(0)), 1)"; m1 = "U32.sub(0, U32.shln(1, U32.to_nat(0)))"; ZZ = f"By.b4({Z}, {Z}, {Z}, {Z})"
d("even.word", ["+o: U32", "+v: U32"], eqn(f"U32.or(U32.and(o, {m0}), U32.and(v, {m1}))", "v", "U32"),
  [ch("U32", f"U32.or(U32.and(o, {m0}), U32.and(v, {m1}))", cong("U32", "U32", f"z => U32.or(z, U32.and(v, {m1}))", f"U32.and(o, {m0})", "0", ch("U32", f"U32.and(o, {m0})", cong("U32", "U32", f"z => U32.and(z, {m0})", "o", b4("o"), "By.split(o)"), f"U32.and({b4('o')}, {m0})", f"Fo.mlo0({bs('o')})", "0")),
      f"U32.or(0, U32.and(v, {m1}))", f"even.w0(v)", "v")])
s0 = len(out)
d("even.w0", ["+v: U32"], eqn(f"U32.or(0, U32.and(v, {m1}))", "v", "U32"),
  [ch("U32", f"U32.or(0, U32.and(v, {m1}))", cong("U32", "U32", "z => U32.or(0, z)", f"U32.and(v, {m1})", "v", ch("U32", f"U32.and(v, {m1})", cong("U32", "U32", f"z => U32.and(z, {m1})", "v", b4("v"), "By.split(v)"), f"U32.and({b4('v')}, {m1})", f"Fo.mhi0({bs('v')})", b4("v"), sym("U32", "v", b4("v"), "By.split(v)"), "v")), "U32.or(0, v)", "By.or_comm(0, v)", "U32.or(v, 0)", "Fo.or0(v)", "v")])
out[s0-1], out[s0] = out[s0], out[s0-1]

com("a source 10 or more back ends before the word written")
d("hf.le", ["a: Nat", "b: Nat", "+h: " + tr(lt("a", "1n+b"))], tr(lt("R.hf(a)", "1n+R.hf(b)")),
  ["match a b:", "  case 0n b:", "    {==}", "  case 1n b:", "    {==}", "  case 2n+p 0n:", "    Nt.nolt0(" + tr(lt("1n+R.hf(p)", "1n")) + ", 1n+p, h)", "  case 2n+p 1n:", "    Nt.nolt0(" + tr(lt("1n+R.hf(p)", "1n")) + ", p, h)", "  case 2n+p 2n+q:", "    hf.le(p, q, h)"])
d("src", ["+D: Nat", "+n: Nat", "+w: Nat", "+h10: " + fa(lt("D", "10n")), "+hD: " + fa(lt("n", "D")), "+hn: " + tr(lt("n", "1n+Nat.double(w)"))], tr(lt("4n+R.hf(Nat.sub(n, D))", "w")),
  ["+s = Nt.le.trans(10n+Nat.sub(n, D), Nat.add(D, Nat.sub(n, D)), Nat.double(w), Nt.add.le.l(10n, D, Nat.sub(n, D), Nt.ge.lt(D, 10n, h10)), Nt.le.rw(Nat.add(D, Nat.sub(n, D)), n, Nat.double(w), DM.add_sub(D, n, hD), hn))",
   "Nt.le.rwb(5n+R.hf(Nat.sub(n, D)), R.hf(Nat.double(w)), w, R.hf.d0(w), hf.le(10n+Nat.sub(n, D), Nat.double(w), s))"])
def pr(m, k): return f"R.pr(e, t, {N(m, k)})"
K = "Nat.sub(Pk.lenn(os), D)"
TPAR = ["+T: " + BT, "+e: Nat", "+t: " + BT, "+os: " + L, "+w: Nat", "+D: Nat", "+hp: " + tr("Arr.AR.perf(e, t)"), "+hw: " + tr(lt("3n+w", P2)), "+h: " + tr("R.rep(T, e, t, os)"), "+h10: " + fa(lt("D", "10n")), "+hD: " + fa(lt(lo, "D"))]
def c2(i, x="os"):
    for _ in range(i): x = f"Ob.cpy(2n, {x}, D)"
    return x
def turn(name, odd):
    v = [pr(2 * i, K) for i in range(4)] if not odd else ["d0"] + [f"R.pr(e, t, {N(2*i-1, K)})" for i in range(1, 4)]
    b = []
    if not odd:
        b.append(f"+r1 = cwm(T, e, t, os, t, 0n, w, D, hp, Nt.lt.k(3n, w, {P2}, hw), h, h, hn, Nt.le.trans(2n, 10n, D, {{==}}, Nt.ge.lt(D, 10n, h10)), hD)")
        rest = [(1, 2), (2, 4), (3, 6)]
    else:
        b.append("+r1 = hr"); rest = [(1, 1), (2, 3), (3, 5)]
    for i, m in rest:
        cur = tree(i, v=v); pf = "hp"
        for a_ in range(i): pf = f"Arr.AR.perf.put(e, {tree(a_, v=v)}, {N(a_,'w')}, {v[a_]}, {pf})"
        hk = f"Nt.lt.k({3-i}n, {N(i,'w')}, {P2}, hw)" if i < 3 else "hw"
        eq = cong("Nat", "Nat", f"z => {m}n+z", lo, "Nat.double(w)" if not odd else "1n+Nat.double(w)", "hn")
        b.append(f"+r{i+1} = cwm(T, e, t, os, {cur}, {m}n, {N(i,'w')}, D, {pf}, {hk}, h, r{i}, {eq}, Nt.le.trans({m+2}n, 10n, D, {{==}}, Nt.ge.lt(D, 10n, h10)), hD)")
    b.append("r4")
    ex = ["+hn: " + eqn(lo, "Nat.double(w)", "Nat")] if not odd else ["+hn: " + eqn(lo, "1n+Nat.double(w)", "Nat"), "+d0: U32", "+hr: " + tr(f"R.rep(T, e, {put('t', 'w', 'd0')}, Ob.cpy(1n, os, D))")]
    d(name, TPAR + ex, tr(f"R.rep(T, e, tree4(e, t, w, {', '.join(v)}), Ob.cpy({7 if odd else 8}n, os, D))"), b)
com("eight bytes from an even end, seven from an odd one")
turn("REP8", False); turn("REP7", True)

com("The loop\n--------")
com("what a piece of the loop leaves: an array that stands for os")
CF = "F.Cf"
def RS(x, os): return f"RS(T, e, {x}, {os})"
d("RS", ["+T: " + BT, "+e: Nat", "-x: F.Cf", "+os: " + L], "Data", ["Sigma<&2, &2, Arr.D.BT, t2 => Sigma<&2, &2, " + eqn("x", "F.Cf{Arr.AR.toArr(t2)}", CF) + ", _ => " + tr("Bool.and(Arr.AR.perf(e, t2), R.rep(T, e, t2, os))") + ">>"])
d("RS.mk", ["+T: " + BT, "+e: Nat", "+t: " + BT, "+os: " + L, "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)")], RS("F.Cf{Arr.AR.toArr(t)}", "os"), ["(t, ({==}, Arr.BP.and.mk(Arr.AR.perf(e, t), R.rep(T, e, t, os), hp, h)))"])
d("RS.eq", ["+T: " + BT, "+e: Nat", "-x: F.Cf", "-y: F.Cf", "+os: " + L, "q: " + eqn("x", "y", CF), "r: " + RS("y", "os")], RS("x", "os"), [f"%Equal.sym(F.Cf, x, y, q) : RS(T, e, _, os)", "r"])
d("RS.drop", ["+g: Nat", "+T: " + BT, "+e: Nat", "-x: F.Cf", "+os: " + L, "+D: Nat", "r: " + RS("x", "Ob.cpy(g, os, D)")], RS("x", "os"),
  ["match r:", "  case (+t2, +p):", "    match p:", "      case (+q, +h):", "        (t2, (q, Arr.BP.and.mk(Arr.AR.perf(e, t2), R.rep(T, e, t2, os), Arr.BP.and.l(Arr.AR.perf(e, t2), R.rep(T, e, t2, Ob.cpy(g, os, D)), h), R.rep.drop(g, T, e, t2, os, D, Arr.BP.and.r(Arr.AR.perf(e, t2), R.rep(T, e, t2, Ob.cpy(g, os, D)), h)))))"])
d("c8", ["n: Nat", "+os: " + L, "+D: Nat"], L, ["match n:", "  case 0n:", "    os", "  case 1n+p:", "    c8(p, Ob.cpy(8n, os, D), D)"])
M1 = "4294967295"
def vv(k="k", z0=False): 
    r = [f"R.pr(e, t, {N(2*i, k)})" for i in range(4)]
    return r
def t4(v): return f"tree4(e, t, w, {', '.join(v)})"
BASE = ["+T: " + BT, "+e: Nat", HE, H2, "+t: " + BT, "+os: " + L, "+w: Nat", "+D: Nat"]
com("a whole turn from an even end")
d("FOUR.e", ["+e: Nat", HE, H2, "+t: " + BT, "+w: Nat", "+hp: " + tr("Arr.AR.perf(e, t)"), "+q: U32", "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+j: U32", "+k: Nat", "+ej: " + eqn("U32.to_nat(j)", "R.hf(k)", "Nat"), "+hw: " + tr(lt("3n+w", P2)), "+hJ: " + tr(lt("4n+R.hf(k)", P2))],
  eqn(f"F.cp_four({arr('t')}, q, j, R.sh(R.od(k)), 0, {M1})", arr(t4(vv())), A),
  [ch(A, f"F.cp_four({arr('t')}, q, j, R.sh(R.od(k)), 0, {M1})", f"FOUR(e, he, h2, t, hp, q, w, eq, j, R.hf(k), ej, hw, hJ, R.sh(R.od(k)), 0, {M1})", arr(t4([f"U32.or(0, U32.and(R.pr(e, t, k), {M1}))"] + vv()[1:])),
      cong("U32", A, "z => " + arr(t4(["z"] + vv()[1:])), f"U32.or(0, U32.and(R.pr(e, t, k), {M1}))", "R.pr(e, t, k)", "even.w0(R.pr(e, t, k))"), arr(t4(vv())))])
def more(p, a, q, j, k): return f"F.cp_more({p}, F.Cf{{{a}}}, {q}, {j}, R.sh(R.od({k})))"
d("REP8k", TPAR + ["+hn: " + eqn(lo, "Nat.double(w)", "Nat"), "+k: Nat", "+ek: " + eqn(f"Nat.sub({lo}, D)", "k", "Nat")], tr(f"R.rep(T, e, {t4(vv())}, Ob.cpy(8n, os, D))"),
  [f"%ek : {tr('R.rep(T, e, tree4(e, t, w, R.pr(e, t, _), R.pr(e, t, 2n+_), R.pr(e, t, 4n+_), R.pr(e, t, 6n+_)), Ob.cpy(8n, os, D))')}", "REP8(T, e, t, os, w, D, hp, hw, h, h10, hD, hn)"])
d("MORE", ["n: Nat"] + BASE + ["+k: Nat", "+q: U32", "+j: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+ej: " + eqn("U32.to_nat(j)", "R.hf(k)", "Nat"), "+hw: " + tr(lt("Nat.add(Ob.dd(n), w)", "1n+" + P2)),
   "+h10: " + fa(lt("D", "10n")), "+hD: " + fa(lt(lo, "D")), "+hn: " + eqn(lo, "Nat.double(w)", "Nat"), "+ek: " + eqn(f"Nat.sub({lo}, D)", "k", "Nat")],
  RS(more("n", arr("t"), "q", "j", "k"), "c8(n, os, D)"),
  ["match n:", "  case 0n:", "    RS.mk(T, e, t, os, hp, h)", "  case 1n+(+p):",
   f"    +w4 = Nt.le.trans(4n+w, 4n+Nat.add(Ob.dd(p), w), {P2}, Nt.le.addl(Ob.dd(p), w), hw)",
   f"    +hJ0 = src(D, {lo}, w, h10, hD, Nt.le.rw({lo}, Nat.double(w), Nat.double(w), hn, Nt.le.refl(Nat.double(w))))",
   f"    +hJ1 = Nt.lt.rw(4n+R.hf(k), 4n+R.hf(Nat.sub({lo}, D)), w, {cong('Nat','Nat','z => 4n+R.hf(z)','k',f'Nat.sub({lo}, D)',sym('Nat',f'Nat.sub({lo}, D)','k','ek'))}, hJ0)",
   f"    +hJ = Nt.lt.le2(4n+R.hf(k), w, {P2}, hJ1, Nt.lt.k(3n, w, 1n+{P2}, Nt.lt.le1(3n+w, {P2}, w4)))",
   f"    +r8 = REP8k(T, e, t, os, w, D, hp, w4, h, h10, hD, hn, k, ek)",
   f"    RS.eq(T, e, {more('1n+p', arr('t'), 'q', 'j', 'k')}, {more('p', arr(t4(vv())), '(q + 4 : U32)', '(j + 4 : U32)', 'k')}, c8(p, Ob.cpy(8n, os, D), D), " +
   cong(A, CF, "z => " + more("p", "z", "(q + 4 : U32)", "(j + 4 : U32)", "k"), f"F.cp_four({arr('t')}, q, j, R.sh(R.od(k)), 0, {M1})", arr(t4(vv())), "FOUR.e(e, he, h2, t, w, hp, q, eq, j, k, ej, w4, hJ)") +
   f", MORE(p, T, e, he, h2, {t4(vv())}, Ob.cpy(8n, os, D), 4n+w, D, 8n+k, (q + 4 : U32), (j + 4 : U32), tree4.perf(e, t, w, {', '.join(vv())}, hp), r8, " +
   f"Fo.UA4(e, h2, q, w, eq, Nt.ltB(4n+w, {P2}, Lk.Bd(e), w4, bdp(e))), Fo.UA4(e, h2, j, R.hf(k), ej, pb(e, 4n+R.hf(k), hJ)), Nt.le.rw(Nat.add(Ob.dd(p), 4n+w), 4n+Nat.add(Ob.dd(p), w), {P2}, Oc.add4s(Ob.dd(p), w), hw), h10, Oc.ge.add(8n, {lo}, D, hD), {cong('Nat','Nat','z => 8n+z',lo,'Nat.double(w)','hn')}, " +
   ch("Nat", f"Nat.sub(8n+{lo}, D)", f"sub.addl(8n, D, {lo}, hD)", f"8n+Nat.sub({lo}, D)", cong("Nat","Nat","z => 8n+z",f"Nat.sub({lo}, D)","k","ek"), "8n+k") + "))"])

com("How many turns\n--------------")
O3 = lambda x: f"R.hf(R.hf(R.hf({x})))"
def dbl(x): return f"Nat.double({x})"
d("half.up", ["n: Nat"], tr(lt("n", "2n+Nat.double(R.hf(n))")), ["match n:", "  case 0n:", "    {==}", "  case 1n:", "    {==}", "  case 2n+p:", "    half.up(p)"])
d("half.dn", ["n: Nat"], tr(lt("Nat.double(R.hf(n))", "1n+n")), ["match n:", "  case 0n:", "    {==}", "  case 1n:", "    {==}", "  case 2n+p:", "    half.dn(p)"])
com("eight times an eighth: no more than it was, and less by under eight")
d("oct.dn", ["+n: Nat"], tr(lt(dbl("Ob.dd(" + O3("n") + ")"), "1n+n")),
  [f"+a = Nt.DM({dbl(O3('n'))}, R.hf(R.hf(n)), half.dn(R.hf(R.hf(n))))", f"+b = Nt.le.trans({dbl(dbl(O3('n')))}, {dbl('R.hf(R.hf(n))')}, R.hf(n), a, half.dn(R.hf(n)))",
   f"Nt.le.trans({dbl('Ob.dd(' + O3('n') + ')')}, {dbl('R.hf(n)')}, n, Nt.DM({dbl(dbl(O3('n')))}, R.hf(n), b), half.dn(n))"])
d("oct.up", ["+n: Nat"], tr(lt("n", "8n+" + dbl("Ob.dd(" + O3("n") + ")"))),
  [f"+a = Nt.DM(R.hf(R.hf(n)), 1n+{dbl(O3('n'))}, half.up(R.hf(R.hf(n))))", f"+b = Nt.le.trans(R.hf(n), 1n+{dbl('R.hf(R.hf(n))')}, 3n+{dbl(dbl(O3('n')))}, half.up(R.hf(n)), a)",
   f"Nt.le.trans(n, 1n+{dbl('R.hf(n)')}, 7n+{dbl('Ob.dd(' + O3('n') + ')')}, half.up(n), Nt.DM(R.hf(n), 3n+{dbl(dbl(O3('n')))}, b))"])
d("oct.small", ["N: Nat", "+h: " + fa("Cmp.is_gt(Nat.cmp(N, 7n))")], eqn(O3("N"), "0n", "Nat"),
  ["match N:"] + [l for i in range(8) for l in (f"  case {i}n:", "    {==}")] + ["  case 8n+x:", "    gt8.no(x, " + eqn(O3("8n+x"), "0n", "Nat") + ", h)"])
d("gt8.no", ["x: Nat", "-A: Type", "+h: " + fa("Cmp.is_gt(Nat.cmp(8n+x, 7n))")], "A", ["Arr.C1.Bool.clash.tf(A, h)"])
out[-2], out[-1] = out[-1], out[-2]
d("shr4h", ["+y: U32", "+Y: Nat", "+e: " + eqn("U32.to_nat(y)", "Y", "Nat")], eqn("U32.to_nat(U32.shrn(y, 4n))", "R.hf(" + O3("Y") + ")", "Nat"),
  ["R.half.ok2(U32.shrn(y, 3n), " + O3("Y") + ", R.half.ok2(U32.shrn(y, 2n), R.hf(R.hf(Y)), R.half.ok2(U32.shrn(y, 1n), R.hf(Y), R.half.ok2(y, Y, e))))"])
d("turns", ["+n: U32", "+N: Nat", "+eN: " + eqn("U32.to_nat(n)", "N", "Nat"), "+hN: " + tr(lt("N", "Arr.AR.H(32n)"))], eqn("U32.to_nat(U32.shrn(U32.shln(n, 1n), 4n))", O3("N"), "Nat"),
  [ch("Nat", "U32.to_nat(U32.shrn(U32.shln(n, 1n), 4n))", "shr4h(U32.shln(n, 1n), Nat.double(N), " + ch("Nat", "U32.to_nat(U32.shl(n))", "Arr.AR.u32.shl(n, Nt.lt.rw(U32.to_nat(n), N, Arr.AR.H(32n), eN, hN))", "Nat.double(U32.to_nat(n))", cong("Nat","Nat","z => Nat.double(z)","U32.to_nat(n)","N","eN"), "Nat.double(N)") + ")", "R.hf(" + O3("Nat.double(N)") + ")", cong("Nat","Nat","z => " + O3("z"), "R.hf(Nat.double(N))", "N", "R.hf.d0(N)"), O3("N"))])
def tl(b): return f"F.cp_tail(a, (n << 1n : U32), q, j, s, {b})"
def cm(c): return f"F.cp_more({c}, F.Cf{{a}}, (q + 4 : U32), (j + 4 : U32), s)"
d("TAIL", ["b: Bool", "-a: Array<U32>", "+n: U32", "+N: Nat", "+q: U32", "+j: U32", "+s: U32", "+eN: " + eqn("U32.to_nat(n)", "N", "Nat"), "+hN: " + tr(lt("N", "Arr.AR.H(32n)")), "+h: " + eqn("U32.is_gt(n, 7)", "b", "Bool")],
  eqn(tl("b"), cm(O3("N")), CF),
  ["match b:", "  case True{}:", "    " + cong("Nat", CF, "z => " + cm("z"), "U32.to_nat(U32.shrn(U32.shln(n, 1n), 4n))", O3("N"), "turns(n, N, eN, hN)"), "  case False{}:",
   "    +h2 = " + ch("Bool", "Cmp.is_gt(Nat.cmp(N, 7n))", cong("Nat","Bool","y => Cmp.is_gt(Nat.cmp(y, 7n))","N","U32.to_nat(n)",sym("Nat","U32.to_nat(n)","N","eN")), "Cmp.is_gt(Nat.cmp(U32.to_nat(n), 7n))", cong("Cmp","Bool","c => Cmp.is_gt(c)","Nat.cmp(U32.to_nat(n), U32.to_nat(7))","U32.cmp(n, 7)","Arr.BP.U.cmp(n, 7)"), "Cmp.is_gt(U32.cmp(n, 7))", "h", "False{}"),
   "    " + cong("Nat", CF, "z => " + cm("z"), "0n", O3("N"), sym("Nat", O3("N"), "0n", "oct.small(N, h2)"))])
d("c8.eq", ["n: Nat", "+os: " + L, "+D: Nat"], eqn("c8(n, os, D)", "Ob.cpy(Nat.double(Ob.dd(n)), os, D)", L),
  ["match n:", "  case 0n:", "    {==}", "  case 1n+(+p):", "    " + ch(L, "c8(p, Ob.cpy(8n, os, D), D)", "c8.eq(p, Ob.cpy(8n, os, D), D)", "Ob.cpy(Nat.double(Ob.dd(p)), Ob.cpy(8n, os, D), D)", sym(L, "Ob.cpy(Nat.add(8n, Nat.double(Ob.dd(p))), os, D)", "Ob.cpy(Nat.double(Ob.dd(p)), Ob.cpy(8n, os, D), D)", "Oc.cpy.add(8n, Nat.double(Ob.dd(p)), os, D)"), "Ob.cpy(8n+Nat.double(Ob.dd(p)), os, D)")])
com("turns that write at least len bytes leave the copy of len")
H3 = "Nat.double(Ob.dd(n))"
d("CUT", ["+n: Nat", "+c: Nat", "+len: Nat", "+T: " + BT, "+e: Nat", "-x: F.Cf", "+os: " + L, "+D: Nat", "+hl: " + tr(lt("len", f"1n+Nat.add(c, {H3})")), "r: " + RS("x", "c8(n, Ob.cpy(c, os, D), D)")], RS("x", "Ob.cpy(len, os, D)"),
  [f"+g = Nat.sub(Nat.add(c, {H3}), len)",
   f"+q = " + ch(L, "c8(n, Ob.cpy(c, os, D), D)", "c8.eq(n, Ob.cpy(c, os, D), D)", f"Ob.cpy({H3}, Ob.cpy(c, os, D), D)", sym(L, f"Ob.cpy(Nat.add(c, {H3}), os, D)", f"Ob.cpy({H3}, Ob.cpy(c, os, D), D)", f"Oc.cpy.add(c, {H3}, os, D)"), f"Ob.cpy(Nat.add(c, {H3}), os, D)",
       cong("Nat", L, "z => Ob.cpy(z, os, D)", f"Nat.add(c, {H3})", "Nat.add(len, g)", sym("Nat", "Nat.add(len, g)", f"Nat.add(c, {H3})", f"DM.add_sub(len, Nat.add(c, {H3}), Nt.le.nlt(len, Nat.add(c, {H3}), hl))")), "Ob.cpy(Nat.add(len, g), os, D)", "Oc.cpy.add(len, g, os, D)", "Ob.cpy(g, Ob.cpy(len, os, D), D)"),
   "RS.drop(g, T, e, x, Ob.cpy(len, os, D), D, RS.rw(T, e, x, c8(n, Ob.cpy(c, os, D), D), Ob.cpy(g, Ob.cpy(len, os, D), D), q, r))"])
d("RS.rw", ["+T: " + BT, "+e: Nat", "-x: F.Cf", "+os: " + L, "+o2: " + L, "+q: " + eqn("os", "o2", L), "r: " + RS("x", "os")], RS("x", "o2"), ["%q : " + RS("x", "_"), "r"])
out[-2], out[-1] = out[-1], out[-2]

com("A far copy\n----------")
d("even.z", ["+o: U32"], eqn(f"U32.and(o, {m0})", "0", "U32"), [ch("U32", f"U32.and(o, {m0})", cong("U32", "U32", f"z => U32.and(z, {m0})", "o", b4("o"), "By.split(o)"), f"U32.and({b4('o')}, {m0})", f"Fo.mlo0({bs('o')})", "0")])
com("the last turn's words fit")
B2 = f"Nat.double({P2})"
d("WB", ["+h: Nat", "+N: Nat", "+w: Nat", "+B: Nat", "+h1: " + tr(lt("Nat.double(Ob.dd(h))", "1n+N")), "+h2: " + tr(lt("8n+Nat.add(N, Nat.double(w))", "1n+Nat.double(B)"))], tr(lt("Nat.add(Ob.dd(h), 4n+w)", "1n+B")),
  [f"+d = Nt.le.rw(Nat.double(Nat.add(Ob.dd(h), 4n+w)), Nat.add(Nat.double(Ob.dd(h)), 8n+Nat.double(w)), Nat.double(B), Arr.C4.Nat.double_add(Ob.dd(h), 4n+w), Nt.le.trans(Nat.add(Nat.double(Ob.dd(h)), 8n+Nat.double(w)), Nat.add(N, 8n+Nat.double(w)), Nat.double(B), Nt.add.le.l(Nat.double(Ob.dd(h)), N, 8n+Nat.double(w), h1), Nt.le.rw(Nat.add(N, 8n+Nat.double(w)), 8n+Nat.add(N, Nat.double(w)), Nat.double(B), addc8(N, Nat.double(w)), h2)))",
   "Nt.le.rw(Nat.add(Ob.dd(h), 4n+w), R.hf(Nat.double(Nat.add(Ob.dd(h), 4n+w))), B, " + sym("Nat", "R.hf(Nat.double(Nat.add(Ob.dd(h), 4n+w)))", "Nat.add(Ob.dd(h), 4n+w)", "R.hf.d0(Nat.add(Ob.dd(h), 4n+w))") + ", Nt.le.rwb(R.hf(Nat.double(Nat.add(Ob.dd(h), 4n+w))), R.hf(Nat.double(B)), B, R.hf.d0(B), hf.le(Nat.double(Nat.add(Ob.dd(h), 4n+w)), Nat.double(B), d)))"])
d("addc8", ["+a: Nat", "+b: Nat"], eqn("Nat.add(a, 8n+b)", "8n+Nat.add(a, b)", "Nat"), [ch("Nat", "Nat.add(a, 8n+b)", "Nt.add.comm(a, 8n+b)", "8n+Nat.add(b, a)", cong("Nat","Nat","z => 8n+z","Nat.add(b, a)","Nat.add(a, b)","Nt.add.comm(b, a)"), "8n+Nat.add(a, b)")])
out[-2], out[-1] = out[-1], out[-2]
d("N31g", ["+m: Nat", "+e: Nat", "+N: Nat", "+he: " + tr(lt("1n+e", "m")), "+h: " + tr(lt("N", B2))], tr(lt("N", "Arr.AR.H(1n+m)")), ["Arr.BP.lt.trans(N, Arr.AR.P2(1n+e), Arr.AR.P2(m), h, Arr.AR.p2.lt(1n+e, m, he))"])
d("N31", ["+e: Nat", H2, "+N: Nat", "+h: " + tr(lt("N", B2))], tr(lt("N", "Arr.AR.H(32n)")), ["N31g(31n, e, N, h2, h)"])

S = "U32.shln(U32.and(jj, 1), 4n)"; JQ = "U32.shrn(jj, 1n)"; ATW = at("w")
def tail(x, ss): return f"F.cp_tail({x}, (nn << 1n : U32), q, {JQ}, {ss}, U32.is_gt(nn, 7))"
def four(ss, ol, mk): return f"F.cp_four({arr('t')}, q, {JQ}, {ss}, {ol}, {mk})"
def far(odd):
    of = "1" if odd else "0"; Nn = "1n+l" if odd else "l"; sk = "R.sh(R.od(k))"
    mlo_, mhi_ = (mlo, mhi) if odd else (m0, m1)
    h = O3(Nn); c = 7 if odd else 8
    v = vv() if not odd else [f"U32.or(U32.and({ATW}, {mlo}), U32.and(R.pr(e, t, k), {mhi}))"] + vv()[1:]
    tt = t4(v)
    xs = [f"Ln.cp_head(Array.get(U32, {arr('t')}, q), q, jj, {of}, nn)",
      cong(P, CF, f"r => Ln.cp_head(r, q, jj, {of}, nn)", f"Array.get(U32, {arr('t')}, q)", f"({arr('t')}, {ATW})", "get0(e, he, h2, t, hp, q, w, eq, hw0)"),
      tail(four(S, f"U32.and({ATW}, {mlo_})", mhi_), S),
      cong("U32", CF, "z => " + tail(four("z", f"U32.and({ATW}, {mlo_})", mhi_), "z"), S, sk, "R.shift.ok(jj, k, ej)"),
      tail(four(sk, f"U32.and({ATW}, {mlo_})", mhi_), sk)]
    if not odd:
        xs += [cong("U32", CF, "z => " + tail(four(sk, "z", m1), sk), f"U32.and({ATW}, {m0})", "0", f"even.z({ATW})"), tail(four(sk, "0", M1), sk),
               cong(A, CF, "z => " + tail("z", sk), four(sk, "0", M1), arr(tt), f"FOUR.e(e, he, h2, t, w, hp, q, eq, {JQ}, k, R.half.ok2(jj, k, ej), hw3, hJ)"), tail(arr(tt), sk)]
    else:
        xs += [cong(A, CF, "z => " + tail("z", sk), four(sk, f"U32.and({ATW}, {mlo})", mhi), arr(tt), f"FOUR(e, he, h2, t, hp, q, w, eq, {JQ}, R.hf(k), R.half.ok2(jj, k, ej), hw3, hJ, {sk}, U32.and({ATW}, {mlo}), {mhi})"), tail(arr(tt), sk)]
    last = f"F.cp_more({h}, F.Cf{{{arr(tt)}}}, (q + 4 : U32), ({JQ} + 4 : U32), {sk})"
    xs += [f"TAIL(U32.is_gt(nn, 7), {arr(tt)}, nn, {Nn}, q, {JQ}, {sk}, eN, hN, {{==}})", last]
    lenE = "Nat.double(w)" if not odd else "1n+Nat.double(w)"
    body = []
    bN = "hb8"
    hb8 = f"Nt.lt.le1(8n+Nat.add({Nn}, Nat.double(w)), {B2}, " + (f"Nt.lt.rw(8n+Nat.add(l, Nat.double(w)), 8n+Nat.add(l, {lo}), {B2}, {cong('Nat','Nat','z => 8n+Nat.add(l, z)','Nat.double(w)',lo,sym('Nat',lo,'Nat.double(w)','hn'))}, hb)" if not odd else
       f"Nt.lt.rw(9n+Nat.add(l, Nat.double(w)), 8n+Nat.add(l, {lo}), {B2}, {cong('Nat','Nat','z => 8n+z','1n+Nat.add(l, Nat.double(w))',f'Nat.add(l, {lo})', ch('Nat','1n+Nat.add(l, Nat.double(w))',sym('Nat','Nat.add(l, 1n+Nat.double(w))','1n+Nat.add(l, Nat.double(w))','Arr.C4.Nat.add_succ(l, Nat.double(w))'),'Nat.add(l, 1n+Nat.double(w))',cong('Nat','Nat','z => Nat.add(l, z)','1n+Nat.double(w)',lo,sym('Nat',lo,'1n+Nat.double(w)','hn')),f'Nat.add(l, {lo})'))}, hb)") + ")"
    body += [f"+hb8 = {hb8}", f"+hW = WB({h}, {Nn}, w, {P2}, oct.dn({Nn}), hb8)",
      f"+w4 = Nt.le.trans(4n+w, Nat.add(Ob.dd({h}), 4n+w), {P2}, Nt.le.addl(Ob.dd({h}), 4n+w), hW)", "+hw3 = w4", f"+hw0 = Nt.lt.k(3n, w, {P2}, w4)",
      f"+hN = N31(e, h2, {Nn}, Nt.ltB({Nn}, 8n+Nat.add({Nn}, Nat.double(w)), {B2}, Nt.le.trans({Nn}, Nat.add({Nn}, Nat.double(w)), 8n+Nat.add({Nn}, Nat.double(w)), Nt.le.addr({Nn}, Nat.double(w)), Nt.le.addl(8n, Nat.add({Nn}, Nat.double(w)))), " +
      "HB9))"]
    body[-1] = body[-1].replace("HB9", hb8[hb8.index("Nt.lt.rw("):-1])
    ksub = "Nat.sub(Nat.double(w), D)"
    if not odd:
        ek = "ek"
        body += [f"+hK = {ch('Nat', ksub, cong('Nat','Nat','z => Nat.sub(z, D)','Nat.double(w)',lo,sym('Nat',lo,'Nat.double(w)','hn')), f'Nat.sub({lo}, D)', 'ek', 'k')}",
                 f"+hDw = {ch('Bool', lt('Nat.double(w)','D'), cong('Nat','Bool','z => Nat.is_lt(z, D)','Nat.double(w)',lo,sym('Nat',lo,'Nat.double(w)','hn')), lt(lo,'D'), 'hD', 'False{}')}"]
    body += [f"+hJ1 = Nt.lt.rw(4n+R.hf(k), 4n+R.hf({ksub}), w, {cong('Nat','Nat','z => 4n+R.hf(z)','k',ksub,sym('Nat',ksub,'k','hK'))}, src(D, Nat.double(w), w, h10, hDw, Nt.le.refl(Nat.double(w))))",
             f"+hJ = Arr.BP.lt.trans(4n+R.hf(k), w, {P2}, hJ1, hw0)"]
    if odd:
        body += [f"+eK = {ch('Nat', f'Nat.sub({lo}, D)', cong('Nat','Nat','z => Nat.sub(z, D)',lo,'1n+Nat.double(w)','hn'), 'Nat.sub(1n+Nat.double(w), D)', 'Oc.sub.s1(D, Nat.double(w), hDw)', f'1n+{ksub}', cong('Nat','Nat','z => 1n+z',ksub,'k','hK'), '1n+k')}",
                 f"+hD = {ch('Bool', lt(lo,'D'), cong('Nat','Bool','z => Nat.is_lt(z, D)',lo,'1n+Nat.double(w)','hn'), lt('1n+Nat.double(w)','D'), 'Oc.ge.add(1n, Nat.double(w), D, hDw)', 'False{}')}",
                 f"+rp = REP7k(T, e, t, os, w, D, hp, hw3, h, h10, hD, hn, k, eK)"]
        ekn = ch("Nat", f"Nat.sub(7n+{lo}, D)", f"sub.addl(7n, D, {lo}, hD)", f"7n+Nat.sub({lo}, D)", cong("Nat","Nat","z => 7n+z",f"Nat.sub({lo}, D)","1n+k","eK"), "8n+k")
    else:
        body += ["+rp = REP8k(T, e, t, os, w, D, hp, hw3, h, h10, hD, hn, k, ek)"]
        ekn = ch("Nat", f"Nat.sub(8n+{lo}, D)", f"sub.addl(8n, D, {lo}, hD)", f"8n+Nat.sub({lo}, D)", cong("Nat","Nat","z => 8n+z",f"Nat.sub({lo}, D)","k","ek"), "8n+k")
    m = (f"MORE({h}, T, e, he, h2, {tt}, Ob.cpy({c}n, os, D), 4n+w, D, 8n+k, (q + 4 : U32), ({JQ} + 4 : U32), tree4.perf(e, t, w, {', '.join(v)}, hp), rp, Fo.UA4(e, h2, q, w, eq, Nt.ltB(4n+w, {P2}, Lk.Bd(e), w4, bdp(e))), "
         f"Fo.UA4(e, h2, {JQ}, R.hf(k), R.half.ok2(jj, k, ej), pb(e, 4n+R.hf(k), hJ)), hW, h10, Oc.ge.add({c}n, {lo}, D, hD), {cong('Nat','Nat',f'z => {c}n+z',lo,lenE,'hn')}, {ekn})")
    body += [f"RS.eq(T, e, {xs[0]}, {last}, Ob.cpy(1n+l, os, D), {ch(CF, *xs)}, CUT({h}, {c}n, 1n+l, T, e, {last}, os, D, oct.up({Nn}), {m}))"]
    ps = BASE + ["+l: Nat", "+k: Nat", "+q: U32", "+jj: U32", "+nn: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+ej: " + eqn("U32.to_nat(jj)", "k", "Nat"), "+eN: " + eqn("U32.to_nat(nn)", Nn, "Nat"),
          "+h10: " + fa(lt("D", "10n")), "+hn: " + eqn(lo, lenE, "Nat"), "+hb: " + tr(lt(f"8n+Nat.add(l, {lo})", B2))]
    ps += ["+hD: " + fa(lt(lo, "D")), "+ek: " + eqn(f"Nat.sub({lo}, D)", "k", "Nat")] if not odd else ["+hDw: " + fa(lt("Nat.double(w)", "D")), "+hK: " + eqn(ksub, "k", "Nat")]
    d("FARo" if odd else "FARe", ps, RS(xs[0], "Ob.cpy(1n+l, os, D)"), body)
far(False)
D0 = f"U32.or(U32.and({ATW}, {mlo}), U32.and(R.pr(e, t, k), {mhi}))"
com("from an odd end: the word's low lane stays, the high one is the first byte")
d("ODD1", TPAR[:5] + ["+w: Nat", "+D: Nat", "+k: Nat", "+hp: " + tr("Arr.AR.perf(e, t)"), "+hw: " + tr(lt("w", P2)), "+h: " + tr("R.rep(T, e, t, os)"), "+hn: " + eqn(lo, "1n+Nat.double(w)", "Nat"), "+eK: " + eqn(f"Nat.sub({lo}, D)", "1n+k", "Nat"), "+hk: " + tr(lt("1n+k", lo))][1:] if False else
  ["+T: " + BT, "+e: Nat", "+t: " + BT, "os: " + L, "+w: Nat", "+D: Nat", "+k: Nat", "+hp: " + tr("Arr.AR.perf(e, t)"), "+hw: " + tr(lt("w", P2)), "+h: " + tr("R.rep(T, e, t, os)"), "+hn: " + eqn(lo, "1n+Nat.double(w)", "Nat"), "+eK: " + eqn(f"Nat.sub({lo}, D)", "1n+k", "Nat"), "+hk: " + tr(lt("1n+k", lo))],
  tr(f"R.rep(T, e, {put('t', 'w', D0)}, Ob.cpy(1n, os, D))"),
  ["match os:", "  case Nil{}:", "    Nt.nolt0(" + tr(f"R.rep(T, e, {put('t', 'w', D0)}, Ob.cpy(1n, Nil{{}}, D))") + ", 1n+k, hk)", "  case Con{+a, +r}:",
   "    %" + sym("Nat", "Nat.sub(1n+Pk.lenn(r), D)", "1n+k", "eK") + " : " + tr(f"R.rep(T, e, {put('t', 'w', D0)}, Con{{Pk.Sp(Con{{a, r}}, _), Con{{a, r}}}})"),
   f"    R.word1(T, e, t, a, r, w, {D0}, Pk.Sp(Con{{a, r}}, 1n+k), hp, hw, {cong('Nat','Nat','z => Nt.prd(z)','1n+Pk.lenn(r)','1n+Nat.double(w)','hn')}, h, odd.lo({ATW}, R.pr(e, t, k)), " +
   ch("U32", f"R.look(T, U32.shrn({D0}, 16n))", cong("U32","U32","z => R.look(T, z)",f"U32.shrn({D0}, 16n)","U32.shrn(R.pr(e, t, k), 16n)",f"odd.hi({ATW}, R.pr(e, t, k))"), "R.look(T, U32.shrn(R.pr(e, t, k), 16n))", cong("U32","U32","z => R.look(T, z)","U32.shrn(R.pr(e, t, k), 16n)","R.lane(e, t, 1n+k)","R.pr.hi(e, t, k)"), "R.look(T, R.lane(e, t, 1n+k))",
      "R.rep.at(T, e, t, Con{a, r}, h, 1n+k, hk)", "Pk.Sp(Con{a, r}, 1n+k)", sym("U32","U32.and(Pk.Sp(Con{a, r}, 1n+k), 255)","Pk.Sp(Con{a, r}, 1n+k)","R.sp8(Con{a, r}, 1n+k)"), "U32.and(Pk.Sp(Con{a, r}, 1n+k), 255)") + ")"])
d("REP7k", TPAR + ["+hn: " + eqn(lo, "1n+Nat.double(w)", "Nat"), "+k: Nat", "+eK: " + eqn(f"Nat.sub({lo}, D)", "1n+k", "Nat")], tr(f"R.rep(T, e, {t4([D0] + vv()[1:])}, Ob.cpy(7n, os, D))"),
  [f"%eK : {tr('R.rep(T, e, tree4(e, t, w, ' + D0 + ', R.pr(e, t, 1n+_), R.pr(e, t, 3n+_), R.pr(e, t, 5n+_)), Ob.cpy(7n, os, D))')}",
   f"REP7(T, e, t, os, w, D, hp, hw, h, h10, hD, hn, {D0}, ODD1(T, e, t, os, w, D, k, hp, Nt.lt.k(3n, w, {P2}, hw), h, hn, eK, Nt.lt.rw(1n+k, Nat.sub({lo}, D), {lo}, {sym('Nat', f'Nat.sub({lo}, D)', '1n+k', 'eK')}, Oc.sub.lt2(D, {lo}, 0n, Nt.le.trans(1n, 10n, D, {{==}}, Nt.ge.lt(D, 10n, h10)), hD))))"])
far(True)

com("Near copies\n-----------")
TP = BASE + ["+l: Nat", "+k: Nat", "+q: U32", "+su: U32"]
com("the two lanes from lane s on")
d("TWO", ["+e: Nat", HE, H2, "+t: " + BT, "+hp: " + tr("Arr.AR.perf(e, t)"), "+su: U32", "+k: Nat", "+es: " + eqn("U32.to_nat(su)", "k", "Nat"), "+hk: " + tr(lt("1n+R.hf(k)", P2))],
  eqn(f"Ln.two({arr('t')}, su)", f"({arr('t')}, R.pr(e, t, k))", P),
  [ch(P, f"Ln.two({arr('t')}, su)", cong(P, P, "r => Ln.two0(r, su)", f"Array.get(U32, {arr('t')}, U32.shrn(su, 1n))", f"({arr('t')}, {at('R.hf(k)')})", f"get0(e, he, h2, t, hp, U32.shrn(su, 1n), R.hf(k), R.half.ok2(su, k, es), Nt.lt.k(1n, R.hf(k), {P2}, hk))"),
      f"Ln.two1(Array.get(U32, {arr('t')}, (U32.shrn(su, 1n) + 1 : U32)), {at('R.hf(k)')}, U32.shln(U32.and(su, 1), 4n))", cong(P, P, f"r => Ln.two1(r, {at('R.hf(k)')}, U32.shln(U32.and(su, 1), 4n))", f"Array.get(U32, {arr('t')}, (U32.shrn(su, 1n) + 1 : U32))", f"({arr('t')}, {at('1n+R.hf(k)')})", f"get1(e, he, h2, t, hp, U32.shrn(su, 1n), R.hf(k), R.half.ok2(su, k, es), hk)"),
      f"({arr('t')}, F.fun({at('R.hf(k)')}, {at('1n+R.hf(k)')}, U32.shln(U32.and(su, 1), 4n)))", cong("U32", P, f"z => ({arr('t')}, F.fun({at('R.hf(k)')}, {at('1n+R.hf(k)')}, z))", "U32.shln(U32.and(su, 1), 4n)", "R.sh(R.od(k))", "R.shift.ok(su, k, es)"), f"({arr('t')}, R.pr(e, t, k))")])
com("a source 2 or more back ends by the word written")
d("src2", ["+D: Nat", "+n: Nat", "+w: Nat", "+h2: " + fa(lt("D", "2n")), "+hD: " + fa(lt("n", "D")), "+hn: " + tr(lt("n", "1n+Nat.double(w)"))], tr(lt("2n+Nat.sub(n, D)", "1n+Nat.double(w)")),
  ["Nt.le.trans(2n+Nat.sub(n, D), Nat.add(D, Nat.sub(n, D)), Nat.double(w), Nt.add.le.l(2n, D, Nat.sub(n, D), Nt.ge.lt(D, 2n, h2)), Nt.le.rw(Nat.add(D, Nat.sub(n, D)), n, Nat.double(w), DM.add_sub(D, n, hD), hn))"])
d("half.src", ["+k: Nat", "+w: Nat", "+h: " + tr(lt("2n+k", "1n+Nat.double(w)"))], tr(lt("1n+R.hf(k)", "1n+w")), ["Nt.le.rwb(1n+R.hf(k), R.hf(Nat.double(w)), w, R.hf.d0(w), hf.le(2n+k, Nat.double(w), h))"])
d("w2bd", ["+e: Nat", "+x: Nat", "+w: Nat", "+h: " + tr(lt("x", "1n+Nat.double(w)")), "+hw: " + tr(lt("w", P2))], tr(lt("x", "Lk.Bd(e)")),
  [f"Nt.ltB(x, Nat.double(w), Lk.Bd(e), h, Nt.ltB(Nat.double(w), {B2}, Lk.Bd(e), Nt.DM(w, {P2}, Nt.lt.le1(w, {P2}, hw)), Arr.AR.p2.lt(1n+e, 2n+e, Nt.le.refl(1n+e))))"])
LP = BASE + ["+k: Nat", "+q: U32", "+su: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+es: " + eqn("U32.to_nat(su)", "k", "Nat"), "+hw: " + tr(lt("Nat.add(n, w)", "1n+" + P2)), "+hd: " + fa(lt("D", "2n")), "+hD: " + fa(lt(lo, "D")), "+hn: " + eqn(lo, "Nat.double(w)", "Nat"), "+ek: " + eqn(f"Nat.sub({lo}, D)", "k", "Nat")]
pk = "R.pr(e, t, k)"
d("STEP2", ["+T: " + BT, "+e: Nat", "+t: " + BT, "+os: " + L, "+w: Nat", "+D: Nat", "+k: Nat", "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+hw: " + tr(lt("w", P2)), "+hd: " + fa(lt("D", "2n")), "+hD: " + fa(lt(lo, "D")), "+hn: " + eqn(lo, "Nat.double(w)", "Nat"), "+ek: " + eqn(f"Nat.sub({lo}, D)", "k", "Nat")],
  tr(f"R.rep(T, e, {put('t', 'w', pk)}, Ob.cpy(2n, os, D))"), ["%ek : " + tr(f"R.rep(T, e, {put('t', 'w', 'R.pr(e, t, _)')}, Ob.cpy(2n, os, D))"), "cwm(T, e, t, os, t, 0n, w, D, hp, hw, h, h, hn, Nt.ge.lt(D, 2n, hd), hD)"])
def cwl(n, c, q, s_): return f"Ln.cw_loop({n}, {c}, {q}, {s_})"
d("LOOP2", ["n: Nat"] + LP, RS(cwl("n", "F.Cf{" + arr("t") + "}", "q", "su"), "Ob.cpy(Nat.double(n), os, D)"),
  ["match n:", "  case 0n:", "    RS.mk(T, e, t, os, hp, h)", "  case 1n+(+p):",
   f"    +hw0 = Nt.lt.addr(p, w, {P2}, hw)",
   f"    +s2 = Nt.le.rw(2n+k, 2n+Nat.sub({lo}, D), Nat.double(w), {cong('Nat','Nat','z => 2n+z','k',f'Nat.sub({lo}, D)',sym('Nat',f'Nat.sub({lo}, D)','k','ek'))}, src2(D, {lo}, w, hd, hD, Nt.le.rw({lo}, Nat.double(w), Nat.double(w), hn, Nt.le.refl(Nat.double(w)))))",
   f"    +hk = Nt.ltB(1n+R.hf(k), w, {P2}, half.src(k, w, s2), hw0)",
   f"    RS.eq(T, e, {cwl('1n+p', 'F.Cf{' + arr('t') + '}', 'q', 'su')}, {cwl('p', 'F.Cf{' + arr(put('t','w',pk)) + '}', '(q + 1 : U32)', '(su + 2 : U32)')}, Ob.cpy(Nat.double(p), Ob.cpy(2n, os, D), D), " +
   ch(CF, cwl('1n+p', 'F.Cf{' + arr('t') + '}', 'q', 'su'), cong(P, CF, "r => " + cwl("p", "Ln.cw_put(r, q)", "(q + 1 : U32)", "(su + 2 : U32)"), f"Ln.two({arr('t')}, su)", f"({arr('t')}, {pk})", "TWO(e, he, h2, t, hp, su, k, es, hk)"),
      cwl("p", f"F.Cf{{Array.set(U32, {arr('t')}, q, {pk})}}", "(q + 1 : U32)", "(su + 2 : U32)"), cong(A, CF, "z => " + cwl("p", "F.Cf{z}", "(q + 1 : U32)", "(su + 2 : U32)"), f"Array.set(U32, {arr('t')}, q, {pk})", arr(put("t", "w", pk)), f"set0(e, he, h2, t, hp, q, w, eq, {pk}, hw0)"),
      cwl('p', 'F.Cf{' + arr(put('t','w',pk)) + '}', '(q + 1 : U32)', '(su + 2 : U32)')) +
   f", LOOP2(p, T, e, he, h2, {put('t','w',pk)}, Ob.cpy(2n, os, D), 1n+w, D, 2n+k, (q + 1 : U32), (su + 2 : U32), Arr.AR.perf.put(e, t, w, {pk}, hp), STEP2(T, e, t, os, w, D, k, hp, h, hw0, hd, hD, hn, ek), Fo.UA1(e, h2, q, w, eq, w1bd(e, w, hw0)), Fo.UA2(e, h2, su, k, es, w2bd(e, 2n+k, w, s2, hw0)), " +
   f"Nt.le.rw(Nat.add(p, 1n+w), 1n+Nat.add(p, w), {P2}, Arr.C4.Nat.add_succ(p, w), hw), hd, Oc.ge.add(2n, {lo}, D, hD), {cong('Nat','Nat','z => 2n+z',lo,'Nat.double(w)','hn')}, " + ch("Nat", f"Nat.sub(2n+{lo}, D)", f"sub.addl(2n, D, {lo}, hD)", f"2n+Nat.sub({lo}, D)", cong("Nat","Nat","z => 2n+z",f"Nat.sub({lo}, D)","k","ek"), "2n+k") + "))"])
d("w1bd", ["+e: Nat", "+w: Nat", "+hw: " + tr(lt("w", P2))], tr(lt("1n+w", "Lk.Bd(e)")), [f"Nt.ltB(1n+w, {P2}, Lk.Bd(e), hw, bdp(e))"])
out[-2], out[-1] = out[-1], out[-2]
d("CUT2", ["+X: Nat", "+len: Nat", "+T: " + BT, "+e: Nat", "-x: F.Cf", "+os: " + L, "+D: Nat", "+hl: " + tr(lt("len", "1n+X")), "r: " + RS("x", "Ob.cpy(X, os, D)")], RS("x", "Ob.cpy(len, os, D)"),
  ["+g = Nat.sub(X, len)", "+q = " + ch(L, "Ob.cpy(X, os, D)", cong("Nat", L, "z => Ob.cpy(z, os, D)", "X", "Nat.add(len, g)", sym("Nat", "Nat.add(len, g)", "X", "DM.add_sub(len, X, Nt.le.nlt(len, X, hl))")), "Ob.cpy(Nat.add(len, g), os, D)", "Oc.cpy.add(len, g, os, D)", "Ob.cpy(g, Ob.cpy(len, os, D), D)"),
   "RS.drop(g, T, e, x, Ob.cpy(len, os, D), D, RS.rw(T, e, x, Ob.cpy(X, os, D), Ob.cpy(g, Ob.cpy(len, os, D), D), q, r))"])
com("the first word, under its mask")
def mw(o, v, odd): return d0(o, v) if odd else v
def mput(o, v, odd):
    r = f"U32.or(U32.and({o}, U32.and(U32.sub(0, {odd}), 65535)), U32.and({v}, U32.not(U32.and(U32.sub(0, {odd}), 65535))))"
    return r
for odd in (0, 1):
    W = mw(ATW, "v", odd)
    d(f"M1{'eo'[odd]}", ["+e: Nat", HE, H2, "+t: " + BT, "+w: Nat", "+hp: " + tr("Arr.AR.perf(e, t)"), "+q: U32", "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+hw: " + tr(lt("w", P2)), "+v: U32"],
      eqn(f"Ln.cw_m1(Array.get(U32, {arr('t')}, q), v, q, {odd})", "F.Cf{" + arr(put("t", "w", W)) + "}", CF),
      [ch(CF, f"Ln.cw_m1(Array.get(U32, {arr('t')}, q), v, q, {odd})", cong(P, CF, f"r => Ln.cw_m1(r, v, q, {odd})", f"Array.get(U32, {arr('t')}, q)", f"({arr('t')}, {ATW})", "get0(e, he, h2, t, hp, q, w, eq, hw)"),
        f"F.Cf{{Array.set(U32, {arr('t')}, q, {mput(ATW, 'v', odd)})}}", cong("U32", CF, f"z => F.Cf{{Array.set(U32, {arr('t')}, q, z)}}", mput(ATW, "v", odd), W, f"even.word({ATW}, v)" if not odd else "{==}"),
        f"F.Cf{{Array.set(U32, {arr('t')}, q, {W})}}", cong(A, CF, "z => F.Cf{z}", f"Array.set(U32, {arr('t')}, q, {W})", arr(put("t","w",W)), f"set0(e, he, h2, t, hp, q, w, eq, {W}, hw)"), "F.Cf{" + arr(put("t","w",W)) + "}")])

com("the loop after a masked first word, and cut to the length")
HB = "+hb: " + tr(lt(f"8n+Nat.add(l, {lo})", B2))
def near(odd):
    W = mw(ATW, pk, odd); t1 = put("t", "w", W); c = 1 if odd else 2; nn_ = "R.hf(1n+l)" if odd else "R.hf(l)"; l1 = "1n+l" if odd else "l"
    lenE = "1n+Nat.double(w)" if odd else "Nat.double(w)"
    x0 = f"Ln.cw_loop(U32.to_nat(nu), Ln.cw_m0(Ln.two({arr('t')}, su), q, {odd}), (q + 1 : U32), (su + 2 : U32))"
    def lp(n, c_): return f"Ln.cw_loop({n}, {c_}, (q + 1 : U32), (su + 2 : U32))"
    xs = [x0, cong(P, CF, f"r => {lp('U32.to_nat(nu)', f'Ln.cw_m0(r, q, {odd})')}", f"Ln.two({arr('t')}, su)", f"({arr('t')}, {pk})", "TWO(e, he, h2, t, hp, su, k, es, hk)"),
          lp("U32.to_nat(nu)", f"Ln.cw_m1(Array.get(U32, {arr('t')}, q), {pk}, q, {odd})"), cong(CF, CF, "z => " + lp("U32.to_nat(nu)", "z"), f"Ln.cw_m1(Array.get(U32, {arr('t')}, q), {pk}, q, {odd})", "F.Cf{" + arr(t1) + "}", f"M1{'eo'[odd]}(e, he, h2, t, w, hp, q, eq, hw0, {pk})"),
          lp("U32.to_nat(nu)", "F.Cf{" + arr(t1) + "}"), cong("Nat", CF, "z => " + lp("z", "F.Cf{" + arr(t1) + "}"), "U32.to_nat(nu)", nn_, "en"), lp(nn_, "F.Cf{" + arr(t1) + "}")]
    if odd:
        ekn = "eK2"; rp = f"ODD1(T, e, t, os, w, D, k, hp, hw0, h, hn, eK, hk1)"
    else:
        rp = "STEP2(T, e, t, os, w, D, k, hp, h, hw0, hd, hD, hn, ek)"
    sub_ = f"Nat.sub({lo}, D)"
    body = [f"+hW = NB({nn_}, {l1}, w, {P2}, half.dn({l1}), " + (f"Nt.lt.rw(9n+Nat.add(l, Nat.double(w)), 8n+Nat.add(l, {lo}), {B2}, {cong('Nat','Nat','z => 8n+z','1n+Nat.add(l, Nat.double(w))',f'Nat.add(l, {lo})', ch('Nat','1n+Nat.add(l, Nat.double(w))',sym('Nat','Nat.add(l, 1n+Nat.double(w))','1n+Nat.add(l, Nat.double(w))','Arr.C4.Nat.add_succ(l, Nat.double(w))'),'Nat.add(l, 1n+Nat.double(w))',cong('Nat','Nat','z => Nat.add(l, z)','1n+Nat.double(w)',lo,sym('Nat',lo,'1n+Nat.double(w)','hn')),f'Nat.add(l, {lo})'))}, hb)" if odd else
               f"Nt.lt.rw(8n+Nat.add(l, Nat.double(w)), 8n+Nat.add(l, {lo}), {B2}, {cong('Nat','Nat','z => 8n+Nat.add(l, z)','Nat.double(w)',lo,sym('Nat',lo,'Nat.double(w)','hn'))}, hb)") + ")",
            f"+hw1 = Nt.lt.k({nn_}, 2n+w, {P2}, Nt.lt.rw(Nat.add({nn_}, 2n+w), Nat.add({nn_}, 2n+w), {P2}, {{==}}, hW))",
            f"+hw0 = Nt.lt.k(2n, w, {P2}, hw1)"]
    if odd:
        body += [f"+eK = {ch('Nat', sub_, cong('Nat','Nat','z => Nat.sub(z, D)',lo,'1n+Nat.double(w)','hn'), 'Nat.sub(1n+Nat.double(w), D)', 'Oc.sub.s1(D, Nat.double(w), hDw)', '1n+Nat.sub(Nat.double(w), D)', cong('Nat','Nat','z => 1n+z','Nat.sub(Nat.double(w), D)','k','hK'), '1n+k')}",
                 f"+hD = {ch('Bool', lt(lo,'D'), cong('Nat','Bool','z => Nat.is_lt(z, D)',lo,'1n+Nat.double(w)','hn'), lt('1n+Nat.double(w)','D'), 'Oc.ge.add(1n, Nat.double(w), D, hDw)', 'False{}')}",
                 f"+hk1 = Nt.lt.rw(1n+k, {sub_}, {lo}, {sym('Nat', sub_, '1n+k', 'eK')}, Oc.sub.lt2(D, {lo}, 0n, hd1, hD))",
                 f"+kw = Nt.le.rwb(k, Nt.prd({lo}), Nat.double(w), {cong('Nat','Nat','z => Nt.prd(z)',lo,'1n+Nat.double(w)','hn')}, pred.lt(k, {lo}, hk1))"]
    else:
        body += [f"+kw = Nt.le.rw(k, {sub_}, Nat.double(w), {sym('Nat', sub_, 'k', 'ek')}, Nt.le.rwb({sub_}, {lo}, Nat.double(w), hn, Rd.sub.lt({lo}, D, 1n+{lo}, Nt.le.refl({lo}))))"]
    body += [f"+hk = Nt.ltB(1n+R.hf(k), 1n+w, {P2}, Nt.le.rwb(R.hf(k), R.hf(Nat.double(w)), w, R.hf.d0(w), hf.le(k, Nat.double(w), kw)), Nt.lt.k(1n, 1n+w, {P2}, hw1))"]
    body_l = lambda D_, hd_: None
    ekn = ch("Nat", f"Nat.sub({c}n+{lo}, D)", f"sub.addl({c}n, D, {lo}, hD)", f"{c}n+{sub_}", cong("Nat","Nat",f"z => {c}n+z",sub_,"1n+k" if odd else "k","eK" if odd else "ek"), "2n+k")
    m = (f"LOOP2({nn_}, T, e, he, h2, {t1}, Ob.cpy({c}n, os, D), 1n+w, D, 2n+k, (q + 1 : U32), (su + 2 : U32), Arr.AR.perf.put(e, t, w, {W}, hp), {rp}, Fo.UA1(e, h2, q, w, eq, w1bd(e, w, hw0)), Fo.UA2(e, h2, su, k, es, w2bd(e, 2n+k, 1n+w, kw, Nt.lt.k(1n, 1n+w, {P2}, hw1))), "
         f"Nt.lt.le1(Nat.add({nn_}, 1n+w), {P2}, Nt.lt.rw(Nat.add({nn_}, 1n+w), Nat.add({nn_}, 1n+w), {P2}, {{==}}, add.lt1({nn_}, 1n+w, {P2}, hW))), hd, Oc.ge.add({c}n, {lo}, D, hD), {cong('Nat','Nat',f'z => {c}n+z',lo,lenE,'hn')}, {ekn})")
    body += [f"RS.eq(T, e, {x0}, {xs[-1]}, Ob.cpy(1n+l, os, D), {ch(CF, *xs)}, CUT2(Nat.add({c}n, Nat.double({nn_})), 1n+l, T, e, {xs[-1]}, os, D, half.up({l1}), RS.rw(T, e, {xs[-1]}, Ob.cpy(Nat.double({nn_}), Ob.cpy({c}n, os, D), D), Ob.cpy({c}n+Nat.double({nn_}), os, D), {{==}}, {m})))"]
    ps = TP + ["+nu: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+es: " + eqn("U32.to_nat(su)", "k", "Nat"), "+en: " + eqn("U32.to_nat(nu)", nn_, "Nat"), "+hd: " + fa(lt("D", "2n")), "+hn: " + eqn(lo, lenE, "Nat"), HB]
    ps += ["+hDw: " + fa(lt("Nat.double(w)", "D")), "+hK: " + eqn("Nat.sub(Nat.double(w), D)", "k", "Nat"), "+hd1: " + tr(lt("0n", "D"))] if odd else ["+hD: " + fa(lt(lo, "D")), "+ek: " + eqn(sub_, "k", "Nat")]
    d("NEARo" if odd else "NEARe", ps, RS(x0, "Ob.cpy(1n+l, os, D)"), body)
d("add.lt1", ["+a: Nat", "+b: Nat", "+B: Nat", "+h: " + tr(lt("Nat.add(a, 1n+b)", "B"))], tr(lt("Nat.add(a, b)", "B")), ["Nt.lt.k(1n, Nat.add(a, b), B, Nt.lt.rw(1n+Nat.add(a, b), Nat.add(a, 1n+b), B, " + sym("Nat", "Nat.add(a, 1n+b)", "1n+Nat.add(a, b)", "Arr.C4.Nat.add_succ(a, b)") + ", h))"])
d("pred.lt", ["+k: Nat", "n: Nat", "+h: " + tr(lt("1n+k", "n"))], tr(lt("k", "1n+Nt.prd(n)")), ["match n:", "  case 0n:", "    Nt.nolt0(" + tr(lt("k", "1n+Nt.prd(0n)")) + ", 1n+k, h)", "  case 1n+(+m):", "    Nt.lt.le1(k, m, h)"])
com("the near loop's words fit")
d("NB", ["+h: Nat", "+N: Nat", "+w: Nat", "+B: Nat", "+h1: " + tr(lt("Nat.double(h)", "1n+N")), "+h2: " + tr(lt("8n+Nat.add(N, Nat.double(w))", "Nat.double(B)"))], tr(lt("Nat.add(h, 2n+w)", "B")),
  ["+x = Nt.le.rw(2n+Nat.double(Nat.add(h, 2n+w)), 2n+Nat.add(Nat.double(h), 4n+Nat.double(w)), 2n+Nat.add(N, 4n+Nat.double(w)), " + cong("Nat","Nat","z => 2n+z","Nat.double(Nat.add(h, 2n+w))","Nat.add(Nat.double(h), 4n+Nat.double(w))","Arr.C4.Nat.double_add(h, 2n+w)") + ", Nt.add.le.l(Nat.double(h), N, 4n+Nat.double(w), h1))",
   "+y = Nt.ltB(2n+Nat.double(Nat.add(h, 2n+w)), 2n+Nat.add(N, 4n+Nat.double(w)), Nat.double(B), x, Nt.lt.rw(2n+Nat.add(N, 4n+Nat.double(w)), 6n+Nat.add(N, Nat.double(w)), Nat.double(B), " + cong("Nat","Nat","z => 2n+z","Nat.add(N, 4n+Nat.double(w))","4n+Nat.add(N, Nat.double(w))","Oc.add4s(N, Nat.double(w))") + ", Nt.lt.k(2n, 6n+Nat.add(N, Nat.double(w)), Nat.double(B), h2)))",
   "+z = hf.le(2n+Nat.double(Nat.add(h, 2n+w)), Nat.double(B), Nt.lt.le1(2n+Nat.double(Nat.add(h, 2n+w)), Nat.double(B), y))",
   "Nt.le.rw(1n+Nat.add(h, 2n+w), 1n+R.hf(Nat.double(Nat.add(h, 2n+w))), B, " + cong("Nat","Nat","q => 1n+q","Nat.add(h, 2n+w)","R.hf(Nat.double(Nat.add(h, 2n+w)))",sym("Nat","R.hf(Nat.double(Nat.add(h, 2n+w)))","Nat.add(h, 2n+w)","R.hf.d0(Nat.add(h, 2n+w))")) + ", Nt.le.rwb(1n+R.hf(Nat.double(Nat.add(h, 2n+w))), R.hf(Nat.double(B)), B, R.hf.d0(B), z))"])
near(0); near(1)

com("A run\n-----")
dup = "U32.or(U32.and(v, 65535), U32.shln(U32.and(v, 65535), 16n))"
lv = f"By.b4(By.byte0(v), By.byte1(v), {Z}, {Z})"; hv = f"By.b4({Z}, {Z}, By.byte0(v), By.byte1(v))"; dv = "By.b4(By.byte0(v), By.byte1(v), By.byte0(v), By.byte1(v))"
lov = ch("U32", "U32.and(v, 65535)", cong("U32", "U32", "z => U32.and(z, 65535)", "v", b4("v"), "By.split(v)"), f"U32.and({b4('v')}, 65535)", f"R.lo.b4({bs('v')})", lv)
d("dup.eq", ["+v: U32"], eqn(dup, dv, "U32"), [f"%{sym('U32', 'U32.and(v, 65535)', lv, lov)} : " + eqn("U32.or(_, U32.shln(_, 16n))", dv, "U32"),
   ch("U32", f"U32.or({lv}, U32.shln({lv}, 16n))", cong("U32","U32",f"z => U32.or({lv}, z)",f"U32.shln({lv}, 16n)",hv,f"By.shl16(By.byte0(v), By.byte1(v), {Z}, {Z})"), f"U32.or({lv}, {hv})", "or.lohi(By.byte0(v), By.byte1(v), Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), By.byte0(v), By.byte1(v))", dv)])
for nm, f, g in (("lo", "U32.and({}, 65535)", "R.lo.b4"), ("hi", "U32.shrn({}, 16n)", "R.hi.b4")):
    d("dup." + nm, ["+v: U32"], eqn(f.format(dup), "U32.and(v, 65535)", "U32"), [ch("U32", f.format(dup), cong("U32","U32","z => " + f.format("z"), dup, dv, "dup.eq(v)"), f.format(dv), f"{g}(By.byte0(v), By.byte1(v), By.byte0(v), By.byte1(v))", lv, sym("U32", "U32.and(v, 65535)", lv, lov), "U32.and(v, 65535)")])
com("two more of the last byte c")
LAST = f"Nat.sub({lo}, 1n)"
d("run2", ["+os: " + L, "+c: U32", "+hc: " + eqn(f"Pk.Sp(os, {LAST})", "c", "U32"), "+h8: " + eqn("U32.and(c, 255)", "c", "U32")], eqn("Ob.cpy(1n, Con{c, os}, 1n)", "Con{c, Con{c, os}}", L),
  [cong("U32", L, "z => Con{z, Con{c, os}}", "Pk.Sp(Con{c, os}, Nat.sub(1n+Pk.lenn(os), 1n))", "c", "top.c(os, c, h8)")])
d("top.c", ["+os: " + L, "+c: U32", "+h8: " + eqn("U32.and(c, 255)", "c", "U32")], eqn("Pk.Sp(Con{c, os}, Nat.sub(1n+Pk.lenn(os), 1n))", "c", "U32"),
  ["%" + sym("Nat", "Nat.sub(Pk.lenn(os), 0n)", lo, f"Lk.sub0({lo})") + " : " + eqn("Pk.Sp(Con{c, os}, _)", "c", "U32"),
   "%" + sym("Bool", f"Nat.is_eq({lo}, {lo})", "True{}", f"Pk.eq.refl({lo})") + " : " + eqn(f"Bool.pick(U32, _, U32.and(c, 255), Pk.Sp(os, {lo}))", "c", "U32"), "h8"])
out[-2], out[-1] = out[-1], out[-2]
d("cpyc", ["+m: Nat", "+os: " + L, "+c: U32", "+hc: " + eqn(f"Pk.Sp(os, {LAST})", "c", "U32")], eqn("Ob.cpy(1n+m, os, 1n)", "Ob.cpy(m, Con{c, os}, 1n)", L), [cong("U32", L, "z => Ob.cpy(m, Con{z, os}, 1n)", f"Pk.Sp(os, {LAST})", "c", "hc")])
CP = ["+c: U32", "+hc: " + eqn(f"Pk.Sp(os, {LAST})", "c", "U32"), "+h8: " + eqn("U32.and(c, 255)", "c", "U32")]
def fl(n, a_, q_): return f"Ln.fill({n}, F.Cf{{{a_}}}, {q_}, v)"
c8_ = lambda e_: ch("U32", "R.look(T, " + e_ + ")", "h" + ("0" if "and" in e_ else "1"), "c", sym("U32", "U32.and(c, 255)", "c", "h8"), "U32.and(c, 255)")
CC = "Con{c, Con{c, os}}"
d("FILL", ["n: Nat"] + ["+T: " + BT, "+e: Nat", HE, H2, "+t: " + BT, "+os: " + L, "+w: Nat", "+q: U32", "+v: U32"] + CP + ["+h0: " + eqn("R.look(T, U32.and(v, 65535))", "c", "U32"), "+h1: " + eqn("R.look(T, U32.shrn(v, 16n))", "c", "U32"), "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+hw: " + tr(lt("Nat.add(n, w)", "1n+" + P2)), "+hn: " + eqn(lo, "Nat.double(w)", "Nat")],
  RS(fl("n", arr("t"), "q"), "Ob.cpy(Nat.double(n), os, 1n)"),
  ["match n:", "  case 0n:", "    RS.mk(T, e, t, os, hp, h)", "  case 1n+(+p):", f"    +hw0 = Nt.lt.addr(p, w, {P2}, hw)",
   f"    +r2 = R.word2(T, e, t, os, w, v, c, c, hp, hw0, hn, h, {c8_('U32.and(v, 65535)')}, {c8_('U32.shrn(v, 16n)')})",
   f"    +qc = " + ch(L, "Ob.cpy(Nat.double(p), Con{c, Con{c, os}}, 1n)", cong(L, L, "z => Ob.cpy(Nat.double(p), z, 1n)", CC, "Ob.cpy(1n, Con{c, os}, 1n)", sym(L, "Ob.cpy(1n, Con{c, os}, 1n)", CC, "run2(os, c, hc, h8)")), "Ob.cpy(1n+Nat.double(p), Con{c, os}, 1n)", sym(L, "Ob.cpy(2n+Nat.double(p), os, 1n)", "Ob.cpy(1n+Nat.double(p), Con{c, os}, 1n)", "cpyc(1n+Nat.double(p), os, c, hc)"), "Ob.cpy(Nat.double(1n+p), os, 1n)"),
   f"    RS.eq(T, e, {fl('1n+p', arr('t'), 'q')}, {fl('p', arr(put('t','w','v')), '(q + 1 : U32)')}, Ob.cpy(Nat.double(1n+p), os, 1n), {cong(A, CF, 'z => ' + fl('p','z','(q + 1 : U32)'), f'Array.set(U32, {arr(chr(116))}, q, v)', arr(put('t','w','v')), 'set0(e, he, h2, t, hp, q, w, eq, v, hw0)')}, " +
   f"RS.rw(T, e, {fl('p', arr(put('t','w','v')), '(q + 1 : U32)')}, Ob.cpy(Nat.double(p), {CC}, 1n), Ob.cpy(Nat.double(1n+p), os, 1n), qc, FILL(p, T, e, he, h2, {put('t','w','v')}, {CC}, 1n+w, (q + 1 : U32), v, c, top.c(Con{{c, os}}, c, h8), h8, h0, h1, Arr.AR.perf.put(e, t, w, v, hp), r2, Fo.UA1(e, h2, q, w, eq, w1bd(e, w, hw0)), Nt.le.rw(Nat.add(p, 1n+w), 1n+Nat.add(p, w), {P2}, Arr.C4.Nat.add_succ(p, w), hw), {cong('Nat','Nat','z => 2n+z',lo,'Nat.double(w)','hn')})))"])
def run(odd):
    v_ = f"R.pr(e, t, k)"; dv_ = dup.replace("U32.and(v, 65535)", f"U32.and({v_}, 65535)")
    W = mw(ATW, dv_, odd); t1 = put("t", "w", W); nn_ = "R.hf(1n+l)" if odd else "R.hf(l)"; l1 = "1n+l" if odd else "l"; c_ = 1 if odd else 2; lenE = "1n+Nat.double(w)" if odd else "Nat.double(w)"
    fill = lambda n, c1: f"Ln.fill({n}, {c1}, (q + 1 : U32), {dv_})"
    x0 = f"Ln.run1(Ln.two({arr('t')}, su), q, {odd}, ku)"; nu = "U32.to_nat((ku - 1 : U32))"
    xs = [x0, cong(P, CF, f"r => Ln.run1(r, q, {odd}, ku)", f"Ln.two({arr('t')}, su)", f"({arr('t')}, {v_})", "TWO(e, he, h2, t, hp, su, k, es, hk)"),
          fill(nu, f"Ln.cw_m1(Array.get(U32, {arr('t')}, q), {dv_}, q, {odd})"), cong(CF, CF, "z => " + fill(nu, "z"), f"Ln.cw_m1(Array.get(U32, {arr('t')}, q), {dv_}, q, {odd})", "F.Cf{" + arr(t1) + "}", f"M1{'eo'[odd]}(e, he, h2, t, w, hp, q, eq, hw0, {dv_})"),
          fill(nu, "F.Cf{" + arr(t1) + "}"), cong("Nat", CF, "z => " + fill("z", "F.Cf{" + arr(t1) + "}"), nu, nn_, "en"), fill(nn_, "F.Cf{" + arr(t1) + "}")]
    c = "Pk.Sp(os, k)"; CO = f"Con{{{c}, os}}"; CCO = f"Con{{{c}, {CO}}}"
    lk_ = ch("U32", f"R.look(T, U32.and({v_}, 65535))", cong("U32","U32","z => R.look(T, z)",f"U32.and({v_}, 65535)","R.lane(e, t, k)","R.pr.lo(e, t, k)"), "R.look(T, R.lane(e, t, k))", "R.rep.at(T, e, t, os, h, k, hkl)", c)
    def lkd(nm, f): return ch("U32", f"R.look(T, {f.format(dv_)})", cong("U32","U32","z => R.look(T, z)", f.format(dv_), f"U32.and({v_}, 65535)", f"dup.{nm}({v_})"), f"R.look(T, U32.and({v_}, 65535))", "lk", c)
    cb = sym("U32", f"U32.and({c}, 255)", c, "h8")
    ih8 = lambda e_: f"Equal.trans(U32, R.look(T, {e_[0]}), {c}, U32.and({c}, 255), {e_[1]}, {cb})"
    f0 = (f"U32.and({dv_}, 65535)", "lo_"); f1 = (f"U32.shrn({dv_}, 16n)", "hi_")
    body = ["+lx = " + ch("Nat", LAST, "ek", "k") if False else f"+hkl = Nt.lt.rw(k, {LAST}, {lo}, {sym('Nat', LAST, 'k', 'ek')}, Oc.sub.lt2(1n, {lo}, 0n, {{==}}, hD))"]
    hbx = (f"Nt.lt.rw(9n+Nat.add(l, Nat.double(w)), 8n+Nat.add(l, {lo}), {B2}, {cong('Nat','Nat','z => 8n+z','1n+Nat.add(l, Nat.double(w))',f'Nat.add(l, {lo})', ch('Nat','1n+Nat.add(l, Nat.double(w))',sym('Nat','Nat.add(l, 1n+Nat.double(w))','1n+Nat.add(l, Nat.double(w))','Arr.C4.Nat.add_succ(l, Nat.double(w))'),'Nat.add(l, 1n+Nat.double(w))',cong('Nat','Nat','z => Nat.add(l, z)','1n+Nat.double(w)',lo,sym('Nat',lo,'1n+Nat.double(w)','hn')),f'Nat.add(l, {lo})'))}, hb)" if odd else
               f"Nt.lt.rw(8n+Nat.add(l, Nat.double(w)), 8n+Nat.add(l, {lo}), {B2}, {cong('Nat','Nat','z => 8n+Nat.add(l, z)','Nat.double(w)',lo,sym('Nat',lo,'Nat.double(w)','hn'))}, hb)")
    body += [f"+hW = NB({nn_}, {l1}, w, {P2}, half.dn({l1}), {hbx})", f"+hw1 = Nt.lt.k({nn_}, 2n+w, {P2}, hW)", f"+hw0 = Nt.lt.k(2n, w, {P2}, hw1)",
        (f"+kw = Nt.le.rwb(k, Nt.prd({lo}), Nat.double(w), {cong('Nat','Nat','z => Nt.prd(z)',lo,'1n+Nat.double(w)','hn')}, Nt.le.rwb(k, {LAST}, Nt.prd({lo}), sub.prd({lo}), Nt.le.rw(k, {LAST}, {LAST}, {sym('Nat', LAST, 'k', 'ek')}, Nt.le.refl({LAST}))))" if odd else f"+kw = Nt.le.rwb(k, {lo}, Nat.double(w), hn, Nt.lt.le1(k, {lo}, hkl))"),
        f"+hk = Nt.ltB(1n+R.hf(k), 1n+w, {P2}, Nt.le.rwb(R.hf(k), R.hf(Nat.double(w)), w, R.hf.d0(w), hf.le(k, Nat.double(w), kw)), Nt.lt.k(1n, 1n+w, {P2}, hw1))",
        f"+lk = {lk_}", f"+h8 = R.sp8(os, k)", f"+lo_ = {lkd('lo', 'U32.and({}, 65535)')}", f"+hi_ = {lkd('hi', 'U32.shrn({}, 16n)')}",
        f"+hc = {cong('Nat','U32','z => Pk.Sp(os, z)',LAST,'k','ek')}"]
    if not odd:
        body += [f"+r1 = R.word2(T, e, t, os, w, {dv_}, {c}, {c}, hp, hw0, hn, h, {ih8(f0)}, {ih8(f1)})"]
        os1 = CCO; hcn = f"top.c({CO}, {c}, h8)"
        qc = ch(L, f"Ob.cpy(Nat.double({nn_}), {CCO}, 1n)", cong(L, L, f"z => Ob.cpy(Nat.double({nn_}), z, 1n)", CCO, f"Ob.cpy(1n, {CO}, 1n)", sym(L, f"Ob.cpy(1n, {CO}, 1n)", CCO, f"run2(os, {c}, hc, h8)")), f"Ob.cpy(1n+Nat.double({nn_}), {CO}, 1n)", sym(L, f"Ob.cpy(2n+Nat.double({nn_}), os, 1n)", f"Ob.cpy(1n+Nat.double({nn_}), {CO}, 1n)", f"cpyc(1n+Nat.double({nn_}), os, {c}, hc)"), f"Ob.cpy(2n+Nat.double({nn_}), os, 1n)")
    else:
        body += [f"+r1 = ODDW(T, e, t, os, w, {W}, {c}, hp, hw0, h, hn, odd.lo({ATW}, {dv_}), {ch('U32', f'R.look(T, U32.shrn({W}, 16n))', cong('U32','U32','z => R.look(T, z)',f'U32.shrn({W}, 16n)',f'U32.shrn({dv_}, 16n)',f'odd.hi({ATW}, {dv_})'), f'R.look(T, U32.shrn({dv_}, 16n))', ih8(f1), f'U32.and({c}, 255)')})"]
        os1 = CO; hcn = f"top.c(os, {c}, h8)"
        qc = sym(L, f"Ob.cpy(1n+Nat.double({nn_}), os, 1n)", f"Ob.cpy(Nat.double({nn_}), {CO}, 1n)", f"cpyc(Nat.double({nn_}), os, {c}, hc)")
    body += [f"+qc = {qc}"]
    m = f"FILL({nn_}, T, e, he, h2, {t1}, {os1}, 1n+w, (q + 1 : U32), {dv_}, {c}, {hcn}, h8, lo_, hi_, Arr.AR.perf.put(e, t, w, {W}, hp), r1, Fo.UA1(e, h2, q, w, eq, w1bd(e, w, hw0)), Nt.lt.le1(Nat.add({nn_}, 1n+w), {P2}, add.lt1({nn_}, 1n+w, {P2}, hW)), {cong('Nat','Nat',f'z => {c_}n+z',lo,lenE,'hn')})"
    body += [f"RS.eq(T, e, {x0}, {xs[-1]}, Ob.cpy(1n+l, os, 1n), {ch(CF, *xs)}, CUT2({c_}n+Nat.double({nn_}), 1n+l, T, e, {xs[-1]}, os, 1n, half.up({l1}), RS.rw(T, e, {xs[-1]}, Ob.cpy(Nat.double({nn_}), {os1}, 1n), Ob.cpy({c_}n+Nat.double({nn_}), os, 1n), qc, {m})))"]
    ps = [x for x in TP if x != "+D: Nat"] + ["+ku: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+eq: " + eqn("U32.to_nat(q)", "w", "Nat"), "+es: " + eqn("U32.to_nat(su)", "k", "Nat"), "+en: " + eqn("U32.to_nat((ku - 1 : U32))", nn_, "Nat"), "+hn: " + eqn(lo, lenE, "Nat"), HB, "+hD: " + fa(lt(lo, "1n")), "+ek: " + eqn(LAST, "k", "Nat")]
    d("RUN" + "eo"[odd], ps, RS(x0, "Ob.cpy(1n+l, os, 1n)"), body)
d("sub.prd", ["n: Nat"], eqn("Nat.sub(n, 1n)", "Nt.prd(n)", "Nat"), ["match n:", "  case 0n:", "    {==}", "  case 1n+(+m):", "    Lk.sub0(m)"])
d("ODDW", ["+T: " + BT, "+e: Nat", "+t: " + BT, "os: " + L, "+w: Nat", "+v: U32", "+b: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+hw: " + tr(lt("w", P2)), "+h: " + tr("R.rep(T, e, t, os)"), "+hn: " + eqn(lo, "1n+Nat.double(w)", "Nat"), "+h0: " + eqn("U32.and(v, 65535)", f"U32.and({ATW}, 65535)", "U32"), "+h1: " + eqn("R.look(T, U32.shrn(v, 16n))", "U32.and(b, 255)", "U32")],
  tr(f"R.rep(T, e, {put('t', 'w', 'v')}, Con{{b, os}})"), ["match os:", "  case Nil{}:", "    Nt.clash0(" + tr(f"R.rep(T, e, {put('t', 'w', 'v')}, Con{{b, Nil{{}}}})") + ", Nat.double(w), hn)", "  case Con{+a, +r}:", "    R.word1(T, e, t, a, r, w, v, b, hp, hw, " + cong('Nat','Nat','z => Nt.prd(z)','1n+Pk.lenn(r)','1n+Nat.double(w)','hn') + ", h, h0, h1)"])
run(0); run(1)

com("Any copy\n--------")
d("dec2", ["n: Nat"], eqn("n", "R.up(R.od(n), Nat.double(R.hf(n)))", "Nat"), ["match n:", "  case 0n:", "    {==}", "  case 1n:", "    {==}", "  case 2n+(+p):",
   "    " + ch("Nat", "2n+p", cong("Nat","Nat","z => 2n+z","p","R.up(R.od(p), Nat.double(R.hf(p)))","dec2(p)"), "2n+R.up(R.od(p), Nat.double(R.hf(p)))", sym("Nat","R.up(R.od(p), 2n+Nat.double(R.hf(p)))","2n+R.up(R.od(p), Nat.double(R.hf(p)))","up2(R.od(p), Nat.double(R.hf(p)))"), "R.up(R.od(p), 2n+Nat.double(R.hf(p)))")])
d("up2", ["o: Bool", "+h: Nat"], eqn("R.up(o, 2n+h)", "2n+R.up(o, h)", "Nat"), ["match o:", "  case True{}:", "    {==}", "  case False{}:", "    {==}"])
out[-2], out[-1] = out[-1], out[-2]
d("UADD", ["+e: Nat", H2, "+a: U32", "+b: U32", "+x: Nat", "+y: Nat", "+ha: " + eqn("U32.to_nat(a)", "x", "Nat"), "+hb: " + eqn("U32.to_nat(b)", "y", "Nat"), "+h: " + tr(lt("Nat.add(x, y)", B2))], eqn("U32.to_nat((a + b : U32))", "Nat.add(x, y)", "Nat"),
  ["+q = Nt.uaeq(a, b, x, y, ha, hb)", "+h3 = Arr.BP.lt.trans(Nat.add(x, y), Lk.Bd(e), Arr.C4.Nat.up(32n, 1n), Arr.BP.lt.trans(Nat.add(x, y), Arr.AR.P2(1n+e), Lk.Bd(e), h, Arr.AR.p2.lt(1n+e, 2n+e, Nt.le.refl(1n+e))), Lk.Bd.lt(e, h2))",
   ch("Nat", "U32.to_nat((a + b : U32))", "Arr.BP.U.add(a, b, Nt.lt.rw(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(x, y), Arr.C4.Nat.up(32n, 1n), q, h3))", "Nat.add(U32.to_nat(a), U32.to_nat(b))", "q", "Nat.add(x, y)")])
com("the copy with its parity given")
d("CPX", ["far: Bool", "w: Array<U32>", "+pos: U32", "+len: U32", "+dist: U32", "+of: U32"], CF, ["match far:", "  case True{}:", "    Ln.cp_head(Array.get(U32, w, (pos >> 1n : U32)), (pos >> 1n : U32), (pos - dist - of : U32), of, (of + len - 1 : U32))", "  case False{}:", "    Ln.near(U32.is_eq(dist, 1), w, pos, of, ((len + of + 1) >> 1n : U32), dist)"])
d("CPX.eq", ["far: Bool", "-w: Array<U32>", "+pos: U32", "+len: U32", "+dist: U32"], eqn("Ln.copy(far, w, pos, len, dist)", "CPX(far, w, pos, len, dist, U32.and(pos, 1))", CF), ["match far:", "  case True{}:", "    {==}", "  case False{}:", "    {==}"])
d("not1", ["D: Nat", "+dist: U32", "+hDd: " + eqn("U32.to_nat(dist)", "D", "Nat"), "+h0: " + tr(lt("0n", "D")), "+h: " + fa("U32.is_eq(dist, 1)")], fa(lt("D", "2n")), ["match D:", "  case 0n:", "    Nt.nolt0(" + fa(lt("0n", "2n")) + ", 0n, h0)", "  case 1n:", "    Nt.clash.ft(" + fa(lt("1n", "2n")) + ", " + ch("Bool", "False{}", sym("Bool","U32.is_eq(dist, 1)","False{}","h"), "U32.is_eq(dist, 1)", cong("U32","Bool","z => U32.is_eq(z, 1)","dist","1","Nt.uinj(dist, 1, hDd)"), "True{}") + ")", "  case 2n+(+p):", "    Nt.lt0(p)"])
CPAR = ["+T: " + BT, "+e: Nat", HE, H2, "+t: " + BT, "+os: " + L, "+pos: U32", "+len: U32", "+dist: U32", "+l: Nat", "+D: Nat", "+hP: " + eqn("U32.to_nat(pos)", lo, "Nat"), "+hL: " + eqn("U32.to_nat(len)", "1n+l", "Nat"), "+hDd: " + eqn("U32.to_nat(dist)", "D", "Nat"), "+h0: " + tr(lt("0n", "D")), "+hD: " + fa(lt(lo, "D")), "+hD1: " + tr(f"Bool.or({lt('D', lo)}, Bool.not(R.od({lo})))"), "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), HB]
CARG = "T, e, he, h2, t, os, pos, len, dist, l, D, hP, hL, hDd, h0, hD, hD1, hp, h, hb"
w = f"R.hf({lo})"
for odd in (0, 1):
    n_ = "1n+" + dbl(w) if odd else dbl(w); Nn = "1n+l" if odd else "l"; nl = f"R.hf({Nn})"
    k = f"Nat.sub({dbl(w)}, D)" if odd else f"Nat.sub({lo}, D)"
    pre = [f"+eq = R.half.ok2(pos, {lo}, hP)", f"+hl8 = Nt.ltB(8n+l, 8n+Nat.add(l, {lo}), {B2}, Nt.le.addr(8n+l, {lo}), hb)"]
    far_ = list(pre)
    if odd:
        pre2 = [f"+hDw = Nt.le.nlt(D, {dbl(w)}, Nt.le.rwb(D, Nt.prd({lo}), {dbl(w)}, {cong('Nat','Nat','z => Nt.prd(z)',lo,n_,'hn')}, lt.prd(D, {lo}, oddlt(D, {lo}, {w}, hn, hD1))))",
                f"+s1 = {ch('Nat','U32.to_nat((pos - dist : U32))', f'Rd.tk.cnt(pos, dist, {lo}, D, hP, hDd, hD)', f'Nat.sub({lo}, D)', cong('Nat','Nat','z => Nat.sub(z, D)',lo,n_,'hn'), f'Nat.sub({n_}, D)', f'Oc.sub.s1(D, {dbl(w)}, hDw)', '1n+' + k)}",
                f"+es = Lk.dec.ok((pos - dist : U32), {k}, s1)",
                f"+en = Lk.dec.ok((1 + len : U32), 1n+l, UADD(e, h2, 1, len, 1n, 1n+l, {{==}}, hL, Nt.lt.k(6n, 2n+l, {B2}, hl8)))"]
        dx, ex = "hDw, {==}", None
    else:
        pre2 = [f"+es = {ch('Nat','U32.to_nat((pos - dist - 0 : U32))', f'Rd.tk.cnt((pos - dist : U32), 0, {k}, 0n, Rd.tk.cnt(pos, dist, {lo}, D, hP, hDd, hD), {{==}}, Nt.lt0({k}))', f'Nat.sub({k}, 0n)', f'Lk.sub0({k})', k)}",
                f"+en = Lk.dec.ok((0 + len : U32), l, UADD(e, h2, 0, len, 0n, 1n+l, {{==}}, hL, Nt.lt.k(7n, 1n+l, {B2}, hl8)))"]
        dx = "hD, {==}"
    A_ = f"T, e, he, h2, t, os, {w}, D, l, {k}, (pos >> 1n : U32), (pos - dist - {odd} : U32)"
    x1 = f"CPX(True{{}}, {arr('t')}, pos, len, dist, {odd})"; x0 = f"CPX(False{{}}, {arr('t')}, pos, len, dist, {odd})"
    hn_ = "+hn: " + eqn(lo, n_, "Nat")
    d("CFAR" + "eo"[odd], CPAR + [hn_, "+h10: " + fa(lt("D", "10n"))], RS(x1, "Ob.cpy(1n+l, os, D)"), pre + pre2 + [f"FAR{'eo'[odd]}({A_}, ({odd} + len - 1 : U32), hp, h, eq, es, en, h10, hn, hb, {dx})"])
    ku = f"((len + {odd} + 1) >> 1n : U32)"
    sm = 2 + odd
    kus = [f"+ek1 = Lk.dec.ok({ku}, {nl}, R.half.ok2((len + {odd} + 1 : U32), {sm}n+l, {ch('Nat', f'U32.to_nat((len + {odd} + 1 : U32))', f'UADD(e, h2, (len + {odd} : U32), 1, {sm-1}n+l, 1n, lq, {{==}}, Nt.lt.rw(Nat.add({sm-1}n+l, 1n), {sm}n+l, {B2}, Nt.add.comm({sm-1}n+l, 1n), Nt.lt.k({8-sm}n, {sm}n+l, {B2}, hl8)))', f'Nat.add({sm-1}n+l, 1n)', f'Nt.add.comm({sm-1}n+l, 1n)', f'{sm}n+l')}))"]
    lq = f"+lq = {ch('Nat', f'U32.to_nat((len + {odd} : U32))', f'UADD(e, h2, len, {odd}, 1n+l, {odd}n, hL, {{==}}, Nt.lt.rw(Nat.add(1n+l, {odd}n), {sm-1}n+l, {B2}, Nt.add.comm(1n+l, {odd}n), Nt.lt.k({9-sm}n, {sm-1}n+l, {B2}, hl8)))', f'Nat.add(1n+l, {odd}n)', f'Nt.add.comm(1n+l, {odd}n)', f'{sm-1}n+l')}"
    d("CN2" + "eo"[odd], CPAR + [hn_, "+hd: " + fa(lt("D", "2n"))], RS(f"Ln.near(False{{}}, {arr('t')}, pos, {odd}, {ku}, dist)", "Ob.cpy(1n+l, os, D)"), pre + pre2 + [lq] + kus + [f"NEAR{'eo'[odd]}({A_}, ({ku} - 1 : U32), hp, h, eq, es, ek1, hd, hn, hb, {dx}{', h0' if odd else ''})"])
    R1 = [x for x in CPAR if x not in ("+D: Nat", "+dist: U32") and not x.startswith(("+hDd", "+h0", "+hD1", "+hD:"))]
    d("CN1" + "eo"[odd], R1 + ["+dist: U32", hn_, "+hD: " + fa(lt(lo, "1n"))], RS(f"Ln.near(True{{}}, {arr('t')}, pos, {odd}, {ku}, dist)", "Ob.cpy(1n+l, os, 1n)"),
      [pre[0], pre[1], lq] + kus + [f"RUN{'eo'[odd]}(T, e, he, h2, t, os, {w}, l, {LAST}, (pos >> 1n : U32), (pos - 1 : U32), {ku}, hp, h, eq, Rd.tk.cnt(pos, 1, {lo}, 1n, hP, {{==}}, hD), ek1, hn, hb, hD, {{==}})"])
d("lt.prd", ["+D: Nat", "n: Nat", "+h: " + tr(lt("D", "n"))], tr(lt("D", "1n+Nt.prd(n)")), ["match n:", "  case 0n:", "    Nt.nolt0(" + tr(lt("D", "1n+Nt.prd(0n)")) + ", D, h)", "  case 1n+(+m):", "    h"])
com("a distance up to the whole output, when its length is even, or short of it")
d("oddlt", ["+D: Nat", "+n: Nat", "+w: Nat", "+hn: " + eqn("n", "1n+Nat.double(w)", "Nat"), "+h: " + tr("Bool.or(Nat.is_lt(D, n), Bool.not(R.od(n)))")], tr(lt("D", "n")),
  ["+q : " + eqn("R.od(n)", "True{}", "Bool") + " = " + ch("Bool", "R.od(n)", cong("Nat", "Bool", "z => R.od(z)", "n", "1n+Nat.double(w)", "hn"), "R.od(1n+Nat.double(w))", "R.od.d1(w)", "True{}"),
   "orf(Nat.is_lt(D, n), R.od(n), q, h)"])
d("orf", ["a: Bool", "+b: Bool", "+hb: " + tr("b"), "+h: " + tr("Bool.or(a, Bool.not(b))")], eqn("a", "True{}", "Bool"),
  ["match a:", "  case True{}:", "    {==}", "  case False{}:", "    " + ch("Bool", "False{}", cong("Bool", "Bool", "z => Bool.not(z)", "True{}", "b", sym("Bool", "b", "True{}", "hb")), "Bool.not(b)", "h", "True{}")])
# these go before their first use
i_ = next(i for i, x in enumerate(out) if x.startswith("def CFARo")); odl = out[-4:]; del out[-4:]; out[i_:i_] = [odl[0], odl[1], odl[3], odl[2]]
def osub(o): return "1" if o else "0"
NR = lambda one, o: f"Ln.near({one}, {arr('t')}, pos, {o}, ((len + {o} + 1) >> 1n : U32), dist)"
d("CNEAR", ["one: Bool", "o: Bool"] + CPAR + ["+hn: " + eqn(lo, f"R.up(o, {dbl(w)})", "Nat"), "+ho: " + eqn("U32.is_eq(dist, 1)", "one", "Bool")], RS(NR("one", "R.ob(o)"), "Ob.cpy(1n+l, os, D)"),
  ["match one o:"] + [x for one in ("True{}", "False{}") for od_ in (0, 1) for x in ([f"  case {one} {'True{}' if od_ else 'False{}'}:"] +
     ([f"    +eD = {ch('Nat','1n',cong('U32','Nat','z => U32.to_nat(z)','1','dist',sym('U32','dist','1','Nt.ueq(dist, 1, ho)')),'U32.to_nat(dist)','hDd','D')}", f"    %eD : {RS(NR('True{}', osub(od_)), 'Ob.cpy(1n+l, os, _)')}",
       f"    CN1{'eo'[od_]}(T, e, he, h2, t, os, pos, len, l, hP, hL, hp, h, hb, dist, hn, Nt.le.nlt(1n, {lo}, Nt.le.trans(1n, D, {lo}, h0, Nt.ge.lt({lo}, D, hD))))"] if one == "True{}" else
      [f"    CN2{'eo'[od_]}({CARG}, hn, not1(D, dist, hDd, h0, ho))"]))])
d("CALL", ["far: Bool", "o: Bool"] + CPAR + ["+hn: " + eqn(lo, f"R.up(o, {dbl(w)})", "Nat"), "+hf: " + eqn("U32.is_ge(dist, 10)", "far", "Bool")], RS(f"CPX(far, {arr('t')}, pos, len, dist, R.ob(o))", "Ob.cpy(1n+l, os, D)"),
  ["match far:", "  case False{}:", f"    CNEAR(U32.is_eq(dist, 1), o, {CARG}, hn, {{==}})", "  case True{}:",
   f"    +h10 = {ch('Bool', lt('D','10n'), cong('Nat','Bool','z => Nat.is_lt(z, 10n)','D','U32.to_nat(dist)',sym('Nat','U32.to_nat(dist)','D','hDd')), lt('U32.to_nat(dist)','10n'), 'Nt.not.t(Nat.is_lt(U32.to_nat(dist), 10n), ' + ch('Bool','True{}',sym('Bool','U32.is_ge(dist, 10)','True{}','hf'),'U32.is_ge(dist, 10)','Nt.uge(dist, 10)','Bool.not(Nat.is_lt(U32.to_nat(dist), 10n))') + ')', 'False{}')}",
   f"    CFARp(o, {CARG}, hn, h10)"])
d("CFARp", ["o: Bool"] + CPAR + ["+hn: " + eqn(lo, f"R.up(o, {dbl(w)})", "Nat"), "+h10: " + fa(lt("D", "10n"))], RS(f"CPX(True{{}}, {arr('t')}, pos, len, dist, R.ob(o))", "Ob.cpy(1n+l, os, D)"),
  ["match o:", "  case True{}:", f"    CFARo({CARG}, hn, h10)", "  case False{}:", f"    CFARe({CARG}, hn, h10)"])
out[-2], out[-1] = out[-1], out[-2]
com("Exported: a copy on lanes is the copy of the bytes they stand for. A\ndistance may reach the first lane only from an even end: from an odd one\nthe words read start one lane earlier")
FG = "U32.is_ge(dist, 10)"
d("COPY", CPAR, RS(f"Ln.copy({FG}, {arr('t')}, pos, len, dist)", "Ob.cpy(1n+l, os, D)"),
  [f"RS.eq(T, e, Ln.copy({FG}, {arr('t')}, pos, len, dist), CPX({FG}, {arr('t')}, pos, len, dist, R.ob(R.od({lo}))), Ob.cpy(1n+l, os, D), " +
   ch(CF, f"Ln.copy({FG}, {arr('t')}, pos, len, dist)", f"CPX.eq({FG}, {arr('t')}, pos, len, dist)", f"CPX({FG}, {arr('t')}, pos, len, dist, U32.and(pos, 1))", cong("U32", CF, f"z => CPX({FG}, {arr('t')}, pos, len, dist, z)", "U32.and(pos, 1)", f"R.ob(R.od({lo}))", ch("U32", "U32.and(pos, 1)", "R.odd.ok(pos)", "R.ob(R.od(U32.to_nat(pos)))", cong("Nat","U32","z => R.ob(R.od(z))","U32.to_nat(pos)",lo,"hP"), f"R.ob(R.od({lo}))")), f"CPX({FG}, {arr('t')}, pos, len, dist, R.ob(R.od({lo})))") +
   f", CALL({FG}, R.od({lo}), {CARG}, dec2({lo}), {{==}}))"])

com("One lane put\n------------")
d("wordl", ["+T: " + BT, "+e: Nat", "+t: " + BT, "+os: " + L, "+w: Nat", "+v: U32", "+b: U32", "+hp: " + tr("Arr.AR.perf(e, t)"), "+hw: " + tr(lt("w", P2)), "+hn: " + eqn(lo, "Nat.double(w)", "Nat"), "+h: " + tr("R.rep(T, e, t, os)"), "+h0: " + eqn("R.look(T, U32.and(v, 65535))", "U32.and(b, 255)", "U32")],
  tr(f"R.rep(T, e, {put('t', 'w', 'v')}, Con{{b, os}})"),
  ["+hwd = " + ch("Nat", f"R.wd({lo})", cong("Nat","Nat","z => R.wd(z)",lo,"Nat.double(w)","hn"), "R.wd(Nat.double(w))", "R.hf.d1(w)", "w"),
   f"+l0 = " + ch("U32", f"R.lane(e, {put('t','w','v')}, {lo})", cong("Nat","U32",f"z => R.lane(e, {put('t','w','v')}, z)",lo,"Nat.double(w)","hn"), f"R.lane(e, {put('t','w','v')}, Nat.double(w))", f"R.lane.d0(e, {put('t','w','v')}, w)", f"U32.and({at('w', put('t','w','v'))}, 65535)", cong("U32","U32","z => U32.and(z, 65535)",at('w', put('t','w','v')),"v","Arr.AR.at.put.same(e, t, w, v, hp)"), "U32.and(v, 65535)"),
   f"R.rep.con(T, e, {put('t','w','v')}, b, os, " + ch("U32", f"R.look(T, R.lane(e, {put('t','w','v')}, {lo}))", cong("U32","U32","z => R.look(T, z)",f"R.lane(e, {put('t','w','v')}, {lo})","U32.and(v, 65535)","l0"), "R.look(T, U32.and(v, 65535))", "h0", "U32.and(b, 255)") + f", R.keep(T, e, t, os, w, v, hp, hw, " + ch("Bool", lt("w", f"R.wd({lo})"), cong("Nat","Bool","z => Nat.is_lt(w, z)",f"R.wd({lo})","w","hwd"), lt("w","w"), "Pk.lt.irrefl(w)", "False{}") + ", h))"])
com("a lane put on top of a word's low one")
olo = f"By.b4(By.byte0(o), By.byte1(o), {Z}, {Z})"
opw = f"U32.or(U32.and(o, {mlo}), U32.shln(v, U32.to_nat(16)))"; ojn = "By.b4(By.byte0(o), By.byte1(o), By.byte0(v), By.byte1(v))"
d("put1", ["+o: U32", "+v: U32"], eqn(opw, ojn, "U32"), [ch("U32", opw, cong("U32","U32",f"z => U32.or(z, U32.shln(v, U32.to_nat(16)))",f"U32.and(o, {mlo})",olo,ch("U32", f"U32.and(o, {mlo})", cong("U32","U32",f"z => U32.and(z, {mlo})","o",b4("o"),"By.split(o)"), f"U32.and({b4('o')}, {mlo})", f"Fo.mlo2({bs('o')})", olo)), f"U32.or({olo}, U32.shln(v, U32.to_nat(16)))",
   cong("U32","U32",f"z => U32.or({olo}, z)","U32.shln(v, U32.to_nat(16))",hv,ch("U32","U32.shln(v, 16n)",cong("U32","U32","z => U32.shln(z, 16n)","v",b4("v"),"By.split(v)"),f"U32.shln({b4('v')}, 16n)",f"By.shl16({bs('v')})",hv)), f"U32.or({olo}, {hv})", f"or.lohi(By.byte0(o), By.byte1(o), {Z}, {Z}, {Z}, {Z}, By.byte0(v), By.byte1(v))", ojn)])
lo_o = ch("U32", "U32.and(o, 65535)", cong("U32","U32","z => U32.and(z, 65535)","o",b4("o"),"By.split(o)"), f"U32.and({b4('o')}, 65535)", f"R.lo.b4({bs('o')})", olo)
d("put1.lo", ["+o: U32", "+v: U32"], eqn(f"U32.and({opw}, 65535)", "U32.and(o, 65535)", "U32"), [ch("U32", f"U32.and({opw}, 65535)", cong("U32","U32","z => U32.and(z, 65535)",opw,ojn,"put1(o, v)"), f"U32.and({ojn}, 65535)", "R.lo.b4(By.byte0(o), By.byte1(o), By.byte0(v), By.byte1(v))", olo, sym("U32","U32.and(o, 65535)",olo,lo_o), "U32.and(o, 65535)")])
d("put1.hi", ["+o: U32", "+v: U32"], eqn(f"U32.shrn({opw}, 16n)", "U32.and(v, 65535)", "U32"), [ch("U32", f"U32.shrn({opw}, 16n)", cong("U32","U32","z => U32.shrn(z, 16n)",opw,ojn,"put1(o, v)"), f"U32.shrn({ojn}, 16n)", "R.hi.b4(By.byte0(o), By.byte1(o), By.byte0(v), By.byte1(v))", lv, sym("U32","U32.and(v, 65535)",lv,lov), "U32.and(v, 65535)")])
PP = ["+T: " + BT, "+e: Nat", HE, H2, "+t: " + BT, "+os: " + L, "+pos: U32", "+v: U32", "+b: U32", "+hP: " + eqn("U32.to_nat(pos)", lo, "Nat"), "+hp: " + tr("Arr.AR.perf(e, t)"), "+h: " + tr("R.rep(T, e, t, os)"), "+hv: " + eqn("R.look(T, U32.and(v, 65535))", "U32.and(b, 255)", "U32"), "+hb: " + tr(lt(lo, B2))]
PA = "T, e, he, h2, t, os, pos, v, b, hP, hp, h, hv, hb"
Q = "U32.shrn(pos, 1n)"
pw = lambda s_: f"U32.or(U32.and({at(w)}, U32.sub(U32.shln(1, U32.to_nat({s_})), 1)), U32.shln(v, U32.to_nat({s_})))"
PG = lambda s_: f"F.Cf{{F.put_got(Array.get(U32, {arr('t')}, {Q}), {Q}, {s_}, v)}}"
def putcase(od_):
    W = pw(16) if od_ else "v"; sh_ = 16 if od_ else 0
    xs = [PG(sh_), cong(P, CF, f"r => F.Cf{{F.put_got(r, {Q}, {sh_}, v)}}", f"Array.get(U32, {arr('t')}, {Q})", f"({arr('t')}, {at(w)})", f"get0(e, he, h2, t, hp, {Q}, {w}, eq, hw)"), f"F.Cf{{Array.set(U32, {arr('t')}, {Q}, {pw(sh_)})}}"]
    if not od_:
        xs += [cong("U32", CF, f"z => F.Cf{{Array.set(U32, {arr('t')}, {Q}, z)}}", pw(0), "v", ch("U32", pw(0), cong("U32","U32","z => U32.or(z, v)",f"U32.and({at(w)}, {m0})","0",f"even.z({at(w)})"), "U32.or(0, v)", "By.or_comm(0, v)", "U32.or(v, 0)", "Fo.or0(v)", "v")), f"F.Cf{{Array.set(U32, {arr('t')}, {Q}, v)}}"]
    xs += [cong(A, CF, "z => F.Cf{z}", f"Array.set(U32, {arr('t')}, {Q}, {W})", arr(put("t", w, W)), f"set0(e, he, h2, t, hp, {Q}, {w}, eq, {W}, hw)"), f"F.Cf{{{arr(put('t', w, W))}}}"]
    rp = (f"ODDW(T, e, t, os, {w}, {W}, b, hp, hw, h, hn, put1.lo({at(w)}, v), {ch('U32', f'R.look(T, U32.shrn({W}, 16n))', cong('U32','U32','z => R.look(T, z)',f'U32.shrn({W}, 16n)','U32.and(v, 65535)',f'put1.hi({at(w)}, v)'), 'R.look(T, U32.and(v, 65535))', 'hv', 'U32.and(b, 255)')})" if od_ else f"wordl(T, e, t, os, {w}, v, b, hp, hw, hn, h, hv)")
    return [f"  case {'True{}' if od_ else 'False{}'}:", f"    RS.eq(T, e, {xs[0]}, {xs[-1]}, Con{{b, os}}, {ch(CF, *xs)}, RS.mk(T, e, {put('t', w, W)}, Con{{b, os}}, Arr.AR.perf.put(e, t, {w}, {W}, hp), {rp}))"]
d("PUT.o", ["o: Bool"] + PP + ["+hn: " + eqn(lo, f"R.up(o, {dbl(w)})", "Nat"), "+hw: " + tr(lt(w, P2)), "+eq: " + eqn(f"U32.to_nat({Q})", w, "Nat")], RS(PG("R.sh(o)"), "Con{b, os}"), ["match o:"] + putcase(1) + putcase(0))
com("Exported: a lane put is the byte it stands for")
d("PUT", PP, RS(f"F.Cf{{Ln.put({arr('t')}, pos, v)}}", "Con{b, os}"),
  [f"+hw = Nt.ltB(1n+{w}, R.hf(1n+{lo}), {P2}, {{==}}, hb)" if False else f"+hw = half.lt({lo}, {P2}, hb)",
   f"RS.eq(T, e, F.Cf{{Ln.put({arr('t')}, pos, v)}}, {PG(f'R.sh(R.od({lo}))')}, Con{{b, os}}, {cong('U32', CF, 'z => ' + PG('z'), 'U32.shln(U32.and(pos, 1), 4n)', f'R.sh(R.od({lo}))', f'R.shift.ok(pos, {lo}, hP)')}, PUT.o(R.od({lo}), {PA}, dec2({lo}), hw, R.half.ok2(pos, {lo}, hP)))"])
d("half.lt", ["n: Nat", "B: Nat", "+h: " + tr(lt("n", "Nat.double(B)"))], tr(lt("R.hf(n)", "B")), ["match n B:", "  case 0n 0n:", "    h", "  case 1n 0n:", "    h", "  case 2n+p 0n:", "    h", "  case 0n 1n+b:", "    {==}", "  case 1n 1n+b:", "    {==}", "  case 2n+p 1n+b:", "    half.lt(p, b, h)"])
out[-2], out[-1] = out[-1], out[-2]
open(sys.argv[1], "w").write("\n".join(out))
