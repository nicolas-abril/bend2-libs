# Generates fout.bend: python3 gen_fout.py > fout.bend (run from this
# directory)
from gen_lib import *
BT = "Arr.D.BT"
at = lambda t, k: f"Arr.AR.A.at(d, {t}, {k})"
put = lambda t, k, v: f"Arr.AR.A.put(d, {t}, {k}, {v})"
mput = lambda t, k, b: f"Pk.M.put(d, {t}, {k}, {b})"
pks = lambda t, n, F: f"pks(d, {F}, {t}, {n})"
T_ = lambda os: f"Pk.packr(d, {os})"
ln = lambda os: f"Pk.lenn({os})"
dd = lambda q: f"Ob.dd({q})"
P2 = "Arr.AR.P2(d)"; BD = "Lk.Bd(d)"
F0 = lambda a: eq(a, "False{}", "Bool")
m8 = lambda b: f"U32.and({b}, 255)"
PERF = lambda t: eq(f"Arr.AR.perf(d, {t})", "True{}", "Bool")
RNG = lambda n, F: eq(f"rng(d, {F}, {n})", "True{}", "Bool")
cT = lambda f, a, b, p: cong(BT, BT, f, a, b, p)
cb = lambda f, a, b, p: cong("Nat", "Bool", f, a, b, p)
o = []
w = o.append
w('''# The fast loop's window (fast.bend): the output os so far, and up to 15
# bytes G past its end that a copy left there. GA holds that array as
# packr(os) with G's bytes put after it; a word written at the end (WS)
# takes the garbage's place, so puts and copies give GA of the longer
# output, and wipe gives packr(os) back.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./outcopy.bend as Oc
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/bits.bend as Bits
import ../deflate.bend as D
import ../fast.bend as F
import ../../byte-words/words.bend as Words

# Trees
# -----

''')
E1 = "Arr.AR.P2(e)"; k2 = f"Nat.sub(k, {E1})"; j2 = f"Nat.sub(j, {E1})"; A2 = "Arr.AR.A.put"
w('''def pn.l(+e: Nat, +l: Arr.D.BT, +r: Arr.D.BT, +k: Nat, +x: U32, +h: {Nat.is_lt(k, Arr.AR.P2(e)) == True{} : Bool}) -> {Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x) == Arr.BTN{Arr.AR.A.put(e, l, k, x), r} : Arr.D.BT}:
  Equal.cong(Bool, Arr.D.BT, c => Bool.pick(Arr.D.BT, c, Arr.BTN{Arr.AR.A.put(e, l, k, x), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), x)}), Nat.is_lt(k, Arr.AR.P2(e)), True{}, h)

def pn.r(+e: Nat, +l: Arr.D.BT, +r: Arr.D.BT, +k: Nat, +x: U32, +h: {Nat.is_lt(k, Arr.AR.P2(e)) == False{} : Bool}) -> {Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x) == Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), x)} : Arr.D.BT}:
  Equal.cong(Bool, Arr.D.BT, c => Bool.pick(Arr.D.BT, c, Arr.BTN{Arr.AR.A.put(e, l, k, x), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), x)}), Nat.is_lt(k, Arr.AR.P2(e)), False{}, h)

''')
pk1 = "Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x)"; pj1 = "Arr.AR.A.put(1n+e, Arr.BTN{l, r}, j, y)"
def swap(a, b): return eq(f"{A2}(e, {A2}(e, {a}, {b[0]}, x), {b[1]}, y)", f"{A2}(e, {A2}(e, {a}, {b[1]}, y), {b[0]}, x)", BT)
H = lambda i, v: eq(f"Nat.is_lt({i}, {E1})", v, "Bool")
w(f'''def pc.k(ck: Bool, cj: Bool, +e: Nat, +l: {BT}, +r: {BT}, +k: Nat, +j: Nat, +x: U32, +y: U32, +hk: {H("k", "ck")}, +hj: {H("j", "cj")}, il: {H("k", "True{}")} -> {H("j", "True{}")} -> {swap("l", ("k", "j"))}, ir: {H("k", "False{}")} -> {H("j", "False{}")} -> {swap("r", (k2, j2))}) -> {eq(f"Arr.AR.A.put(1n+e, {pk1}, j, y)", f"Arr.AR.A.put(1n+e, {pj1}, k, x)", BT)}:
  match ck cj:
''')
for ck in (1, 0):
    for cj in (1, 0):
        s = lambda c, L, R, i, v: (f"{A2}(e, {L}, {i}, {v})", R) if c else (L, f"{A2}(e, {R}, Nat.sub({i}, {E1}), {v})")
        B = lambda p: f"Arr.BTN{{{p[0]}, {p[1]}}}"
        a1 = s(ck, "l", "r", "k", "x"); a2 = s(cj, *a1, "j", "y"); b1 = s(cj, "l", "r", "j", "y"); b2 = s(ck, *b1, "k", "x")
        f = lambda c, a, b, i, v, h: f"pn.{'l' if c else 'r'}(e, {a}, {b}, {i}, {v}, {h})"
        pu = lambda t, i, v: f"Arr.AR.A.put(1n+e, {t}, {i}, {v})"
        mid = "{==}" if ck != cj else (cT(f"z => Arr.BTN{{z, r}}", a2[0], b2[0], "il(hk, hj)") if ck else cT(f"z => Arr.BTN{{l, z}}", a2[1], b2[1], "ir(hk, hj)"))
        w(f'''    case {"True{}" if ck else "False{}"} {"True{}" if cj else "False{}"}:
      {chain(BT, pu(pk1, "j", "y"), (cT(f"z => {pu('z', 'j', 'y')}", pk1, B(a1), f(ck, "l", "r", "k", "x", "hk")), pu(B(a1), "j", "y")), (f(cj, *a1, "j", "y", "hj"), B(a2)), (mid, B(b2)), ("<" + f(ck, *b1, "k", "x", "hk"), pu(B(b1), "k", "x")), ("<" + cT(f"z => {pu('z', 'k', 'x')}", pj1, B(b1), f(cj, "l", "r", "j", "y", "hj")), pu(pj1, "k", "x")))}
''')
w('''
# two writes at different words, either way round
def pc(d: Nat, t: Arr.D.BT, +k: Nat, +j: Nat, +x: U32, +y: U32, +hk: {Nat.is_lt(k, Arr.AR.P2(d)) == True{} : Bool}, +hj: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +ne: {Nat.is_eq(j, k) == False{} : Bool}) -> {Arr.AR.A.put(d, Arr.AR.A.put(d, t, k, x), j, y) == Arr.AR.A.put(d, Arr.AR.A.put(d, t, j, y), k, x) : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{z}:
      +z1 = Arr.AR.lt1.k(k, hk)
      +z2 = Arr.AR.lt1.k(j, hj)
      Arr.C1.Bool.clash.tf({Arr.BTL{y} == Arr.BTL{x} : Arr.D.BT}, Equal.trans(Bool, True{}, Nat.is_eq(j, k), False{}, Equal.sym(Bool, Nat.is_eq(j, k), True{}, Equal.trans(Bool, Nat.is_eq(j, k), Nat.is_eq(0n, k), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, k), j, 0n, z2), Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), k, 0n, z1))), ne))
    case 0n Arr.BTN{l, r}:
      {==}
    case 1n+(+e) Arr.BTL{z}:
      {==}
    case 1n+(+e) Arr.BTN{+l, +r}:
      +B = Arr.AR.P2(e)
      pc.k(Nat.is_lt(k, B), Nat.is_lt(j, B), e, l, r, k, j, x, y, {==}, {==}, h1 => h2 => pc(e, l, k, j, x, y, h1, h2, ne), +n1 => +n2 => pc(e, r, Nat.sub(k, B), Nat.sub(j, B), x, y, Arr.BP.sub.lt2(k, B, hk, n1), Arr.BP.sub.lt2(j, B, hj, n2), Equal.trans(Bool, Nat.is_eq(Nat.sub(j, B), Nat.sub(k, B)), Nat.is_eq(j, k), False{}, Arr.AR.sub.eq(j, k, B, n2, n1), ne)))

def pz.k(c: Bool, +e: Nat, +l: Arr.D.BT, +r: Arr.D.BT, +k: Nat, +h: {Nat.is_lt(k, Arr.AR.P2(e)) == c : Bool}, +il: {Arr.AR.A.put(e, l, k, Arr.AR.A.at(e, l, k)) == l : Arr.D.BT}, +ir: {Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e)))) == r : Arr.D.BT}) -> {Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(1n+e, Arr.BTN{l, r}, k)) == Arr.BTN{l, r} : Arr.D.BT}:
  match c:
    case True{}:
      +e1 = Equal.cong(Bool, U32, c => Bool.pick(U32, c, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e)))), Nat.is_lt(k, Arr.AR.P2(e)), True{}, h)
      Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(1n+e, Arr.BTN{l, r}, k)), Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(e, l, k)), Arr.BTN{l, r}, Equal.cong(U32, Arr.D.BT, v => Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, v), Arr.AR.A.at(1n+e, Arr.BTN{l, r}, k), Arr.AR.A.at(e, l, k), e1),
        Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(e, l, k)), Arr.BTN{Arr.AR.A.put(e, l, k, Arr.AR.A.at(e, l, k)), r}, Arr.BTN{l, r}, pn.l(e, l, r, k, Arr.AR.A.at(e, l, k), h), Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, r}, Arr.AR.A.put(e, l, k, Arr.AR.A.at(e, l, k)), l, il)))
    case False{}:
      +k2 = Nat.sub(k, Arr.AR.P2(e))
      +e1 = Equal.cong(Bool, U32, c => Bool.pick(U32, c, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, k2)), Nat.is_lt(k, Arr.AR.P2(e)), False{}, h)
      Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(1n+e, Arr.BTN{l, r}, k)), Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(e, r, k2)), Arr.BTN{l, r}, Equal.cong(U32, Arr.D.BT, v => Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, v), Arr.AR.A.at(1n+e, Arr.BTN{l, r}, k), Arr.AR.A.at(e, r, k2), e1),
        Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, Arr.AR.A.at(e, r, k2)), Arr.BTN{l, Arr.AR.A.put(e, r, k2, Arr.AR.A.at(e, r, k2))}, Arr.BTN{l, r}, pn.r(e, l, r, k, Arr.AR.A.at(e, r, k2), h), Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, Arr.AR.A.put(e, r, k2, Arr.AR.A.at(e, r, k2)), r, ir)))

# writing what is there
def pz(d: Nat, t: Arr.D.BT, +k: Nat) -> {Arr.AR.A.put(d, t, k, Arr.AR.A.at(d, t, k)) == t : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{z}:
      {==}
    case 0n Arr.BTN{l, r}:
      {==}
    case 1n+(+e) Arr.BTL{z}:
      {==}
    case 1n+(+e) Arr.BTN{+l, +r}:
      pz.k(Nat.is_lt(k, Arr.AR.P2(e)), e, l, r, k, {==}, pz(e, l, k), pz(e, r, Nat.sub(k, Arr.AR.P2(e))))

# Bytes after the end
# -------------------

# F's bytes put from position n on
def pks(+d: Nat, G: List<&2, U32>, +t: Arr.D.BT, +n: Nat) -> Arr.D.BT:
  match G:
    case Nil{}:
      t
    case Con{+b, +r}:
      pks(d, r, Pk.M.put(d, t, n, U32.and(b, 255)), 1n+n)

# all of them in the window
def rng(+d: Nat, G: List<&2, U32>, +n: Nat) -> Bool:
  match G:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      Bool.and(Nat.is_lt(n, Lk.Bd(d)), rng(d, r, 1n+n))

def drop(n: Nat, G: List<&2, U32>) -> List<&2, U32>:
  match n G:
    case 0n G:
      G
    case 1n+p Nil{}:
      []
    case 1n+p Con{b, r}:
      drop(p, r)

def drop.nil(n: Nat) -> {drop(n, []) == [] : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# q's word ends before n
def q4.gt(+q: Nat, +n: Nat, +h: {Nat.is_lt(3n+Ob.dd(q), n) == True{} : Bool}) -> {Nat.is_lt(q, Pk.q4(n)) == True{} : Bool}:
  match q n:
    case 0n 0n:
      Nt.nolt0({Nat.is_lt(0n, 0n) == True{} : Bool}, 3n, h)
    case 0n 1n:
      Nt.nolt0({Nat.is_lt(0n, 0n) == True{} : Bool}, 2n, h)
    case 0n 2n:
      Nt.nolt0({Nat.is_lt(0n, 0n) == True{} : Bool}, 1n, h)
    case 0n 3n:
      Nt.nolt0({Nat.is_lt(0n, 0n) == True{} : Bool}, 0n, h)
    case 0n 4n+(+m):
      {==}
    case 1n+(+p) 0n:
      Nt.nolt0({Nat.is_lt(1n+p, 0n) == True{} : Bool}, 7n+Ob.dd(p), h)
    case 1n+(+p) 1n:
      Nt.nolt0({Nat.is_lt(1n+p, 0n) == True{} : Bool}, 6n+Ob.dd(p), h)
    case 1n+(+p) 2n:
      Nt.nolt0({Nat.is_lt(1n+p, 0n) == True{} : Bool}, 5n+Ob.dd(p), h)
    case 1n+(+p) 3n:
      Nt.nolt0({Nat.is_lt(1n+p, 0n) == True{} : Bool}, 4n+Ob.dd(p), h)
    case 1n+(+p) 4n+(+m):
      q4.gt(p, m, h)

''')
w(f'''# a write below the end and the bytes after it, either way round
def pks.put(+d: Nat, G: {LU}, +t: {BT}, +n: Nat, +q: Nat, +y: U32, +hq: {lt("q", P2)}, +hn: {lt("3n+Ob.dd(q)", "n")}, +hr: {RNG("n", "G")}) -> {eq(put(pks("t", "n", "G"), "q", "y"), pks(put("t", "q", "y"), "n", "G"), BT)}:
  match G:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +hk = Pk.q4.lt(n, {P2}, Arr.BP.and.l(Nat.is_lt(n, {BD}), rng(d, r, 1n+n), hr))
      +B = {m8("b")}
      +g = q4.gt(q, n, hn)
      +S = U32.shln(B, U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n)))
      +V = U32.or({at("t", "Pk.q4(n)")}, S)
      +ee = Equal.trans({BT}, {put(put("t", "Pk.q4(n)", "V"), "q", "y")}, {put(put("t", "q", "y"), "Pk.q4(n)", "V")}, {mput(put("t", "q", "y"), "n", "B")}, pc(d, t, Pk.q4(n), q, V, y, hk, hq, Lk.lt.ne(q, Pk.q4(n), g)), Equal.cong(U32, {BT}, z => {put(put("t", "q", "y"), "Pk.q4(n)", "U32.or(z, S)")}, {at("t", "Pk.q4(n)")}, {at(put("t", "q", "y"), "Pk.q4(n)")}, Equal.sym(U32, {at(put("t", "q", "y"), "Pk.q4(n)")}, {at("t", "Pk.q4(n)")}, atp(d, t, q, Pk.q4(n), y, hq, hk, Lk.lt.ne(q, Pk.q4(n), g)))))
      {tr(BT, put(pks(mput("t", "n", "B"), "1n+n", "r"), "q", "y"), pks(put(mput("t", "n", "B"), "q", "y"), "1n+n", "r"), pks(mput(put("t", "q", "y"), "n", "B"), "1n+n", "r"), f"pks.put(d, r, {mput('t', 'n', 'B')}, 1n+n, q, y, hq, Nt.lt.succ(3n+Ob.dd(q), n, hn), Arr.BP.and.r(Nat.is_lt(n, {BD}), rng(d, r, 1n+n), hr))", cT(f"z => {pks('z', '1n+n', 'r')}", put(mput("t", "n", "B"), "q", "y"), mput(put("t", "q", "y"), "n", "B"), "ee"))}

# the words below the end read as they did
def pks.at(+d: Nat, G: {LU}, +t: {BT}, +n: Nat, +q: Nat, +hq: {lt("q", P2)}, +hn: {lt("3n+Ob.dd(q)", "n")}, +hr: {RNG("n", "G")}) -> {eq(at(pks("t", "n", "G"), "q"), at("t", "q"), "U32")}:
  match G:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +hk = Pk.q4.lt(n, {P2}, Arr.BP.and.l(Nat.is_lt(n, {BD}), rng(d, r, 1n+n), hr))
      +B = {m8("b")}
      +V = U32.or({at("t", "Pk.q4(n)")}, U32.shln(B, U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n))))
      {tr("U32", at(pks(mput("t", "n", "B"), "1n+n", "r"), "q"), at(mput("t", "n", "B"), "q"), at("t", "q"), f"pks.at(d, r, {mput('t', 'n', 'B')}, 1n+n, q, hq, Nt.lt.succ(3n+Ob.dd(q), n, hn), Arr.BP.and.r(Nat.is_lt(n, {BD}), rng(d, r, 1n+n), hr))", "atp(d, t, Pk.q4(n), q, V, hk, hq, ne.sym(q, Pk.q4(n), Lk.lt.ne(q, Pk.q4(n), q4.gt(q, n, hn))))")}

def pks.perf(+d: Nat, G: {LU}, +t: {BT}, +n: Nat, +h: {PERF("t")}) -> {PERF(pks("t", "n", "G"))}:
  match G:
    case Nil{{}}:
      h
    case Con{{+b, +r}}:
      pks.perf(d, r, {mput("t", "n", m8("b"))}, 1n+n, Arr.AR.perf.put(d, t, Pk.q4(n), U32.or({at("t", "Pk.q4(n)")}, U32.shln({m8("b")}, U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n)))), h))

''')
s = o.pop()
s = s.replace("atp(d, t, q, Pk.q4(n), y, hq, hk, Lk.lt.ne(q, Pk.q4(n), g))", "Arr.AR.at.put.other(d, t, q, Pk.q4(n), y, hp, hq, hk, ne.sym(q, Pk.q4(n), Lk.lt.ne(q, Pk.q4(n), g)))")
s = s.replace("atp(d, t, Pk.q4(n), q, V, hk, hq, ne.sym(q, Pk.q4(n), Lk.lt.ne(q, Pk.q4(n), q4.gt(q, n, hn))))", "Arr.AR.at.put.other(d, t, Pk.q4(n), q, V, hp, hk, hq, Lk.lt.ne(q, Pk.q4(n), q4.gt(q, n, hn)))")
s = s.replace(", +hr: {rng(d, G, n)", f", +hp: {PERF('t')}, +hr: {{rng(d, G, n)")
pp = f"Arr.AR.perf.put(d, t, Pk.q4(n), U32.or({at('t', 'Pk.q4(n)')}, U32.shln({m8('b')}, U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n)))), hp)"
s = s.replace("Nt.lt.succ(3n+Ob.dd(q), n, hn), Arr", f"Nt.lt.succ(3n+Ob.dd(q), n, hn), {pp}, Arr")
w(f'''def ne.sym(+a: Nat, +b: Nat, h: {F0("Nat.is_eq(a, b)")}) -> {F0("Nat.is_eq(b, a)")}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      {{==}}
    case 1n+(+p) 0n:
      {{==}}
    case 1n+(+p) 1n+(+q):
      ne.sym(p, q, h)

''')
w(s)
import os
if os.path.exists("gen_fout2.py"): exec(open("gen_fout2.py").read())
print("".join(o), end="")
