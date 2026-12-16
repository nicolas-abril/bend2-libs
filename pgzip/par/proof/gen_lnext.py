# Writes lnext.bend: resw.bend's next, and chain.bend's marker lanes.
# Run from its directory: python3 gen_lnext.py OUT
import sys

T = "True{} : Bool"
OUT = []


def w(s):
    OUT.append(s.strip("\n") + "\n")


def lt(a, b):
    return f"{{Nat.is_lt({a}, {b}) == {T}}}"


def chain(ty, terms, proofs):
    if len(proofs) == 1:
        return proofs[0]
    return f"Equal.trans({ty}, {terms[0]}, {terms[1]}, {terms[-1]}, {proofs[0]},\n    {chain(ty, terms[1:], proofs[1:])})"


def cong(ta, tb, fn, a, b, p):
    return f"Equal.cong({ta}, {tb}, {fn}, {a}, {b}, {p})"


A = lambda t: f"Arr.AR.toArr({t})"
P16 = "Arr.AR.P2(16n)"
W_ = "+W: List<&2, U32>"
put = lambda t, k, v: f"Arr.AR.A.put(16n, {t}, {k}, {v})"
at = lambda t, k: f"Arr.AR.A.at(16n, {t}, {k})"
EP = f"+P: Nat, +hP: {{{P16} == P : Nat}}"
PT = "Array<U32> & U32"
NT = "Rw.Nt"

w(f"""# The table after a region (resw.bend's next): its window entries are the
# last 32 KiB of what the region's lanes stand for, looked up in the table
# before it (NEXT). And the lanes a region starts from (chain.bend's mk_arr):
# the markers 256 + k stand for the window through any table for it (MARKS).
# Written by gen_lnext.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/fsym.bend as Fs
import ../../../deflate/proof/hb3.bend as Hb3
import ../../../deflate/proof/lzt.bend as Lzt
import ../lane.bend as Ln
import ../resw.bend as Rw
import ../mark.bend as Mk
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lloop.bend as Ll
import ./lres.bend as Rs
import ./ltab.bend as Tb

# the first bytes of a longer list are the shorter's, from its end on
def Sp.app(A: List<&2, U32>, +B: List<&2, U32>, +j: Nat, +hj: {lt('j', 'Pk.lenn(A)')}) -> {{Pk.Sp(Lk.lapp(A, B), Nat.add(Pk.lenn(B), j)) == Pk.Sp(A, j) : U32}}:
  match A:
    case Nil{{}}:
      Nt.nolt0({{Pk.Sp(B, Nat.add(Pk.lenn(B), j)) == 0 : U32}}, j, hj)
    case Con{{+b, +t}}:
      +n = Nat.add(Pk.lenn(B), j)
      +e1 = Equal.trans(Bool, Nat.is_eq(n, Pk.lenn(Lk.lapp(t, B))), Nat.is_eq(n, Nat.add(Pk.lenn(B), Pk.lenn(t))), Nat.is_eq(j, Pk.lenn(t)),
        {cong('Nat', 'Bool', 'z => Nat.is_eq(n, z)', 'Pk.lenn(Lk.lapp(t, B))', 'Nat.add(Pk.lenn(B), Pk.lenn(t))', 'Equal.trans(Nat, Pk.lenn(Lk.lapp(t, B)), Nat.add(Pk.lenn(t), Pk.lenn(B)), Nat.add(Pk.lenn(B), Pk.lenn(t)), Hb3.lenn.lapp(t, B), Nt.add.comm(Pk.lenn(t), Pk.lenn(B)))')},
        Arr.AR.eq.sh(Pk.lenn(B), j, Pk.lenn(t)))
      %Equal.sym(Bool, Nat.is_eq(n, Pk.lenn(Lk.lapp(t, B))), Nat.is_eq(j, Pk.lenn(t)), e1) : {{Bool.pick(U32, _, U32.and(b, 255), Pk.Sp(Lk.lapp(t, B), n)) == Pk.Sp(Con{{b, t}}, j) : U32}}
      Sp.pick(Nat.is_eq(j, Pk.lenn(t)), U32.and(b, 255), Pk.Sp(Lk.lapp(t, B), n), Pk.Sp(t, j), j, Pk.lenn(t), {{==}}, hj, hh => Sp.app(t, B, j, hh))

# The next table
# --------------

def nput(+n: Arr.D.BT, +j: Nat, +a: U32, +b: U32) -> Arr.D.BT:
  {put(put('n', '256n+j', 'a'), '257n+j', 'b')}

# what the loop leaves
def NR({W_}, -o: Array<U32>, -t: Array<U32>, +j: Nat, -r: {NT}) -> Data:
  Sigma<&2, &2, Arr.D.BT, n => +Sigma<{{r == Rw.Nt{{o, t, {A('n')}}} : {NT}}}, _ => {{Tb.GT(n, 256n, W, j) == {T}}}>>

def NR.tr({W_}, -o: Array<U32>, -t: Array<U32>, +j: Nat, -r: {NT}, -r2: {NT}, +er: {{r == r2 : {NT}}}, s: NR(W, o, t, j, r2)) -> NR(W, o, t, j, r):
  match s:
    case (+n, +p):
      match p:
        case (+q, +h):
          (n, (Equal.trans({NT}, r, r2, Rw.Nt{{o, t, {A('n')}}}, er, q), h))

def NR.at({W_}, +n: Arr.D.BT, +i: Nat, +m: Nat, +hn: {{i == m : Nat}}, +h: {{Tb.GT(n, 256n, W, Nat.double(i)) == {T}}}) -> {{Tb.GT(n, 256n, W, Nat.double(m)) == {T}}}:
  %hn : {{Tb.GT(n, 256n, W, Nat.double(_)) == {T}}}
  h
""")
OUT.insert(1, f"""def Sp.pick(q: Bool, +x: U32, +y: U32, +z: U32, +j: Nat, +k: Nat, +hq: {{Nat.is_eq(j, k) == q : Bool}}, +hj: {lt('j', '1n+k')}, ih: {lt('j', 'k')} -> {{y == z : U32}}) -> {{Bool.pick(U32, q, x, y) == Bool.pick(U32, q, x, z) : U32}}:
  match q:
    case True{{}}:
      {{==}}
    case False{{}}:
      ih(Tb.lt.of(j, k, hj, hq))
""")
PR = "R.pr(e, o, k)"
LO = f"U32.and({PR}, 65535)"
HI = f"U32.shrn({PR}, 16n)"
LL = [f"R.look(T, {LO})", f"R.look(T, {HI})"]
N2 = f"nput(n, j, {LL[0]}, {LL[1]})"
CX = f"+T: Arr.D.BT, +hT: {{Arr.AR.perf(16n, T) == {T}}}, +e: Nat, +h2: {lt('2n+e', '32n')}, +o: Arr.D.BT, +ho: {{Arr.AR.perf(e, o) == {T}}}"
t0 = f"Rw.nt_0(Ln.two({A('o')}, s), {A('T')}, {A('n')}, i)"
t1 = f"Rw.nt_0(({A('o')}, {PR}), {A('T')}, {A('n')}, i)"
t2 = f"Rw.nt_1(({A('T')}, {LL[0]}), {A('o')}, {A('n')}, i, {PR})"
t3 = f"Rw.nt_1(({A('T')}, {LL[0]}), {A('o')}, {A('n')}, i, {PR})"
g2 = lambda z: f"Rw.nt_2({z}, {A('o')}, Array.set(U32, {A('n')}, i, {LL[0]}), i)"
t4 = g2(f"({A('T')}, {LL[1]})")
fin = lambda z: f"Rw.Nt{{{A('o')}, {A('T')}, {z}}}"
n1 = put("n", "256n+j", LL[0])
s5 = fin(f"Array.set(U32, {A(n1)}, (i + 1 : U32), {LL[1]})")
w(f"""def NSTEP({EP}, {CX}, +n: Arr.D.BT, +hn: {{Arr.AR.perf(16n, n) == {T}}}, +s: U32, +k: Nat, +hs: {{U32.to_nat(s) == k : Nat}}, +hk: {lt('1n+R.hf(k)', 'Arr.AR.P2(e)')}, +i: U32, +j: Nat, +hi: {{U32.to_nat(i) == 256n+j : Nat}}, +hj: {lt('257n+j', 'P')}) -> {{{t0} == {fin(A(N2))} : {NT}}}:
  +he = Rs.lttr(e, 2n+e, 32n, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)), h2)
  +hj0 = Tb.prd0(j, P, hj)
  {chain(NT, [t0, t1, t2, t4, s5, fin(A(N2))], [
    cong(PT, NT, f"z => Rw.nt_0(z, {A('T')}, {A('n')}, i)", f"Ln.two({A('o')}, s)", f"({A('o')}, {PR})", "Lc.TWO(e, he, h2, o, ho, s, k, hs, hk)"),
    cong(PT, NT, f"z => Rw.nt_1(z, {A('o')}, {A('n')}, i, {PR})", f"Array.get(U32, {A('T')}, {LO})", f"({A('T')}, {LL[0]})", f"Rs.TG(T, hT, {LO}, Rs.and16({PR}))"),
    cong(PT, NT, "z => " + g2("z"), f"Array.get(U32, {A('T')}, {HI})", f"({A('T')}, {LL[1]})", f"Rs.TG(T, hT, {HI}, Lzt.shr16({PR}))"),
    cong("Array<U32>", NT, "z => " + fin(f"Array.set(U32, z, (i + 1 : U32), {LL[1]})"), f"Array.set(U32, {A('n')}, i, {LL[0]})", A(n1), f"Tb.SETE(P, hP, n, hn, i, 256n+j, hi, hj0, {LL[0]})"),
    cong("Array<U32>", NT, "z => " + fin("z"), f"Array.set(U32, {A(n1)}, (i + 1 : U32), {LL[1]})", A(N2), f"Tb.SETE(P, hP, {n1}, Arr.AR.perf.put(16n, n, 256n+j, {LL[0]}, hn), (i + 1 : U32), 257n+j, Tb.ua1(16n, {{==}}, i, j, hi, Tb.ltw(257n+j, {P16}, P, hP, hj)), hj, {LL[1]})")])}
""")
OS = "Lk.lapp(W, old)"
K = "Nat.add(Pk.lenn(old), j)"
w(f"""# lane k of the region is byte j of its last 32 KiB
def nval(+T: Arr.D.BT, +e: Nat, +o: Arr.D.BT, {W_}, +old: List<&2, U32>, +hr: {{R.rep(T, e, o, {OS}) == {T}}}, +j: Nat, +hj: {lt('j', 'Pk.lenn(W)')}, +k: Nat, +hk: {{k == {K} : Nat}}, +x: U32, +hx: {{x == R.lane(e, o, k) : U32}}) -> {{R.look(T, x) == Pk.Sp(W, j) : U32}}:
  %Equal.sym(U32, x, R.lane(e, o, k), hx) : {{R.look(T, _) == Pk.Sp(W, j) : U32}}
  %Equal.sym(Nat, k, {K}, hk) : {{R.look(T, R.lane(e, o, _)) == Pk.Sp(W, j) : U32}}
  Equal.trans(U32, R.look(T, R.lane(e, o, {K})), Pk.Sp({OS}, {K}), Pk.Sp(W, j), R.rep.at(T, e, o, {OS}, hr, {K}, in.app(W, old, j, hj)), Sp.app(W, old, j, hj))

# both entries of a step
def NGT({EP}, +T: Arr.D.BT, +e: Nat, +o: Arr.D.BT, {W_}, +old: List<&2, U32>, +hr: {{R.rep(T, e, o, {OS}) == {T}}}, +n: Arr.D.BT, +j: Nat, +hjW: {lt('1n+j', 'Pk.lenn(W)')}, +hj: {lt('257n+j', 'P')}, +k: Nat, +hk: {{k == {K} : Nat}}, +h: {{Tb.GT(n, 256n, W, j) == {T}}}) -> {{Tb.GT({N2}, 256n, W, 2n+j) == {T}}}:
  +g1 = Tb.GSETP(P, hP, 256n, W, n, j, {LL[0]}, Tb.prd0(j, P, hj), {{==}}, Pk.lt.pred(j, Pk.lenn(W), hjW), nval(T, e, o, W, old, hr, j, Pk.lt.pred(j, Pk.lenn(W), hjW), k, hk, {LO}, R.pr.lo(e, o, k)), h)
  Tb.GSETP(P, hP, 256n, W, {n1}, 1n+j, {LL[1]}, hj, {{==}}, hjW, nval(T, e, o, W, old, hr, 1n+j, hjW, 1n+k, Equal.trans(Nat, 1n+k, 1n+{K}, Nat.add(Pk.lenn(old), 1n+j), Equal.cong(Nat, Nat, z => 1n+z, k, {K}, hk), Equal.sym(Nat, Nat.add(Pk.lenn(old), 1n+j), 1n+{K}, Fo.addc1(Pk.lenn(old), j))), {HI}, R.pr.hi(e, o, k)), g1)

def NLOOP(N: Nat, {EP}, {CX}, {W_}, +old: List<&2, U32>, +hr: {{R.rep(T, e, o, {OS}) == {T}}}, +hb: {lt(f'3n+Pk.lenn({OS})', 'Nat.double(Arr.AR.P2(e))')}, +m: Nat, +hm: {{Nat.double(m) == Pk.lenn(W) : Nat}}, +hq: {lt('256n+Nat.double(m)', '1n+P')}, +n: Arr.D.BT, +s: U32, +i: U32, +q: Nat, +hs: {{U32.to_nat(s) == Nat.add(Pk.lenn(old), Nat.double(q)) : Nat}}, +hi: {{U32.to_nat(i) == 256n+Nat.double(q) : Nat}}, +hn: {{Nat.add(N, q) == m : Nat}}, +h: {{Tb.GT(n, 256n, W, Nat.double(q)) == {T}}}) -> NR(W, {A('o')}, {A('T')}, Nat.double(m), Rw.nt_loop(N, {fin(A('n'))}, s, i)):
  match N:
    case 0n:
      (n, ({{==}}, NR.at(W, n, q, m, hn, h)))
    case 1n+(+N1):
      +j = Nat.double(q)
      +k = Nat.add(Pk.lenn(old), j)
      +dq = dm(N1, q, m, hn)
      +hjW = Nt.lt.le2(1n+j, Nat.double(m), Pk.lenn(W), dq, Tb.le.eq(Nat.double(m), Pk.lenn(W), hm))
      +hj = Nt.lt.le2(257n+j, 256n+Nat.double(m), P, dq, hq)
      +hkb = k2b(W, old, j, hjW, Nat.double(Arr.AR.P2(e)), hb)
      +hkh = Rs.hf.lt(2n+k, Arr.AR.P2(e), kb2(k, Nat.double(Arr.AR.P2(e)), hkb))
      +n2 = {N2}
      NR.tr(W, {A('o')}, {A('T')}, Nat.double(m), Rw.nt_loop(N1, {t0}, (s + 2 : U32), (i + 2 : U32)), Rw.nt_loop(N1, {fin(A('n2'))}, (s + 2 : U32), (i + 2 : U32)),
        Equal.cong({NT}, {NT}, z => Rw.nt_loop(N1, z, (s + 2 : U32), (i + 2 : U32)), {t0}, {fin(A('n2'))}, NSTEP(P, hP, T, hT, e, h2, o, ho, n, Tb.gt.p(n, 256n, W, j, h), s, k, hs, hkh, i, j, hi, hj)),
        NLOOP(N1, P, hP, T, hT, e, h2, o, ho, W, old, hr, hb, m, hm, hq, n2, (s + 2 : U32), (i + 2 : U32), 1n+q,
          Equal.trans(Nat, U32.to_nat((s + 2 : U32)), 2n+k, Nat.add(Pk.lenn(old), 2n+j), Fo.UA2(e, h2, s, k, hs, Ll.BW(e, 2n+k, kb2(k, Nat.double(Arr.AR.P2(e)), hkb))), Equal.sym(Nat, Nat.add(Pk.lenn(old), 2n+j), 2n+k, add2(Pk.lenn(old), j))),
          ui2(16n, {{==}}, i, j, hi, Tb.lew(258n+j, {P16}, P, hP, Nt.le.trans(258n+j, 256n+Nat.double(m), P, dq, hq))),
          Equal.trans(Nat, Nat.add(N1, 1n+q), 1n+Nat.add(N1, q), m, Fo.addc1(N1, q), hn), NGT(P, hP, T, e, o, W, old, hr, n, j, hjW, hj, k, {{==}}, h)))
""")
aux = f"""def in.app({W_}, +old: List<&2, U32>, +j: Nat, +hj: {lt('j', 'Pk.lenn(W)')}) -> {lt(K, f'Pk.lenn({OS})')}:
  %Equal.sym(Nat, Pk.lenn({OS}), Nat.add(Pk.lenn(old), Pk.lenn(W)), Equal.trans(Nat, Pk.lenn({OS}), Nat.add(Pk.lenn(W), Pk.lenn(old)), Nat.add(Pk.lenn(old), Pk.lenn(W)), Hb3.lenn.lapp(W, old), Nt.add.comm(Pk.lenn(W), Pk.lenn(old)))) : {lt(K, '_')}
  add.lt(Pk.lenn(old), j, Pk.lenn(W), hj)

def add2(a: Nat, +b: Nat) -> {{Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 2n+b), 2n+Nat.add(p, b), add2(p, b))

def dm(+k: Nat, +i: Nat, +m: Nat, +hn: {{Nat.add(1n+k, i) == m : Nat}}) -> {lt('1n+Nat.double(i)', 'Nat.double(m)')}:
  Rs.HJ(k, i, m, hn)

# lane j + 1 of the last 32 KiB is inside, so 3 + k is
def k2b({W_}, +old: List<&2, U32>, +j: Nat, +hj: {lt('1n+j', 'Pk.lenn(W)')}, +B: Nat, +hb: {lt(f'3n+Pk.lenn({OS})', 'B')}) -> {lt(f'4n+{K}', 'B')}:
  Nt.ltB(4n+{K}, 3n+Pk.lenn({OS}), B, Nt.lt.le1(1n+{K}, Pk.lenn({OS}), Nt.lt.rw(1n+{K}, Nat.add(Pk.lenn(old), 1n+j), Pk.lenn({OS}), Equal.sym(Nat, Nat.add(Pk.lenn(old), 1n+j), 1n+{K}, Fo.addc1(Pk.lenn(old), j)), in.app(W, old, 1n+j, hj))), hb)

def kb2(+k: Nat, +B: Nat, +h: {lt('4n+k', 'B')}) -> {lt('2n+k', 'B')}:
  Pk.lt.pred(2n+k, B, Pk.lt.pred(3n+k, B, h))

def ui2(+e: Nat, +h2: {lt('2n+e', '32n')}, +x: U32, +j: Nat, +hx: {{U32.to_nat(x) == 256n+j : Nat}}, +h: {lt('258n+j', '1n+Arr.AR.P2(e)')}) -> {{U32.to_nat((x + 2 : U32)) == 258n+j : Nat}}:
  Fo.UA2(e, h2, x, 256n+j, hx, Tb.le.bd(e, 258n+j, h))
"""
aux = f"""def add.lt(a: Nat, +j: Nat, +b: Nat, +h: {lt('j', 'b')}) -> {lt('Nat.add(a, j)', 'Nat.add(a, b)')}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      add.lt(p, j, b, h)

""" + aux
k = next(i for i, s in enumerate(OUT) if s.startswith("# The next table") or "# The next table" in s)
i0 = next(i for i, s in enumerate(OUT) if s.startswith("def NSTEP"))
OUT.insert(i0, aux)

# export
w(f"""# the arrays next gives back
def NX({W_}, -o: Array<U32>, -t: Array<U32>, -r: {NT}) -> Data:
  Sigma<&2, &2, Arr.D.BT, n => +Sigma<{{r == Rw.Nt{{o, t, {A('n')}}} : {NT}}}, _ => {{Tb.TW(n, W) == {T}}}>>

def NX.of({W_}, -o: Array<U32>, -t: Array<U32>, +j: Nat, +hj: {{j == Pk.lenn(W) : Nat}}, -r: {NT}, s: NR(W, o, t, j, r)) -> NX(W, o, t, r):
  match s:
    case (+n, +p):
      match p:
        case (+q, +h):
          (n, (q, Tb.AT.w(n, W, j, hj, h)))

def NEXTc(+c: Nat, {EP}, +T: Arr.D.BT, {W_}, +W0: List<&2, U32>, +hT: {{Tb.TW(T, W0) == {T}}}, +e: Nat, +h2: {lt('2n+e', '32n')}, +o: Arr.D.BT, +old: List<&2, U32>, +ho: {{Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, {OS})) == {T}}}, +hb: {lt(f'3n+Pk.lenn({OS})', 'Nat.double(Arr.AR.P2(e))')}, +m: Nat, +em: {{c == m : Nat}}, +hm: {{Nat.double(m) == Pk.lenn(W) : Nat}}, +hq: {lt('256n+Nat.double(m)', '1n+P')}, +n: Arr.D.BT, +hn: {{Tb.GT(n, 256n, [], 0n) == {T}}}, +pos: U32, +hs: {{U32.to_nat((pos - 32768 : U32)) == Pk.lenn(old) : Nat}}) -> NX(W, {A('o')}, {A('T')}, Rw.nt_loop(c, {fin(A('n'))}, (pos - 32768 : U32), 256)):
  +hop = Arr.BP.and.l(Arr.AR.perf(e, o), R.rep(T, e, o, {OS}), ho)
  +hor = Arr.BP.and.r(Arr.AR.perf(e, o), R.rep(T, e, o, {OS}), ho)
  NX.of(W, {A('o')}, {A('T')}, Nat.double(m), hm, Rw.nt_loop(c, {fin(A('n'))}, (pos - 32768 : U32), 256),
    NR.tr(W, {A('o')}, {A('T')}, Nat.double(m), Rw.nt_loop(c, {fin(A('n'))}, (pos - 32768 : U32), 256), Rw.nt_loop(m, {fin(A('n'))}, (pos - 32768 : U32), 256), Equal.cong(Nat, {NT}, z => Rw.nt_loop(z, {fin(A('n'))}, (pos - 32768 : U32), 256), c, m, em),
      NLOOP(m, P, hP, T, Tb.gt.p(T, 256n, W0, Pk.lenn(W0), hT), e, h2, o, hop, W, old, hor, hb, m, hm, hq, n, (pos - 32768 : U32), 256, 0n, Equal.trans(Nat, U32.to_nat((pos - 32768 : U32)), Pk.lenn(old), Nat.add(Pk.lenn(old), 0n), hs, Equal.sym(Nat, Nat.add(Pk.lenn(old), 0n), Pk.lenn(old), Rs.ad0(Pk.lenn(old)))), {{==}}, Rs.ad0(m), Tb.GT0(n, 256n, W, hn))))

# Exported: the next table, made in any array that has the first 256 entries
# of one (blank's, or an old table)
def NEXT({EP}, +T: Arr.D.BT, {W_}, +W0: List<&2, U32>, +hT: {{Tb.TW(T, W0) == {T}}}, +e: Nat, +h2: {lt('2n+e', '32n')}, +o: Arr.D.BT, +old: List<&2, U32>, +ho: {{Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, {OS})) == {T}}}, +hb: {lt(f'3n+Pk.lenn({OS})', 'Nat.double(Arr.AR.P2(e))')}, +m: Nat, +em: {{16384n == m : Nat}}, +hm: {{Nat.double(m) == Pk.lenn(W) : Nat}}, +hq: {lt('256n+Nat.double(m)', '1n+P')}, +n: Arr.D.BT, +hn: {{Tb.GT(n, 256n, [], 0n) == {T}}}, +pos: U32, +hs: {{U32.to_nat((pos - 32768 : U32)) == Pk.lenn(old) : Nat}}) -> NX(W, {A('o')}, {A('T')}, Rw.next({A('o')}, pos, {A('T')}, {A('n')})):
  NEXTc(16384n, P, hP, T, W, W0, hT, e, h2, o, old, ho, hb, m, em, hm, hq, n, hn, pos, hs)
""")

# markers
MW = "U32.or(v, U32.shln(U32.add(v, 1), 16n))"
Z = "Word.zero(8n)"
w(f"""# The markers
# -----------

# lane k of t is 256 + k for each k below n
def MK(+e: Nat, +t: Arr.D.BT, n: Nat) -> Bool:
  match n:
    case 0n:
      True{{}}
    case 1n+(+p):
      Bool.and(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, t, p))

def b2(+x: U32, +h: {lt('U32.to_nat(x)', 'S.p2(16n)')}) -> {{x == By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}) : U32}}:
  Equal.trans(U32, x, U32.and(x, 65535), By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), Equal.sym(U32, U32.and(x, 65535), x, Fs.ANDS(16n, x, {{==}}, h)),
    Equal.trans(U32, U32.and(x, 65535), U32.and(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 65535), By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), Equal.cong(U32, U32, z => U32.and(z, 65535), x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), R.b4.of(x)), R.lo.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x))))

# two lanes in a word
def two.b(+x: U32, +y: U32, +hx: {lt('U32.to_nat(x)', 'S.p2(16n)')}, +hy: {lt('U32.to_nat(y)', 'S.p2(16n)')}) -> {{U32.or(x, U32.shln(y, 16n)) == By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)) : U32}}:
  Equal.trans(U32, U32.or(x, U32.shln(y, 16n)), U32.or(By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), U32.shln(By.b4(By.byte0(y), By.byte1(y), {Z}, {Z}), 16n)), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), orc(x, y, By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), By.b4(By.byte0(y), By.byte1(y), {Z}, {Z}), b2(x, hx), b2(y, hy)),
    Equal.trans(U32, U32.or(By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), U32.shln(By.b4(By.byte0(y), By.byte1(y), {Z}, {Z}), 16n)), U32.or(By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), By.b4({Z}, {Z}, By.byte0(y), By.byte1(y))), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), Equal.cong(U32, U32, z => U32.or(By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), z), U32.shln(By.b4(By.byte0(y), By.byte1(y), {Z}, {Z}), 16n), By.b4({Z}, {Z}, By.byte0(y), By.byte1(y)), By.shl16(By.byte0(y), By.byte1(y), {Z}, {Z})), Lc.or.lohi(By.byte0(x), By.byte1(x), {Z}, {Z}, {Z}, {Z}, By.byte0(y), By.byte1(y))))

def two.lo(+x: U32, +y: U32, +hx: {lt('U32.to_nat(x)', 'S.p2(16n)')}, +hy: {lt('U32.to_nat(y)', 'S.p2(16n)')}) -> {{U32.and(U32.or(x, U32.shln(y, 16n)), 65535) == x : U32}}:
  %Equal.sym(U32, U32.or(x, U32.shln(y, 16n)), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), two.b(x, y, hx, hy)) : {{U32.and(_, 65535) == x : U32}}
  Equal.trans(U32, U32.and(By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), 65535), By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), x, R.lo.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), {Z}, {Z}), b2(x, hx)))

def two.hi(+x: U32, +y: U32, +hx: {lt('U32.to_nat(x)', 'S.p2(16n)')}, +hy: {lt('U32.to_nat(y)', 'S.p2(16n)')}) -> {{U32.shrn(U32.or(x, U32.shln(y, 16n)), 16n) == y : U32}}:
  %Equal.sym(U32, U32.or(x, U32.shln(y, 16n)), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), two.b(x, y, hx, hy)) : {{U32.shrn(_, 16n) == y : U32}}
  Equal.trans(U32, U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), 16n), By.b4(By.byte0(y), By.byte1(y), {Z}, {Z}), y, R.hi.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), Equal.sym(U32, y, By.b4(By.byte0(y), By.byte1(y), {Z}, {Z}), b2(y, hy)))

# a word past the first n lanes' words keeps them
def MK.keep(+e: Nat, +t: Arr.D.BT, n: Nat, +i: Nat, +v: U32, +hp: {{Arr.AR.perf(e, t) == {T}}}, +hi: {lt('i', 'Arr.AR.P2(e)')}, +hn: {lt('n', '1n+Nat.double(i)')}, +h: {{MK(e, t, n) == {T}}}) -> {{MK(e, Arr.AR.A.put(e, t, i, v), n) == {T}}}:
  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      +hh = Rs.hf.lt(p, i, hn)
      %Equal.sym(U32, Arr.AR.A.at(e, Arr.AR.A.put(e, t, i, v), R.hf(p)), Arr.AR.A.at(e, t, R.hf(p)), Arr.AR.at.put.other(e, t, i, R.hf(p), v, hp, hi, Rs.lttr(R.hf(p), i, Arr.AR.P2(e), hh, hi), Lk.lt.ne(R.hf(p), i, hh))) : {{Bool.and(Nat.is_eq(U32.to_nat(R.sel(R.od(p), _)), 256n+p), MK(e, Arr.AR.A.put(e, t, i, v), p)) == {T}}}
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, Arr.AR.A.put(e, t, i, v), p), Arr.BP.and.l(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, t, p), h), MK.keep(e, t, p, i, v, hp, hi, Nt.lt.le1(p, Nat.double(i), hn), Arr.BP.and.r(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, t, p), h)))

def MK.set(+Q: Nat, +hQ: {{S.p2(16n) == Q : Nat}}, +e: Nat, +t: Arr.D.BT, +i: Nat, +v: U32, +hp: {{Arr.AR.perf(e, t) == {T}}}, +hi: {lt('i', 'Arr.AR.P2(e)')}, +hv: {{U32.to_nat(v) == 256n+Nat.double(i) : Nat}}, +hv1: {{U32.to_nat((v + 1 : U32)) == 257n+Nat.double(i) : Nat}}, +hq: {lt('257n+Nat.double(i)', 'Q')}, +h: {{MK(e, t, Nat.double(i)) == {T}}}) -> {{MK(e, Arr.AR.A.put(e, t, i, {MW}), Nat.double(1n+i)) == {T}}}:
  +t2 = Arr.AR.A.put(e, t, i, {MW})
  +hx = p16(Q, hQ, v, 256n+Nat.double(i), hv, Pk.lt.pred(256n+Nat.double(i), Q, hq))
  +hy = p16(Q, hQ, (v + 1 : U32), 257n+Nat.double(i), hv1, hq)
  +same = Arr.AR.at.put.same(e, t, i, {MW}, hp)
  +e0 = {chain('Nat', ['U32.to_nat(R.lane(e, t2, Nat.double(i)))', 'U32.to_nat(U32.and(Arr.AR.A.at(e, t2, i), 65535))', f'U32.to_nat(U32.and({MW}, 65535))', 'U32.to_nat(v)', '256n+Nat.double(i)'], [cong('U32', 'Nat', 'z => U32.to_nat(z)', 'R.lane(e, t2, Nat.double(i))', 'U32.and(Arr.AR.A.at(e, t2, i), 65535)', 'R.lane.d0(e, t2, i)'), cong('U32', 'Nat', 'z => U32.to_nat(U32.and(z, 65535))', 'Arr.AR.A.at(e, t2, i)', MW, 'same'), cong('U32', 'Nat', 'z => U32.to_nat(z)', f'U32.and({MW}, 65535)', 'v', 'two.lo(v, (v + 1 : U32), hx, hy)'), 'hv'])}
  +e1 = {chain('Nat', ['U32.to_nat(R.lane(e, t2, 1n+Nat.double(i)))', 'U32.to_nat(U32.shrn(Arr.AR.A.at(e, t2, i), 16n))', f'U32.to_nat(U32.shrn({MW}, 16n))', 'U32.to_nat((v + 1 : U32))', '257n+Nat.double(i)'], [cong('U32', 'Nat', 'z => U32.to_nat(z)', 'R.lane(e, t2, 1n+Nat.double(i))', 'U32.shrn(Arr.AR.A.at(e, t2, i), 16n)', 'R.lane.d1(e, t2, i)'), cong('U32', 'Nat', 'z => U32.to_nat(U32.shrn(z, 16n))', 'Arr.AR.A.at(e, t2, i)', MW, 'same'), cong('U32', 'Nat', 'z => U32.to_nat(z)', f'U32.shrn({MW}, 16n)', '(v + 1 : U32)', 'two.hi(v, (v + 1 : U32), hx, hy)'), 'hv1'])}
  Arr.BP.and.mk(Nat.is_eq(U32.to_nat(R.lane(e, t2, 1n+Nat.double(i))), 257n+Nat.double(i)), MK(e, t2, 1n+Nat.double(i)), Tb.eq.to(U32.to_nat(R.lane(e, t2, 1n+Nat.double(i))), 257n+Nat.double(i), e1),
    Arr.BP.and.mk(Nat.is_eq(U32.to_nat(R.lane(e, t2, Nat.double(i))), 256n+Nat.double(i)), MK(e, t2, Nat.double(i)), Tb.eq.to(U32.to_nat(R.lane(e, t2, Nat.double(i))), 256n+Nat.double(i), e0), MK.keep(e, t, Nat.double(i), i, {MW}, hp, hi, Nt.le.refl(Nat.double(i)), h)))

def MA(+e: Nat, +m: Nat, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, t => +Sigma<{{r == {A('t')} : Array<U32>}}, _ => {{Bool.and(Arr.AR.perf(e, t), MK(e, t, m)) == {T}}}>>

def MA.tr(+e: Nat, +m: Nat, -r: Array<U32>, -r2: Array<U32>, +er: {{r == r2 : Array<U32>}}, s: MA(e, m, r2)) -> MA(e, m, r):
  match s:
    case (+t, +p):
      match p:
        case (+q, +h):
          (t, (Equal.trans(Array<U32>, r, r2, {A('t')}, er, q), h))

def MA.at(+e: Nat, +t: Arr.D.BT, +i: Nat, +m: Nat, +hn: {{i == m : Nat}}, +hp: {{Arr.AR.perf(e, t) == {T}}}, +h: {{MK(e, t, Nat.double(i)) == {T}}}) -> {{Bool.and(Arr.AR.perf(e, t), MK(e, t, Nat.double(m))) == {T}}}:
  %hn : {{Bool.and(Arr.AR.perf(e, t), MK(e, t, Nat.double(_))) == {T}}}
  Arr.BP.and.mk(Arr.AR.perf(e, t), MK(e, t, Nat.double(i)), hp, h)

def MLOOP(N: Nat, +Q: Nat, +hQ: {{S.p2(16n) == Q : Nat}}, {EP}, +e: Nat, +h2: {lt('2n+e', '32n')}, +m: Nat, +hme: {lt('m', '1n+Arr.AR.P2(e)')}, +hq: {lt('256n+Nat.double(m)', '1n+Q')}, +hqp: {lt('256n+Nat.double(m)', '1n+P')}, +t: Arr.D.BT, +hp: {{Arr.AR.perf(e, t) == {T}}}, +x: U32, +i: Nat, +hx: {{U32.to_nat(x) == i : Nat}}, +v: U32, +hv: {{U32.to_nat(v) == 256n+Nat.double(i) : Nat}}, +hn: {{Nat.add(N, i) == m : Nat}}, +h: {{MK(e, t, Nat.double(i)) == {T}}}) -> MA(e, Nat.double(m), Mk.mk_loop(N, {A('t')}, x, v)):
  match N:
    case 0n:
      (t, ({{==}}, MA.at(e, t, i, m, hn, hp, h)))
    case 1n+(+k):
      +him = Tb.ltm(k, i, m, hn)
      +hi = Nt.lt.le2(i, m, Arr.AR.P2(e), him, hme)
      +dq = dm(k, i, m, hn)
      +hv1 = Tb.ua1(16n, {{==}}, v, Nat.double(i), hv, Tb.ltw(257n+Nat.double(i), {P16}, P, hP, Nt.lt.le2(257n+Nat.double(i), 256n+Nat.double(m), P, dq, hqp)))
      +he = Rs.lttr(e, 2n+e, 32n, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)), h2)
      +t2 = Arr.AR.A.put(e, t, i, {MW})
      MA.tr(e, Nat.double(m), Mk.mk_loop(k, Array.set(U32, {A('t')}, x, {MW}), (x + 1 : U32), (v + 2 : U32)), Mk.mk_loop(k, {A('t2')}, (x + 1 : U32), (v + 2 : U32)), Equal.cong(Array<U32>, Array<U32>, z => Mk.mk_loop(k, z, (x + 1 : U32), (v + 2 : U32)), Array.set(U32, {A('t')}, x, {MW}), {A('t2')}, Fo.SET(e, he, t, hp, x, i, {MW}, hx, hi)),
        MLOOP(k, Q, hQ, P, hP, e, h2, m, hme, hq, hqp, t2, Arr.AR.perf.put(e, t, i, {MW}, hp), (x + 1 : U32), 1n+i, Lk.succ.ok(e, h2, x, i, hx, Tb.le.bd(e, 1n+i, Nt.le.trans(1n+i, m, Arr.AR.P2(e), him, hme))), (v + 2 : U32), ui2(16n, {{==}}, v, Nat.double(i), hv, Tb.lew(258n+Nat.double(i), {P16}, P, hP, Nt.le.trans(258n+Nat.double(i), 256n+Nat.double(m), P, dq, hqp))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), MK.set(Q, hQ, e, t, i, v, hp, hi, hv, hv1, Nt.lt.le2(257n+Nat.double(i), 256n+Nat.double(m), Q, dq, hq), h)))

# Exported: a region's first array
def MARR(+c: Nat, +Q: Nat, +hQ: {{S.p2(16n) == Q : Nat}}, {EP}, +e: Nat, +h2: {lt('3n+e', '32n')}, +m: Nat, +em: {{c == m : Nat}}, +hme: {lt('m', '1n+Arr.AR.P2(1n+e)')}, +hq: {lt('256n+Nat.double(m)', '1n+Q')}, +hqp: {lt('256n+Nat.double(m)', '1n+P')}) -> MA(1n+e, Nat.double(m), Mk.mk_loop(c, Array.new(U32, 1n+e, 0), 0, 256)):
  MA.tr(1n+e, Nat.double(m), Mk.mk_loop(c, Array.new(U32, 1n+e, 0), 0, 256), Mk.mk_loop(m, {A('Pk.Zt(1n+e)')}, 0, 256), Equal.trans(Array<U32>, Mk.mk_loop(c, Array.new(U32, 1n+e, 0), 0, 256), Mk.mk_loop(m, Array.new(U32, 1n+e, 0), 0, 256), Mk.mk_loop(m, {A('Pk.Zt(1n+e)')}, 0, 256), Equal.cong(Nat, Array<U32>, z => Mk.mk_loop(z, Array.new(U32, 1n+e, 0), 0, 256), c, m, em), Equal.cong(Array<U32>, Array<U32>, z => Mk.mk_loop(m, z, 0, 256), Array.new(U32, 1n+e, 0), {A('Pk.Zt(1n+e)')}, Pk.Zt.new(1n+e))),
    MLOOP(m, Q, hQ, P, hP, 1n+e, h2, m, hme, hq, hqp, Pk.Zt(1n+e), Pk.Zt.perf(1n+e), 0, 0n, {{==}}, 256, {{==}}, Rs.ad0(m), {{==}}))

# the markers stand for the window, through any table for it
def MARKS(+T: Arr.D.BT, W: List<&2, U32>, +e: Nat, +t: Arr.D.BT, +j: Nat, +hj: {lt('Pk.lenn(W)', '1n+j')}, +hw: {{Tb.TP(T, W, j) == {T}}}, +hm: {{MK(e, t, Pk.lenn(W)) == {T}}}) -> {{R.rep(T, e, t, W) == {T}}}:
  match W:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +k = Pk.lenn(r)
      +h2 = Equal.trans(Bool, Bool.and(Tb.ent(True{{}}, {at('T', '256n+k')}, b), Tb.TP(T, r, j)), Tb.TP(T, Con{{b, r}}, j), True{{}}, Equal.cong(Bool, Bool, z => Bool.and(Tb.ent(z, {at('T', '256n+k')}, b), Tb.TP(T, r, j)), True{{}}, Nat.is_lt(k, j), Equal.sym(Bool, Nat.is_lt(k, j), True{{}}, hj)), hw)
      +el = Pk.eq.true(U32.to_nat(R.lane(e, t, k)), 256n+k, Arr.BP.and.l(Nat.is_eq(U32.to_nat(R.lane(e, t, k)), 256n+k), MK(e, t, k), hm))
      R.rep.con(T, e, t, b, r, Equal.trans(U32, R.look(T, R.lane(e, t, k)), {at('T', '256n+k')}, U32.and(b, 255), Equal.cong(Nat, U32, z => {at('T', 'z')}, U32.to_nat(R.lane(e, t, k)), 256n+k, el), Nt.ueq({at('T', '256n+k')}, U32.and(b, 255), Arr.BP.and.l(U32.is_eq({at('T', '256n+k')}, U32.and(b, 255)), Tb.TP(T, r, j), h2))),
        MARKS(T, r, e, t, j, Nt.lt.le1(k, j, hj), Arr.BP.and.r(U32.is_eq({at('T', '256n+k')}, U32.and(b, 255)), Tb.TP(T, r, j), h2), Arr.BP.and.r(Nat.is_eq(U32.to_nat(R.lane(e, t, k)), 256n+k), MK(e, t, k), hm)))
""")
k = next(i for i, s in enumerate(OUT) if s.startswith("# The markers"))
OUT[k] = OUT[k].replace("# two lanes in a word\n", f"""def orc(+x: U32, +y: U32, +a: U32, +b: U32, +ea: {{x == a : U32}}, +eb: {{y == b : U32}}) -> {{U32.or(x, U32.shln(y, 16n)) == U32.or(a, U32.shln(b, 16n)) : U32}}:
  %ea : {{U32.or(x, U32.shln(y, 16n)) == U32.or(_, U32.shln(b, 16n)) : U32}}
  %eb : {{U32.or(x, U32.shln(y, 16n)) == U32.or(x, U32.shln(_, 16n)) : U32}}
  {{==}}

def p16(+Q: Nat, +hQ: {{S.p2(16n) == Q : Nat}}, +x: U32, +n: Nat, +hx: {{U32.to_nat(x) == n : Nat}}, +h: {lt('n', 'Q')}) -> {lt('U32.to_nat(x)', 'S.p2(16n)')}:
  Tb.ltw(U32.to_nat(x), S.p2(16n), Q, hQ, Nt.lt.rw(U32.to_nat(x), n, Q, hx, h))

# two lanes in a word
""")
OUT[0] = OUT[0].replace("# the first bytes of a longer", OUT.pop(1) + "\n# the first bytes of a longer")
OUT[0] = OUT[0].replace("import ../lane.bend as Ln\n", "import ../../../deflate/proof/spec.bend as S\nimport ../lane.bend as Ln\n")
open(sys.argv[1], "w").write("\n".join(OUT))
