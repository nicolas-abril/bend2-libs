# Writes ltab.bend: resw.bend's tables (blank, tab, next).
# Run from its directory: python3 gen_ltab.py OUT
import sys

T = "True{} : Bool"
OUT = []


def w(s):
    OUT.append(s.strip("\n") + "\n")


def chain(ty, terms, proofs):
    if len(proofs) == 1:
        return proofs[0]
    return f"Equal.trans({ty}, {terms[0]}, {terms[1]}, {terms[-1]}, {proofs[0]},\n    {chain(ty, terms[1:], proofs[1:])})"


def cong(ta, tb, fn, a, b, p):
    return f"Equal.cong({ta}, {tb}, {fn}, {a}, {b}, {p})"


def lt(a, b):
    return f"{{Nat.is_lt({a}, {b}) == {T}}}"


A = lambda t: f"Arr.AR.toArr({t})"
P16 = "Arr.AR.P2(16n)"
W_ = "+W: List<&2, U32>"
put = lambda t, k, v: f"Arr.AR.A.put(16n, {t}, {k}, {v})"
at = lambda t, k: f"Arr.AR.A.at(16n, {t}, {k})"
H216 = "{==}"

w(f"""# resw.bend's tables: entry b below 256 is b, entry 256 + k is byte k of the
# 32 KiB before the region (TW, W newest first). tab makes one from the
# window's words, next one from a region's lanes and the table before it.
# Written by gen_ltab.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/fout.bend as Fo
import ../lane.bend as Ln
import ../resw.bend as Rw
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lloop.bend as Ll
import ./lres.bend as Rs

# What a table holds
# ------------------

# the first j window entries are W's bytes
def ent(c: Bool, +x: U32, +b: U32) -> Bool:
  match c:
    case True{{}}:
      U32.is_eq(x, U32.and(b, 255))
    case False{{}}:
      True{{}}

def TP(+T: Arr.D.BT, W: List<&2, U32>, +j: Nat) -> Bool:
  match W:
    case Nil{{}}:
      True{{}}
    case Con{{+b, +r}}:
      Bool.and(ent(Nat.is_lt(Pk.lenn(r), j), {at('T', '256n+Pk.lenn(r)')}, b), TP(T, r, j))

# a table so far: its shape, its entries bytes, the first n themselves, and
# j of the window
def GT(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat) -> Bool:
  Bool.and(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))))

# a table for the window W
def TW(+T: Arr.D.BT, {W_}) -> Bool:
  GT(T, 256n, W, Pk.lenn(W))

def gt.p(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat, +h: {{GT(T, n, W, j) == {T}}}) -> {{Arr.AR.perf(16n, T) == {T}}}:
  Arr.BP.and.l(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), h)

def gt.b(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat, +h: {{GT(T, n, W, j) == {T}}}) -> {{Rs.tb(T) == {T}}}:
  Arr.BP.and.l(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j)), Arr.BP.and.r(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), h))

def gt.r(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat, +h: {{GT(T, n, W, j) == {T}}}) -> {{Bool.and(Ll.ids(T, n), TP(T, W, j)) == {T}}}:
  Arr.BP.and.r(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j)), Arr.BP.and.r(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), h))

def gt.i(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat, +h: {{GT(T, n, W, j) == {T}}}) -> {{Ll.ids(T, n) == {T}}}:
  Arr.BP.and.l(Ll.ids(T, n), TP(T, W, j), gt.r(T, n, W, j, h))

def gt.w(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat, +h: {{GT(T, n, W, j) == {T}}}) -> {{TP(T, W, j) == {T}}}:
  Arr.BP.and.r(Ll.ids(T, n), TP(T, W, j), gt.r(T, n, W, j, h))

def gt.mk(+T: Arr.D.BT, +n: Nat, {W_}, +j: Nat, +hp: {{Arr.AR.perf(16n, T) == {T}}}, +hb: {{Rs.tb(T) == {T}}}, +hi: {{Ll.ids(T, n) == {T}}}, +hw: {{TP(T, W, j) == {T}}}) -> {{GT(T, n, W, j) == {T}}}:
  Arr.BP.and.mk(Arr.AR.perf(16n, T), Bool.and(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j))), hp, Arr.BP.and.mk(Rs.tb(T), Bool.and(Ll.ids(T, n), TP(T, W, j)), hb, Arr.BP.and.mk(Ll.ids(T, n), TP(T, W, j), hi, hw)))

# One entry set
# -------------

def tb.p2(c: Bool, l: Arr.D.BT, r: Arr.D.BT, l2: Arr.D.BT, r2: Arr.D.BT, +hl: {{Rs.tb(l) == {T}}}, +hr: {{Rs.tb(r) == {T}}}, +hl2: {{Rs.tb(l2) == {T}}}, +hr2: {{Rs.tb(r2) == {T}}}) -> {{Rs.tb(Bool.pick(Arr.D.BT, c, Arr.BTN{{l2, r}}, Arr.BTN{{l, r2}})) == {T}}}:
  match c:
    case True{{}}:
      Arr.BP.and.mk(Rs.tb(l2), Rs.tb(r), hl2, hr)
    case False{{}}:
      Arr.BP.and.mk(Rs.tb(l), Rs.tb(r2), hl, hr2)

def tb.put(d: Nat, T: Arr.D.BT, +k: Nat, +v: U32, +h: {{Rs.tb(T) == {T}}}, +hv: {lt('U32.to_nat(v)', '256n')}) -> {{Rs.tb(Arr.AR.A.put(d, T, k, v)) == {T}}}:
  match d T:
    case 0n Arr.BTL{{+x}}:
      hv
    case 1n+(+e) Arr.BTN{{+l, +r}}:
      +hl = Arr.BP.and.l(Rs.tb(l), Rs.tb(r), h)
      +hr = Arr.BP.and.r(Rs.tb(l), Rs.tb(r), h)
      tb.p2(Nat.is_lt(k, Arr.AR.P2(e)), l, r, Arr.AR.A.put(e, l, k, v), Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v), hl, hr, tb.put(e, l, k, v, hl, hv), tb.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v, hr, hv))
    case 0n Arr.BTN{{l, r}}:
      h
    case 1n+e Arr.BTL{{x}}:
      h

def ids.put(+T: Arr.D.BT, n: Nat, +x: Nat, +v: U32, +hp: {{Arr.AR.perf(16n, T) == {T}}}, +hx: {lt('x', P16)}, +hn: {lt('n', '1n+x')}, +h: {{Ll.ids(T, n) == {T}}}) -> {{Ll.ids({put('T', 'x', 'v')}, n) == {T}}}:
  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      %Equal.sym(U32, {at(put('T', 'x', 'v'), 'p')}, {at('T', 'p')}, Arr.AR.at.put.other(16n, T, x, p, v, hp, hx, Rs.lttr(p, x, {P16}, hn, hx), Lk.lt.ne(p, x, hn))) : {{Bool.and(Nat.is_eq(U32.to_nat(_), p), Ll.ids({put('T', 'x', 'v')}, p)) == {T}}}
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat({at('T', 'p')}), p), Ll.ids({put('T', 'x', 'v')}, p), Arr.BP.and.l(Nat.is_eq(U32.to_nat({at('T', 'p')}), p), Ll.ids(T, p), h), ids.put(T, p, x, v, hp, hx, Nt.lt.le1(p, x, hn), Arr.BP.and.r(Nat.is_eq(U32.to_nat({at('T', 'p')}), p), Ll.ids(T, p), h)))
""")

PV = put("T", "256n+j", "v")
C = f"+T: Arr.D.BT, +j: Nat, +v: U32, +hp: {{Arr.AR.perf(16n, T) == {T}}}, +hj: {lt('256n+j', P16)}"
CA = "T, j, v, hp, hj"
w(f"""# entry k of the window part, j's just set
def ent.o(+k: Nat, {C}, +hk: {lt('256n+k', P16)}, +ne: {{Nat.is_eq(k, j) == False{{}} : Bool}}) -> {{{at(PV, '256n+k')} == {at('T', '256n+k')} : U32}}:
  Arr.AR.at.put.other(16n, T, 256n+j, 256n+k, v, hp, hj, hk, ne)

# up to j nothing but j's own entry changes
def TP.keep(W: List<&2, U32>, {C}, +hl: {lt('Pk.lenn(W)', '1n+j')}, +h: {{TP(T, W, j) == {T}}}) -> {{TP({PV}, W, 1n+j) == {T}}}:
  match W:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +k = Pk.lenn(r)
      +h2 = {cong('Bool', 'Bool', f'z => Bool.and(ent(z, {at("T", "256n+k")}, b), TP(T, r, j))', 'True{}', 'Nat.is_lt(k, j)', 'Equal.sym(Bool, Nat.is_lt(k, j), True{}, hl)')}
      +h3 = Equal.trans(Bool, Bool.and(U32.is_eq({at('T', '256n+k')}, U32.and(b, 255)), TP(T, r, j)), TP(T, Con{{b, r}}, j), True{{}}, h2, h)
      %Equal.sym(Bool, Nat.is_lt(k, 1n+j), True{{}}, Nt.lt.le1(k, j, hl)) : {{Bool.and(ent(_, {at(PV, '256n+k')}, b), TP({PV}, r, 1n+j)) == {T}}}
      %Equal.sym(U32, {at(PV, '256n+k')}, {at('T', '256n+k')}, ent.o(k, {CA}, Rs.lttr(256n+k, 256n+j, {P16}, hl, hj), Lk.lt.ne(k, j, hl))) : {{Bool.and(U32.is_eq(_, U32.and(b, 255)), TP({PV}, r, 1n+j)) == {T}}}
      Arr.BP.and.mk(U32.is_eq({at('T', '256n+k')}, U32.and(b, 255)), TP({PV}, r, 1n+j), Arr.BP.and.l(U32.is_eq({at('T', '256n+k')}, U32.and(b, 255)), TP(T, r, j), h3),
        TP.keep(r, {CA}, Nt.lt.le1(k, j, hl), Arr.BP.and.r(U32.is_eq({at('T', '256n+k')}, U32.and(b, 255)), TP(T, r, j), h3)))

# the head's entry, at j or past it
def TP.hd(q: Bool, +b: U32, +r: List<&2, U32>, {C}, +hq: {{Nat.is_eq(j, Pk.lenn(r)) == q : Bool}}, +hl: {lt('j', '1n+Pk.lenn(r)')}, +hv: {{v == Bool.pick(U32, q, U32.and(b, 255), Pk.Sp(r, j)) : U32}}, +h: {{TP(T, r, j) == {T}}}, ih: {lt('j', 'Pk.lenn(r)')} -> {{v == Pk.Sp(r, j) : U32}} -> {{TP({PV}, r, 1n+j) == {T}}}) -> {{TP({PV}, Con{{b, r}}, 1n+j) == {T}}}:
  match q:
    case True{{}}:
      +ej = Pk.eq.true(j, Pk.lenn(r), hq)
      %Equal.sym(Bool, Nat.is_lt(Pk.lenn(r), 1n+j), True{{}}, lt.eq(j, Pk.lenn(r), ej)) : {{Bool.and(ent(_, {at(PV, '256n+Pk.lenn(r)')}, b), TP({PV}, r, 1n+j)) == {T}}}
      %Equal.sym(U32, {at(PV, '256n+Pk.lenn(r)')}, U32.and(b, 255), {chain('U32', [at(PV, '256n+Pk.lenn(r)'), at(PV, '256n+j'), 'v', 'U32.and(b, 255)'], [cong('Nat', 'U32', f'z => {at(PV, "256n+z")}', 'Pk.lenn(r)', 'j', 'Equal.sym(Nat, j, Pk.lenn(r), ej)'), 'Arr.AR.at.put.same(16n, T, 256n+j, v, hp)', 'hv'])}) : {{Bool.and(U32.is_eq(_, U32.and(b, 255)), TP({PV}, r, 1n+j)) == {T}}}
      Arr.BP.and.mk(U32.is_eq(U32.and(b, 255), U32.and(b, 255)), TP({PV}, r, 1n+j), Nt.ueqr(U32.and(b, 255)), TP.keep(r, {CA}, lt.eq(j, Pk.lenn(r), ej), h))
    case False{{}}:
      +hlt = lt.of(j, Pk.lenn(r), hl, hq)
      %Equal.sym(Bool, Nat.is_lt(Pk.lenn(r), 1n+j), False{{}}, Nt.le.nlt(1n+j, Pk.lenn(r), hlt)) : {{Bool.and(ent(_, {at(PV, '256n+Pk.lenn(r)')}, b), TP({PV}, r, 1n+j)) == {T}}}
      ih(hlt, hv)

def TP.set(W: List<&2, U32>, {C}, +hl: {lt('j', 'Pk.lenn(W)')}, +hv: {{v == Pk.Sp(W, j) : U32}}, +h: {{TP(T, W, j) == {T}}}) -> {{TP({PV}, W, 1n+j) == {T}}}:
  match W:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      +hr = Arr.BP.and.r(ent(Nat.is_lt(Pk.lenn(r), j), {at('T', '256n+Pk.lenn(r)')}, b), TP(T, r, j), h)
      TP.hd(Nat.is_eq(j, Pk.lenn(r)), b, r, {CA}, {{==}}, hl, hv, hr, hh => hw => TP.set(r, {CA}, hh, hw, hr))

# W's bytes are bytes
def Sp.lt(W: List<&2, U32>, +j: Nat) -> {lt('U32.to_nat(Pk.Sp(W, j))', '256n')}:
  match W:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      Rs.tb.pick(Nat.is_eq(j, Pk.lenn(r)), U32.and(b, 255), Pk.Sp(r, j), and8(b), Sp.lt(r, j))

# Exported: the next window entry set
def GSET(+n: Nat, {W_}, {C}, +hn: {lt('n', '257n+j')}, +hl: {lt('j', 'Pk.lenn(W)')}, +hv: {{v == Pk.Sp(W, j) : U32}}, +h: {{GT(T, n, W, j) == {T}}}) -> {{GT({PV}, n, W, 1n+j) == {T}}}:
  +hb = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), 256n), Nat.is_lt(U32.to_nat(Pk.Sp(W, j)), 256n), True{{}}, {cong('U32', 'Bool', 'z => Nat.is_lt(U32.to_nat(z), 256n)', 'v', 'Pk.Sp(W, j)', 'hv')}, Sp.lt(W, j))
  gt.mk({PV}, n, W, 1n+j, Arr.AR.perf.put(16n, T, 256n+j, v, hp), tb.put(16n, T, 256n+j, v, gt.b(T, n, W, j, h), hb), ids.put(T, n, 256n+j, v, hp, hj, hn, gt.i(T, n, W, j, h)), TP.set(W, {CA}, hl, hv, gt.w(T, n, W, j, h)))

# with a name for 2^16, so that it is never computed
def GSETP(+P: Nat, +hP: {{{P16} == P : Nat}}, +n: Nat, {W_}, +T: Arr.D.BT, +j: Nat, +v: U32, +hj: {lt('256n+j', 'P')}, +hn: {lt('n', '257n')}, +hl: {lt('j', 'Pk.lenn(W)')}, +hv: {{v == Pk.Sp(W, j) : U32}}, +h: {{GT(T, n, W, j) == {T}}}) -> {{GT({PV}, n, W, 1n+j) == {T}}}:
  GSET(n, W, T, j, v, gt.p(T, n, W, j, h), ltw(256n+j, {P16}, P, hP, hj), Nt.le.trans(n, 256n, 256n+j, hn, {{==}}), hl, hv, h)

def SETE(+P: Nat, +hP: {{{P16} == P : Nat}}, +T: Arr.D.BT, +hp: {{Arr.AR.perf(16n, T) == {T}}}, +x: U32, +k: Nat, +hx: {{U32.to_nat(x) == k : Nat}}, +hk: {lt('k', 'P')}, +v: U32) -> {{Array.set(U32, {A('T')}, x, v) == {A(put('T', 'k', 'v'))} : Array<U32>}}:
  Fo.SET(16n, {{==}}, T, hp, x, k, v, hx, ltw(k, {P16}, P, hP, hk))
""")
aux = f"""def ltw(+x: Nat, +Y: Nat, +Z: Nat, +e: {{Y == Z : Nat}}, +h: {lt('x', 'Z')}) -> {lt('x', 'Y')}:
  %Equal.sym(Nat, Y, Z, e) : {lt('x', '_')}
  h

def lew(+x: Nat, +Y: Nat, +Z: Nat, +e: {{Y == Z : Nat}}, +h: {lt('x', '1n+Z')}) -> {lt('x', '1n+Y')}:
  %Equal.sym(Nat, Y, Z, e) : {lt('x', '1n+_')}
  h

def lt.eq(+j: Nat, +k: Nat, +e: {{j == k : Nat}}) -> {lt('k', '1n+j')}:
  %e : {lt('_', '1n+j')}
  Nt.le.refl(j)

def lt.of(j: Nat, k: Nat, +h: {lt('j', '1n+k')}, +ne: {{Nat.is_eq(j, k) == False{{}} : Bool}}) -> {lt('j', 'k')}:
  match j k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({lt('0n', '0n')}, ne)
    case 0n 1n+k:
      {{==}}
    case 1n+j 0n:
      Nt.nolt0({lt('1n+j', '0n')}, j, h)
    case 1n+(+j) 1n+(+k):
      lt.of(j, k, h, ne)

def and8(+b: U32) -> {lt('U32.to_nat(U32.and(b, 255))', '256n')}:
  Rs.and8(b)
"""
OUT.insert(1, aux)

# bytes of a word
SPT = "+Sigma<{{{r} == {v} : {ty}}}, _ => {{{h} == True{{}} : Bool}}>"
def put4(t, vs):
    for i, v in enumerate(vs):
        t = put(t, f"{256+i}n+j", v)
    return t
VS = ["U32.and(v, 255)", "U32.and(U32.shrn(v, 8n), 255)", "U32.and(U32.shrn(v, 16n), 255)", "U32.shrn(v, 24n)"]
T4 = [put4("T", VS[:i]) for i in range(5)]
B4 = "dd(i)"
w(f"""# tab: the window's words
# -----------------------

def dd(+i: Nat) -> Nat:
  Nat.double(Nat.double(i))

# (P a name, as 2^16 must not be computed)
def prd2(+j: Nat, +P: Nat, +h: {lt('259n+j', 'P')}) -> {lt('258n+j', 'P')}:
  Pk.lt.pred(258n+j, P, h)

def prd1(+j: Nat, +P: Nat, +h: {lt('258n+j', 'P')}) -> {lt('257n+j', 'P')}:
  Pk.lt.pred(257n+j, P, h)

def prd0(+j: Nat, +P: Nat, +h: {lt('257n+j', 'P')}) -> {lt('256n+j', 'P')}:
  Pk.lt.pred(256n+j, P, h)

""")
for q in (1, 2, 3):
    w(f"""def ua{q}(+e: Nat, +h2: {lt('2n+e', '32n')}, +x: U32, +j: Nat, +hx: {{U32.to_nat(x) == 256n+j : Nat}}, +h: {lt(f'{256+q}n+j', 'Arr.AR.P2(e)')}) -> {{U32.to_nat((x + {q} : U32)) == {256+q}n+j : Nat}}:
  Fo.UA{q}(e, h2, x, 256n+j, hx, Lc.pb(e, {256+q}n+j, h))
""")
w(f"""def ua4(+e: Nat, +h2: {lt('2n+e', '32n')}, +x: U32, +j: Nat, +hx: {{U32.to_nat(x) == 256n+j : Nat}}, +h: {lt('260n+j', '1n+Arr.AR.P2(e)')}) -> {{U32.to_nat((x + 4 : U32)) == 260n+j : Nat}}:
  Fo.UA4(e, h2, x, 256n+j, hx, le.bd(e, 260n+j, h))

# the four entries of word v
def put4(+T: Arr.D.BT, +j: Nat, +v: U32) -> Arr.D.BT:
  {T4[4]}

def PUT4(+P: Nat, +hP: {{{P16} == P : Nat}}, +T: Arr.D.BT, +hp: {{Arr.AR.perf(16n, T) == {T}}}, +w: Arr.D.BT, +x: U32, +j: Nat, +hx: {{U32.to_nat(x) == 256n+j : Nat}}, +hj: {lt('259n+j', 'P')}, +v: U32) -> {{Rw.tb_put(({A('w')}, v), {A('T')}, x) == Rw.Tb{{{A('put4(T, j, v)')}, {A('w')}}} : Rw.Tb}}:
""" + "".join(f"  +h{i} = {lo}\n" for i, lo in [(2, f"prd2(j, P, hj)"), (1, f"prd1(j, P, h2)"), (0, f"prd0(j, P, h1)")])
+ "".join(f"  +p{i+1} = Arr.AR.perf.put(16n, {T4[i]}, {256+i}n+j, {VS[i]}, {'hp' if i == 0 else f'p{i}'})\n" for i in range(3))
+ "  " + chain("Rw.Tb", [
    (lambda s: f"Rw.Tb{{{s}, {A('w')}}}")(
        (lambda base, st: __import__('functools').reduce(lambda acc, q: f"Array.set(U32, {acc}, {'x' if q == 0 else f'(x + {q} : U32)'}, {VS[q]})", range(st, 4), base))(A(T4[st]), st))
    for st in range(5)],
    [cong("Array<U32>", "Rw.Tb", "z => " + f"Rw.Tb{{{__import__('functools').reduce(lambda acc, q: f'Array.set(U32, {acc}, (x + {q} : U32), {VS[q]})', range(st+1, 4), 'z')}, {A('w')}}}",
          f"Array.set(U32, {A(T4[st])}, {'x' if st == 0 else f'(x + {st} : U32)'}, {VS[st]})", A(T4[st+1]),
          f"SETE(P, hP, {T4[st]}, {'hp' if st == 0 else f'p{st}'}, {'x' if st == 0 else f'(x + {st} : U32)'}, {256+st}n+j, {'hx' if st == 0 else f'ua{st}(16n, {{==}}, x, j, hx, ltw({256+st}n+j, {P16}, P, hP, ' + (f'h{st}' if st < 3 else 'hj') + '))'}, {f'h{st}' if st < 3 else 'hj'}, {VS[st]})")
     for st in range(4)]))

w(f"""def s24(+x: U32) -> {{U32.shrn(x, 24n) == U32.and(U32.shrn(x, 24n), 255) : U32}}:
  %Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), R.b4.of(x)) : {{U32.shrn(_, 24n) == U32.and(U32.shrn(_, 24n), 255) : U32}}
  Equal.trans(U32, U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 24n), By.b4(By.byte3(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 24n), 255), By.shr24(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 24n), 255), By.b4(By.byte3(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get3(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x))))

# byte k of an array that holds os
def BA.hd(q: Bool, +e: Nat, +y: Arr.D.BT, +b: U32, +r: List<&2, U32>, +k: Nat, +hq: {{Nat.is_eq(k, Pk.lenn(r)) == q : Bool}}, +hk: {lt('k', '1n+Pk.lenn(r)')}, +h: {{Rs.BA(e, y, Con{{b, r}}) == {T}}}, ih: {lt('k', 'Pk.lenn(r)')} -> {{Pk.M.byte(e, y, k) == Pk.Sp(r, k) : U32}}) -> {{Pk.M.byte(e, y, k) == Bool.pick(U32, q, U32.and(b, 255), Pk.Sp(r, k)) : U32}}:
  match q:
    case True{{}}:
      %Equal.sym(Nat, k, Pk.lenn(r), Pk.eq.true(k, Pk.lenn(r), hq)) : {{Pk.M.byte(e, y, _) == U32.and(b, 255) : U32}}
      Nt.ueq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255), Arr.BP.and.l(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), Rs.BA(e, y, r), h))
    case False{{}}:
      ih(lt.of(k, Pk.lenn(r), hk, hq))

def BA.at(+e: Nat, +y: Arr.D.BT, os: List<&2, U32>, +h: {{Rs.BA(e, y, os) == {T}}}, +k: Nat, +hk: {lt('k', 'Pk.lenn(os)')}) -> {{Pk.M.byte(e, y, k) == Pk.Sp(os, k) : U32}}:
  match os:
    case Nil{{}}:
      Nt.nolt0({{Pk.M.byte(e, y, k) == 0 : U32}}, k, hk)
    case Con{{+b, +r}}:
      BA.hd(Nat.is_eq(k, Pk.lenn(r)), e, y, b, r, k, {{==}}, hk, h, hh => BA.at(e, y, r, Arr.BP.and.r(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), Rs.BA(e, y, r), h), k, hh))
""")
WI = "Arr.AR.A.at(e, w, i)"
for r in range(4):
    K = "dd(i)" if r == 0 else f"{r}n+dd(i)"
    v = VS[r].replace("(v,", f"({WI},")
    prs = [] if r < 3 else [f"s24({WI})"]
    mid = v if r < 3 else f"U32.and({v}, 255)"
    terms = [v] + ([mid] if r == 3 else []) + [f"Pk.M.byte(e, w, {K})", f"Pk.Sp(W, {K})"]
    prs += [f"Equal.sym(U32, Pk.M.byte(e, w, {K}), {mid}, Rs.qr(e, w, {K}, i, {r}n, Pk.q4.c{r}(i), Pk.r4.c{r}(i)))", f"BA.at(e, w, W, hw, {K}, hk)"]
    w(f"""def wb{r}(+e: Nat, +w: Arr.D.BT, {W_}, +hw: {{Rs.BA(e, w, W) == {T}}}, +i: Nat, +hk: {lt(K, 'Pk.lenn(W)')}) -> {{{v} == Pk.Sp(W, {K}) : U32}}:
  {chain('U32', terms, prs)}
""")

VI = [v.replace("(v,", f"({WI},") for v in VS]
TI = [put4("T", VI[:i]).replace("n+j", "n+dd(i)") for i in range(5)]
CW = f"+e: Nat, +w: Arr.D.BT, {W_}, +hw: {{Rs.BA(e, w, W) == {T}}}"
w(f"""def G4(+P: Nat, +hP: {{{P16} == P : Nat}}, +n: Nat, +hn: {lt('n', '257n')}, {CW}, +T: Arr.D.BT, +i: Nat, +hj: {lt('259n+dd(i)', 'P')}, +hl: {lt('3n+dd(i)', 'Pk.lenn(W)')}, +h: {{GT(T, n, W, dd(i)) == {T}}}) -> {{GT(put4(T, dd(i), {WI}), n, W, dd(1n+i)) == {T}}}:
  +h2 = prd2(dd(i), P, hj)
  +h1 = prd1(dd(i), P, h2)
  +h0 = prd0(dd(i), P, h1)
  +l2 = Pk.lt.pred(2n+dd(i), Pk.lenn(W), hl)
  +l1 = Pk.lt.pred(1n+dd(i), Pk.lenn(W), l2)
  +l0 = Pk.lt.pred(dd(i), Pk.lenn(W), l1)
""" + "".join(f"""  +g{r+1} = GSETP(P, hP, n, W, {TI[r]}, {f'{r}n+' if r else ''}dd(i), {VI[r]}, {f'h{r}' if r < 3 else 'hj'}, hn, {f'l{r}' if r < 3 else 'hl'}, wb{r}(e, w, W, hw, i, {f'l{r}' if r < 3 else 'hl'}), {'h' if r == 0 else f'g{r}'})
""" for r in range(4)) + "  g4\n")

w(f"""# what a table loop leaves
def TR(+n: Nat, {W_}, +w: Arr.D.BT, +j: Nat, -r: Rw.Tb) -> Data:
  Sigma<&2, &2, Arr.D.BT, T => +Sigma<{{r == Rw.Tb{{{A('T')}, {A('w')}}} : Rw.Tb}}, _ => {{GT(T, n, W, j) == {T}}}>>

def TR.tr(+n: Nat, {W_}, +w: Arr.D.BT, +j: Nat, -r: Rw.Tb, -r2: Rw.Tb, +er: {{r == r2 : Rw.Tb}}, s: TR(n, W, w, j, r2)) -> TR(n, W, w, j, r):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.trans(Rw.Tb, r, r2, Rw.Tb{{{A('T')}, {A('w')}}}, er, q), h))

def TR.at(+n: Nat, {W_}, +w: Arr.D.BT, +T: Arr.D.BT, +i: Nat, +m: Nat, +hn: {{i == m : Nat}}, +h: {{GT(T, n, W, dd(i)) == {T}}}) -> {{GT(T, n, W, dd(m)) == {T}}}:
  %hn : {{GT(T, n, W, dd(_)) == {T}}}
  h

# 4 (i + 1) is inside when i is below m
def in4m(+k: Nat, +i: Nat, +m: Nat, +hn: {{Nat.add(1n+k, i) == m : Nat}}) -> {lt('3n+dd(i)', 'dd(m)')}:
  %hn : {lt('3n+dd(i)', 'dd(_)')}
  Nt.DM(Nat.double(i), Nat.double(Nat.add(k, i)), Nt.DM(i, Nat.add(k, i), Rs.leadd(i, k)))

def WIN(N: Nat, +P: Nat, +hP: {{{P16} == P : Nat}}, +n: Nat, +hn0: {lt('n', '257n')}, {CW}, +he: {lt('e', '32n')}, +hwp: {{Arr.AR.perf(e, w) == {T}}}, +m: Nat, +hm: {{dd(m) == Pk.lenn(W) : Nat}}, +hme: {lt('m', '1n+Arr.AR.P2(e)')}, +h2: {lt('2n+e', '32n')}, +hq: {lt('256n+dd(m)', '1n+P')}, +T: Arr.D.BT, +x: U32, +i: Nat, +hx: {{U32.to_nat(x) == i : Nat}}, +y: U32, +hy: {{U32.to_nat(y) == 256n+dd(i) : Nat}}, +hn: {{Nat.add(N, i) == m : Nat}}, +h: {{GT(T, n, W, dd(i)) == {T}}}) -> TR(n, W, w, dd(m), Rw.tb_win(N, Rw.Tb{{{A('T')}, {A('w')}}}, x, y)):
  match N:
    case 0n:
      (T, ({{==}}, TR.at(n, W, w, T, i, m, hn, h)))
    case 1n+(+k):
      +hi = Nt.lt.le2(i, m, Arr.AR.P2(e), ltm(k, i, m, hn), hme)
      +v = {WI}
      +T2 = put4(T, dd(i), v)
      +hj = Nt.lt.le2(259n+dd(i), 256n+dd(m), P, in4m(k, i, m, hn), hq)
      +hl = Nt.lt.le2(3n+dd(i), dd(m), Pk.lenn(W), in4m(k, i, m, hn), le.eq(dd(m), Pk.lenn(W), hm))
      +hp = gt.p(T, n, W, dd(i), h)
      TR.tr(n, W, w, dd(m), Rw.tb_win(k, Rw.tb_put(Array.get(U32, {A('w')}, x), {A('T')}, y), (x + 1 : U32), (y + 4 : U32)), Rw.tb_win(k, Rw.Tb{{{A('T2')}, {A('w')}}}, (x + 1 : U32), (y + 4 : U32)),
        {cong('Rw.Tb', 'Rw.Tb', 'z => Rw.tb_win(k, z, (x + 1 : U32), (y + 4 : U32))', f'Rw.tb_put(Array.get(U32, {A("w")}, x), {A("T")}, y)', f'Rw.Tb{{{A("T2")}, {A("w")}}}', f"Equal.trans(Rw.Tb, Rw.tb_put(Array.get(U32, {A('w')}, x), {A('T')}, y), Rw.tb_put(({A('w')}, v), {A('T')}, y), Rw.Tb{{{A('T2')}, {A('w')}}}, Equal.cong(Array<U32> & U32, Rw.Tb, z => Rw.tb_put(z, {A('T')}, y), Array.get(U32, {A('w')}, x), ({A('w')}, v), Fo.GET(e, he, w, hwp, x, i, hx, hi)), PUT4(P, hP, T, hp, w, y, dd(i), hy, hj, v))")},
        WIN(k, P, hP, n, hn0, e, w, W, hw, he, hwp, m, hm, hme, h2, hq, T2, (x + 1 : U32), 1n+i, Lk.succ.ok(e, h2, x, i, hx, le.bd(e, 1n+i, Nt.le.trans(1n+i, m, Arr.AR.P2(e), ltm(k, i, m, hn), hme))), (y + 4 : U32), ua4(16n, {{==}}, y, dd(i), hy, lew(260n+dd(i), {P16}, P, hP, Nt.le.trans(260n+dd(i), 256n+dd(m), P, in4m(k, i, m, hn), hq))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), G4(P, hP, n, hn0, e, w, W, hw, T, i, hj, hl, h)))
""")
aux2 = f"""def ltm(+k: Nat, +i: Nat, +m: Nat, +hn: {{Nat.add(1n+k, i) == m : Nat}}) -> {lt('i', 'm')}:
  %hn : {lt('i', '_')}
  Rs.leadd(i, k)

def le.eq(+a: Nat, +b: Nat, +e: {{a == b : Nat}}) -> {lt('a', '1n+b')}:
  %e : {lt('a', '1n+_')}
  Nt.le.refl(a)

def le.bd(+e: Nat, +x: Nat, +h: {lt('x', '1n+Arr.AR.P2(e)')}) -> {lt('x', 'Lk.Bd(e)')}:
  Nt.ltB(x, Arr.AR.P2(e), Lk.Bd(e), h, Lc.bdp(e))
"""
k = next(i for i, s in enumerate(OUT) if s.startswith("def ua1"))
OUT.insert(k, aux2)

# ---- blank, tab
EP = "+P: Nat, +hP: {{{P16} == P : Nat}}".replace("{{", "{").replace("}}", "}").replace("{P16}", P16)
w(f"""# blank: the entries below 256
# ----------------------------

def TP0(+T: Arr.D.BT, W: List<&2, U32>) -> {{TP(T, W, 0n) == {T}}}:
  match W:
    case Nil{{}}:
      {{==}}
    case Con{{+b, +r}}:
      %Equal.sym(Bool, Nat.is_lt(Pk.lenn(r), 0n), False{{}}, Pk.lt0(Pk.lenn(r))) : {{Bool.and(ent(_, {at('T', '256n+Pk.lenn(r)')}, b), TP(T, r, 0n)) == {T}}}
      TP0(T, r)

def tb.Z(d: Nat) -> {{Rs.tb(Pk.Zt(d)) == {T}}}:
  match d:
    case 0n:
      {{==}}
    case 1n+(+e):
      Arr.BP.and.mk(Rs.tb(Pk.Zt(e)), Rs.tb(Pk.Zt(e)), tb.Z(e), tb.Z(e))

# a table with its first n entries themselves
def IT(+n: Nat, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, T => +Sigma<{{r == {A('T')} : Array<U32>}}, _ => {{GT(T, n, [], 0n) == {T}}}>>

def IT.tr(+n: Nat, -r: Array<U32>, -r2: Array<U32>, +er: {{r == r2 : Array<U32>}}, s: IT(n, r2)) -> IT(n, r):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.trans(Array<U32>, r, r2, {A('T')}, er, q), h))

def IT.at(+T: Arr.D.BT, +i: Nat, +m: Nat, +hn: {{i == m : Nat}}, +h: {{GT(T, i, [], 0n) == {T}}}) -> {{GT(T, m, [], 0n) == {T}}}:
  %hn : {{GT(T, _, [], 0n) == {T}}}
  h

def ids.new({EP}, +T: Arr.D.BT, +x: U32, +i: Nat, +hx: {{U32.to_nat(x) == i : Nat}}, +hi: {lt('i', '256n')}, +hiP: {lt('i', 'P')}, +h: {{GT(T, i, [], 0n) == {T}}}) -> {{GT({put('T', 'i', 'x')}, 1n+i, [], 0n) == {T}}}:
  +hp = gt.p(T, i, [], 0n, h)
  +hi2 = ltw(i, {P16}, P, hP, hiP)
  gt.mk({put('T', 'i', 'x')}, 1n+i, [], 0n, Arr.AR.perf.put(16n, T, i, x, hp), tb.put(16n, T, i, x, gt.b(T, i, [], 0n, h), Nt.lt.rw(U32.to_nat(x), i, 256n, hx, hi)),
    Arr.BP.and.mk(Nat.is_eq(U32.to_nat({at(put('T', 'i', 'x'), 'i')}), i), Ll.ids({put('T', 'i', 'x')}, i), eq.to(U32.to_nat({at(put('T', 'i', 'x'), 'i')}), i, Equal.trans(Nat, U32.to_nat({at(put('T', 'i', 'x'), 'i')}), U32.to_nat(x), i, Equal.cong(U32, Nat, z => U32.to_nat(z), {at(put('T', 'i', 'x'), 'i')}, x, Arr.AR.at.put.same(16n, T, i, x, hp)), hx)), ids.put(T, i, i, x, hp, hi2, Nt.le.refl(i), gt.i(T, i, [], 0n, h))), {{==}})

def BYTES(N: Nat, {EP}, +m: Nat, +hm: {lt('m', '257n')}, +hmP: {lt('m', '1n+P')}, +T: Arr.D.BT, +x: U32, +i: Nat, +hx: {{U32.to_nat(x) == i : Nat}}, +hn: {{Nat.add(N, i) == m : Nat}}, +h: {{GT(T, i, [], 0n) == {T}}}) -> IT(m, Rw.tb_bytes(N, {A('T')}, x)):
  match N:
    case 0n:
      (T, ({{==}}, IT.at(T, i, m, hn, h)))
    case 1n+(+k):
      +him = ltm(k, i, m, hn)
      +hiP = Nt.lt.le2(i, m, P, him, hmP)
      +T2 = {put('T', 'i', 'x')}
      IT.tr(m, Rw.tb_bytes(k, Array.set(U32, {A('T')}, x, x), (x + 1 : U32)), Rw.tb_bytes(k, {A('T2')}, (x + 1 : U32)), Equal.cong(Array<U32>, Array<U32>, z => Rw.tb_bytes(k, z, (x + 1 : U32)), Array.set(U32, {A('T')}, x, x), {A('T2')}, SETE(P, hP, T, gt.p(T, i, [], 0n, h), x, i, hx, hiP, x)),
        BYTES(k, P, hP, m, hm, hmP, T2, (x + 1 : U32), 1n+i, Lk.succ.ok(16n, {{==}}, x, i, hx, le.bd(16n, 1n+i, lew(1n+i, {P16}, P, hP, Nt.le.trans(1n+i, m, P, him, hmP)))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), ids.new(P, hP, T, x, i, hx, Nt.lt.le2(i, m, 256n, him, hm), hiP, h)))

# Exported: a table but for its window
def BLANK({EP}, +hPb: {lt('256n', '1n+P')}) -> IT(256n, Rw.blank()):
  IT.tr(256n, Rw.tb_bytes(256n, Array.new(U32, 16n, 0), 0), Rw.tb_bytes(256n, {A('Pk.Zt(16n)')}, 0), Equal.cong(Array<U32>, Array<U32>, z => Rw.tb_bytes(256n, z, 0), Array.new(U32, 16n, 0), {A('Pk.Zt(16n)')}, Pk.Zt.new(16n)),
    BYTES(256n, P, hP, 256n, {{==}}, hPb, Pk.Zt(16n), 0, 0n, {{==}}, {{==}}, gt.mk(Pk.Zt(16n), 0n, [], 0n, Pk.Zt.perf(16n), tb.Z(16n), {{==}}, {{==}})))

# any window's first 0 bytes
def GT0(+T: Arr.D.BT, +n: Nat, {W_}, +h: {{GT(T, n, [], 0n) == {T}}}) -> {{GT(T, n, W, 0n) == {T}}}:
  gt.mk(T, n, W, 0n, gt.p(T, n, [], 0n, h), gt.b(T, n, [], 0n, h), gt.i(T, n, [], 0n, h), TP0(T, W))

# an array that is a table for W
def AT({W_}, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, T => +Sigma<{{r == {A('T')} : Array<U32>}}, _ => {{TW(T, W) == {T}}}>>

def AT.tr({W_}, -r: Array<U32>, -r2: Array<U32>, +er: {{r == r2 : Array<U32>}}, s: AT(W, r2)) -> AT(W, r):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.trans(Array<U32>, r, r2, {A('T')}, er, q), h))

def AT.of({W_}, +w: Arr.D.BT, +j: Nat, +hj: {{j == Pk.lenn(W) : Nat}}, -r: Rw.Tb, s: TR(256n, W, w, j, r)) -> AT(W, Rw.tb_out(r)):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          (T, (Equal.cong(Rw.Tb, Array<U32>, z => Rw.tb_out(z), r, Rw.Tb{{{A('T')}, {A('w')}}}, q), AT.w(T, W, j, hj, h)))

def AT.w(+T: Arr.D.BT, {W_}, +j: Nat, +hj: {{j == Pk.lenn(W) : Nat}}, +h: {{GT(T, 256n, W, j) == {T}}}) -> {{TW(T, W) == {T}}}:
  %hj : {{GT(T, 256n, W, _) == {T}}}
  h

def TAB.b({CW}, +he: {lt('e', '32n')}, +hwp: {{Arr.AR.perf(e, w) == {T}}}, +h2: {lt('2n+e', '32n')}, {EP}, +m: Nat, +hm: {{dd(m) == Pk.lenn(W) : Nat}}, +hme: {lt('m', '1n+Arr.AR.P2(e)')}, +hq: {lt('256n+dd(m)', '1n+P')}, -b: Array<U32>, s: IT(256n, b)) -> AT(W, Rw.tb_out(Rw.tb_win(m, Rw.Tb{{b, {A('w')}}}, 0, 256))):
  match s:
    case (+T, +p):
      match p:
        case (+q, +h):
          AT.tr(W, Rw.tb_out(Rw.tb_win(m, Rw.Tb{{b, {A('w')}}}, 0, 256)), Rw.tb_out(Rw.tb_win(m, Rw.Tb{{{A('T')}, {A('w')}}}, 0, 256)), Equal.cong(Array<U32>, Array<U32>, z => Rw.tb_out(Rw.tb_win(m, Rw.Tb{{z, {A('w')}}}, 0, 256)), b, {A('T')}, q),
            AT.of(W, w, dd(m), hm, Rw.tb_win(m, Rw.Tb{{{A('T')}, {A('w')}}}, 0, 256), WIN(m, P, hP, 256n, {{==}}, e, w, W, hw, he, hwp, m, hm, hme, h2, hq, T, 0, 0n, {{==}}, 256, {{==}}, Rs.ad0(m), GT0(T, 256n, W, h))))

# Exported: the table made from the window's words
def TAB({CW}, +he: {lt('e', '32n')}, +hwp: {{Arr.AR.perf(e, w) == {T}}}, +h2: {lt('2n+e', '32n')}, {EP}, +hm: {{dd(8192n) == Pk.lenn(W) : Nat}}, +hme: {lt('8192n', '1n+Arr.AR.P2(e)')}, +hq: {lt('256n+dd(8192n)', '1n+P')}, +hPb: {lt('256n', '1n+P')}) -> AT(W, Rw.tab({A('w')})):
  TAB.b(e, w, W, hw, he, hwp, h2, P, hP, 8192n, hm, hme, hq, Rw.blank(), BLANK(P, hP, hPb))
""")
i = next(i for i, x in enumerate(OUT) if "def AT.w(" in x)
a = OUT[i].index("def AT.of("); b = OUT[i].index("def AT.w("); c = OUT[i].index("def TAB.b(")
OUT[i] = OUT[i][:a] + OUT[i][b:c] + OUT[i][a:b] + OUT[i][c:]
OUT.insert(1, f"""def eq.to(a: Nat, +b: Nat, +e: {{a == b : Nat}}) -> {{Nat.is_eq(a, b) == {T}}}:
  %Equal.sym(Nat, a, b, e) : {{Nat.is_eq(_, b) == {T}}}
  Pk.eq.refl(b)
""")
open(sys.argv[1], "w").write("\n".join(OUT))
