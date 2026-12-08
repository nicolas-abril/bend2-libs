#!/usr/bin/env python3
"""Generates proof/outword.bend: inflate's four-byte write (inf_word) appends
the word's bytes to the packed output, one lemma per offset c = n mod 4.

The code puts word Q (and Q + 1 when the bytes straddle); the model's four
byte puts collapse into the same puts (mput.eq / merge / next); the word
values agree once every term is in b4 form.

    python3 proof/gen_iw.py > proof/outword.bend
"""

Z = "Word.zero(8n)"
U = "U32"
BT = "Arr.D.BT"


def b4(bs):
    return "By.b4(%s)" % ", ".join(bs)


def trans(T, a, b, c, p, q):
    return "Equal.trans(%s, %s, %s, %s, %s, %s)" % (T, a, b, c, p, q)


def cong(A, B, lam, x, y, p):
    return "Equal.cong(%s, %s, %s, %s, %s, %s)" % (A, B, lam, x, y, p)


def sym(T, a, b, p):
    return "Equal.sym(%s, %s, %s, %s)" % (T, a, b, p)


# U32 expressions with a b4 normal form
# expr: ('b4', bytes) | ('var', text, bytes, proof) | ('shl', e, k, text_k)
#       | ('shr', e, k, text_k) | ('or', e1, e2) | ('and255', e)


def txt(e):
    t = e[0]
    if t == 'b4':
        return b4(e[1])
    if t == 'var':
        return e[1]
    if t == 'shl':
        return "U32.shln(%s, %s)" % (txt(e[1]), e[3])
    if t == 'shr':
        return "U32.shrn(%s, %s)" % (txt(e[1]), e[3])
    if t == 'or':
        return "U32.or(%s, %s)" % (txt(e[1]), txt(e[2]))
    if t == 'and255':
        return "U32.and(%s, 255)" % txt(e[1])
    raise ValueError(t)


def chain(T, steps):
    """steps: list of (term, proof of previous == term); first item (term0, None)."""
    a = steps[0][0]
    out = None
    terms = [s[0] for s in steps]
    proofs = [s[1] for s in steps[1:]]
    if not proofs:
        return "{==}"
    # right fold: trans(a, b, z, p1, trans(b, c, z, p2, ...))
    z = terms[-1]

    def go(i):
        if i == len(proofs) - 1:
            return proofs[i]
        return trans(T, terms[i], terms[i + 1], z, proofs[i], go(i + 1))
    return go(0)


def norm(e):
    """(bytes, proof of txt(e) == b4(bytes))"""
    t = e[0]
    if t == 'b4':
        return e[1], "{==}"
    if t == 'var':
        return e[2], e[3]
    if t in ('shl', 'shr'):
        bs, p = norm(e[1])
        k = e[2]
        inner = txt(e[1])
        if k == 0:
            # shift by zero is the word itself
            return bs, trans(U, txt(e), inner, b4(bs), "{==}", p)
        if t == 'shl':
            nb = [Z] * (k // 8) + bs[: 4 - k // 8]
            lem = "By.shl%d(%s)" % (k, ", ".join(bs))
        else:
            nb = bs[k // 8:] + [Z] * (k // 8)
            lem = "By.shr%d(%s)" % (k, ", ".join(bs))
        step1 = cong(U, U, "z => U32.%s(z, %s)" % ("shln" if t == 'shl' else "shrn", e[3]), inner, b4(bs), p)
        mid = "U32.%s(%s, %s)" % ("shln" if t == 'shl' else "shrn", b4(bs), e[3])
        return nb, chain(U, [(txt(e), None), (mid, step1), (b4(nb), lem)])
    if t == 'and255':
        bs, p = norm(e[1])
        assert bs[1:] == [Z, Z, Z], bs
        step1 = cong(U, U, "z => U32.and(z, 255)", txt(e[1]), b4(bs), p)
        mid = "U32.and(%s, 255)" % b4(bs)
        return bs, chain(U, [(txt(e), None), (mid, step1), (b4(bs), "By.get0(%s)" % ", ".join(bs))])
    if t == 'or':
        a, pa = norm(e[1])
        c, pc = norm(e[2])
        s1 = cong(U, U, "z => U32.or(z, %s)" % txt(e[2]), txt(e[1]), b4(a), pa)
        m1 = "U32.or(%s, %s)" % (b4(a), txt(e[2]))
        s2 = cong(U, U, "z => U32.or(%s, z)" % b4(a), txt(e[2]), b4(c), pc)
        m2 = "U32.or(%s, %s)" % (b4(a), b4(c))
        ors = ["Word.or(8n, %s, %s)" % (x, y) for x, y in zip(a, c)]
        m3 = b4(ors)
        s3 = "Ob.or.b4(%s)" % ", ".join(a + c)
        res = []
        bp = []
        for x, y in zip(a, c):
            if y == Z:
                res.append(x)
                bp.append("Ob.orz.r(%s)" % x)
            elif x == Z:
                res.append(y)
                bp.append("Ob.orz.l(%s)" % y)
            else:
                raise ValueError("overlap %s %s" % (x, y))
        s4 = "Ob.b4c(%s)" % ", ".join(ors + res + bp)
        return res, chain(U, [(txt(e), None), (m1, s1), (m2, s2), (m3, s3), (b4(res), s4)])
    raise ValueError(t)


def eq(e1, e2):
    """proof of txt(e1) == txt(e2), both with the same normal form"""
    a, pa = norm(e1)
    c, pc = norm(e2)
    assert a == c, (a, c)
    return trans(U, txt(e1), b4(a), txt(e2), pa, sym(U, txt(e2), b4(a), pc))


V = ["v0", "v1", "v2", "v3"]
Bs = [b4([V[i], Z, Z, Z]) for i in range(4)]
T = "Pk.packr(d, os)"
W = "Arr.AR.A.at(d, %s, Q)" % T
W1 = "Arr.AR.A.at(d, %s, 1n+Q)" % T


def K(m):
    return "Ob.dd(Q)" if m == 0 else "%dn+Ob.dd(Q)" % m


def shift(r):
    return "U32.to_nat(U32.shln(Pk.c4(%dn), 3n))" % r


def q4lem(m):
    if m < 4:
        return "Pk.q4.c%d(Q)" % m
    return cong("Nat", "Nat", "z => 1n+z", "Pk.q4(%s)" % K(m - 4), "Q", "Pk.q4.c%d(Q)" % (m - 4))


def r4lem(m):
    return "Pk.r4.c%d(Q)" % (m % 4)


def qof(m):
    return "Q" if m < 4 else "1n+Q"


def word_form(c, which):
    """proof that word Q (which=0) or Q+1 (which=1) is b4 of its bytes with
    zeros at offsets >= c (all zero for Q + 1)"""
    w = W if which == 0 else W1
    q = "Q" if which == 0 else "1n+Q"
    byts = ["By.byte%d(%s)" % (i, w) for i in range(4)]
    lo = c if which == 0 else 0
    target = [byts[i] if i < lo else Z for i in range(4)]
    eqs = []
    for i in range(4):
        if i < lo:
            eqs.append("{==}")
            continue
        m = i + 4 * which
        k = K(m)
        # b4(byte_i w, Z, Z, Z) == 0
        geti = "By.get%d(%s)" % (i, ", ".join(byts))
        rd = "U32.shrn(%s, %dn)" % (b4(byts), 8 * i) if i else b4(byts)
        rdw = "U32.shrn(%s, %s)" % (w, shift(i))
        rdq = "U32.and(U32.shrn(Arr.AR.A.at(d, %s, %s), %s), 255)" % (T, q, shift(i))
        lam = "z => U32.and(U32.shrn(z, %s), 255)" % shift(i)
        p1 = sym(U, "U32.and(%s, 255)" % rd, b4([byts[i], Z, Z, Z]), geti)
        p2 = cong(U, U, lam, b4(byts), w, sym(U, w, b4(byts), "By.split(%s)" % w))
        p3 = sym(U, "Pk.M.byte(d, %s, %s)" % (T, k), rdq, "Ob.mb.eq(d, %s, %s, %s, %dn, %s, %s)" % (T, k, q, i, q4lem(m), r4lem(m)))
        hk = trans("Bool", "Nat.is_lt(%s, Pk.lenn(os))" % k, "Nat.is_lt(%s, %dn+Ob.dd(Q))" % (k, c), "False{}",
                   cong("Nat", "Bool", "z => Nat.is_lt(%s, z)" % k, "Pk.lenn(os)", "%dn+Ob.dd(Q)" % c, "hn"),
                   "Ob.ge.self(%dn, Ob.dd(Q))" % (m - c))
        hqb = "hQ0" if which == 0 else "hQ1"
        hq = trans("Bool", "Nat.is_lt(Pk.q4(%s), Arr.AR.P2(d))" % k, "Nat.is_lt(%s, Arr.AR.P2(d))" % q, "True{}",
                   cong("Nat", "Bool", "z => Nat.is_lt(z, Arr.AR.P2(d))", "Pk.q4(%s)" % k, q, q4lem(m)), hqb)
        p4 = "Ob.mb.zero(d, os, %s, %s, %s, hl)" % (k, hk, hq)
        zero = chain(U, [(b4([byts[i], Z, Z, Z]), None), ("U32.and(%s, 255)" % rd, p1), ("U32.and(%s, 255)" % rdw, p2),
                         ("Pk.M.byte(d, %s, %s)" % (T, k), p3), ("0", p4)])
        eqs.append("Ob.b0z(%s, %s)" % (byts[i], zero))
    pf = trans(U, w, b4(byts), b4(target), "By.split(%s)" % w, "Ob.b4c(%s)" % ", ".join(byts + target + eqs))
    return target, pf


out = []
w = out.append
w("""# inflate's four-byte write (generated by proof/gen_iw.py; do not edit).
# inf_word at byte n = c + 4 Q of the packed output appends the word's four
# bytes, low first: one lemma per offset c, and iw.ok picks it.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt
""")

for c in range(4):
    Sv = [0, 8, 16, 24][c]
    Vt = b4(V)
    # code side
    Xc = ('or', ('var', W, None, None), ('shl', ('b4', V), Sv, "U32.to_nat(%d)" % Sv))
    # model side chain
    states = []  # (tree term, proof nested == tree)
    nested = T
    st = None   # ('q', Xexpr) or ('q1', Xexpr, Yexpr)
    proofs = []
    Wv = ('var', W, None, None)
    W1v = ('var', W1, None, None)
    for j in range(4):
        m = c + j
        q = qof(m)
        r = m % 4
        A = "U32.and(%s, 255)" % Bs[j]
        Aexpr = ('and255', ('b4', [V[j], Z, Z, Z]))
        S_e = ('shl', Aexpr, 8 * r, shift(r))
        S_t = txt(S_e)
        new_nested = "Pk.M.put(d, %s, %s, %s)" % (nested, K(m), A)
        if st is None:
            cur = T
            tree = "Arr.AR.A.put(d, %s, Q, U32.or(%s, %s))" % (T, W, S_t)
            step = "Ob.mput.eq(d, %s, %s, Q, %dn, %s, %s, %s)" % (T, K(m), r, A, q4lem(m), r4lem(m))
            nst = ('q', ('or', Wv, S_e))
        elif st[0] == 'q' and q == "Q":
            X = txt(st[1])
            cur = "Arr.AR.A.put(d, %s, Q, %s)" % (T, X)
            mid = "Arr.AR.A.put(d, %s, Q, U32.or(Arr.AR.A.at(d, %s, Q), %s))" % (cur, cur, S_t)
            tree = "Arr.AR.A.put(d, %s, Q, U32.or(%s, %s))" % (T, X, S_t)
            step = trans(BT, "Pk.M.put(d, %s, %s, %s)" % (cur, K(m), A), mid, tree,
                         "Ob.mput.eq(d, %s, %s, Q, %dn, %s, %s, %s)" % (cur, K(m), r, A, q4lem(m), r4lem(m)),
                         "Ob.mput.merge(d, %s, Q, %s, %s, hT)" % (T, X, S_t))
            nst = ('q', ('or', st[1], S_e))
        elif st[0] == 'q':
            X = txt(st[1])
            cur = "Arr.AR.A.put(d, %s, Q, %s)" % (T, X)
            mid = "Arr.AR.A.put(d, %s, 1n+Q, U32.or(Arr.AR.A.at(d, %s, 1n+Q), %s))" % (cur, cur, S_t)
            tree = "Arr.AR.A.put(d, %s, 1n+Q, U32.or(%s, %s))" % (cur, W1, S_t)
            step = trans(BT, "Pk.M.put(d, %s, %s, %s)" % (cur, K(m), A), mid, tree,
                         "Ob.mput.eq(d, %s, %s, 1n+Q, %dn, %s, %s, %s)" % (cur, K(m), r, A, q4lem(m), r4lem(m)),
                         "Ob.mput.next(d, %s, Q, %s, %s, hT, hQ0, hQ1)" % (T, X, S_t))
            nst = ('q1', st[1], ('or', W1v, S_e))
        else:
            X = txt(st[1])
            Y = txt(st[2])
            base = "Arr.AR.A.put(d, %s, Q, %s)" % (T, X)
            cur = "Arr.AR.A.put(d, %s, 1n+Q, %s)" % (base, Y)
            mid = "Arr.AR.A.put(d, %s, 1n+Q, U32.or(Arr.AR.A.at(d, %s, 1n+Q), %s))" % (cur, cur, S_t)
            tree = "Arr.AR.A.put(d, %s, 1n+Q, U32.or(%s, %s))" % (base, Y, S_t)
            step = trans(BT, "Pk.M.put(d, %s, %s, %s)" % (cur, K(m), A), mid, tree,
                         "Ob.mput.eq(d, %s, %s, 1n+Q, %dn, %s, %s, %s)" % (cur, K(m), r, A, q4lem(m), r4lem(m)),
                         "Ob.mput.merge(d, %s, 1n+Q, %s, %s, Arr.AR.perf.put(d, %s, Q, %s, hT))" % (base, Y, S_t, T, X))
            nst = ('q1', st[1], ('or', st[2], S_e))
        if st is None:
            proof = step
        else:
            proof = trans(BT, new_nested, "Pk.M.put(d, %s, %s, %s)" % (cur, K(m), A), tree,
                          cong(BT, BT, "z => Pk.M.put(d, z, %s, %s)" % (K(m), A), nested, cur, proofs[-1][1]), step)
        proofs.append((tree, proof))
        nested = new_nested
        st = nst
    model_tree, model_pf = proofs[-1]
    # word forms
    wbytes, wpf = word_form(c, 0)
    Wn = ('var', W, wbytes, wpf)

    def subst(e):
        if e[0] == 'var':
            return Wn if e[1] == W else W1n
        if e[0] in ('shl', 'shr'):
            return (e[0], subst(e[1]), e[2], e[3])
        if e[0] == 'or':
            return ('or', subst(e[1]), subst(e[2]))
        if e[0] == 'and255':
            return ('and255', subst(e[1]))
        return e
    if c:
        w1bytes, w1pf = word_form(c, 1)
        W1n = ('var', W1, w1bytes, w1pf)
    else:
        W1n = None
    Xm = subst(st[1])
    Xcs = subst(Xc)
    ex = eq(Xm, Xcs)
    shift_code = "U32.to_nat(%d)" % Sv
    params = ("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, "
              "+v0: Word(8n), +v1: Word(8n), +v2: Word(8n), +v3: Word(8n), +Q: Nat, "
              "+hn: {Pk.lenn(os) == %dn+Ob.dd(Q) : Nat}, +hQ: {U32.to_nat(U32.shrn(pos, 2n)) == Q : Nat}, +hS: {U32.shln(U32.and(pos, 3), 3n) == %d : U32}, "
              "+hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +hQ0: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hQ1: {Nat.is_lt(1n+Q, Arr.AR.P2(d)) == True{} : Bool}, +h1B: {Nat.is_lt(1n+Q, Lk.Bd(d)) == True{} : Bool}") % (c, Sv)
    tgt = "Pk.packr(d, Con{%s, Con{%s, Con{%s, Con{%s, os}}}})" % (Bs[3], Bs[2], Bs[1], Bs[0])
    G = "Pk.M.put(d, Pk.M.put(d, Pk.M.put(d, Pk.M.put(d, %s, Pk.lenn(os), U32.and(%s, 255)), 1n+Pk.lenn(os), U32.and(%s, 255)), 2n+Pk.lenn(os), U32.and(%s, 255)), 3n+Pk.lenn(os), U32.and(%s, 255))" % (T, Bs[0], Bs[1], Bs[2], Bs[3])
    Gn = "Pk.M.put(d, Pk.M.put(d, Pk.M.put(d, Pk.M.put(d, %s, n, U32.and(%s, 255)), 1n+n, U32.and(%s, 255)), 2n+n, U32.and(%s, 255)), 3n+n, U32.and(%s, 255))" % (T, Bs[0], Bs[1], Bs[2], Bs[3])
    Gc = Gn.replace("1n+n", "1n+%dn+Ob.dd(Q)" % c).replace("2n+n", "2n+%dn+Ob.dd(Q)" % c).replace("3n+n", "3n+%dn+Ob.dd(Q)" % c).replace(", n, ", ", %dn+Ob.dd(Q), " % c)
    e_n = cong("Nat", BT, "n => " + Gn, "Pk.lenn(os)", "%dn+Ob.dd(Q)" % c, "hn")
    # model: packr == G(lenn) == G(c + dd Q) == nested chain == model_tree
    model_full = trans(BT, tgt, Gc, model_tree, trans(BT, tgt, G, Gc, "{==}", e_n), model_pf)
    Xc_t = txt(Xc)
    if c == 0:
        code_tree = "Arr.AR.A.put(d, %s, Q, %s)" % (T, Xc_t)
        m_x = txt(st[1])
        tree_eq = cong(U, BT, "x => Arr.AR.A.put(d, %s, Q, x)" % T, m_x, Xc_t, ex)
        code_pf = "Ob.iw.code(d, hd, %s, hT, pos, %s, Q, hQ, hQ0, %d, hS)" % (T, Vt, Sv)
        body = """  +hT = Pk.packr.perf(d, os)
  Equal.trans(Array<U32>, D.inf_word(Arr.AR.toArr(%(T)s), pos, %(V)s), Arr.AR.toArr(%(code)s), Arr.AR.toArr(%(tgt)s),
    %(codepf)s,
    Equal.cong(%(BT)s, Array<U32>, t => Arr.AR.toArr(t), %(code)s, %(tgt)s, Equal.sym(%(BT)s, %(tgt)s, %(code)s, Equal.trans(%(BT)s, %(tgt)s, %(mt)s, %(code)s, %(mf)s, %(teq)s))))
""" % dict(T=T, V=Vt, code=code_tree, tgt=tgt, codepf=code_pf, BT=BT, mt=model_tree, mf=model_full, teq=tree_eq)
    else:
        Yc = ('shr', ('b4', V), 32 - Sv, "U32.to_nat(%d)" % (32 - Sv))
        Ym = subst(st[2])
        ey = eq(Ym, Yc)
        Yc_t = txt(Yc)
        Xm_t = txt(st[1])
        Ym_t = txt(st[2])
        code_tree = "Arr.AR.A.put(d, Arr.AR.A.put(d, %s, Q, %s), 1n+Q, %s)" % (T, Xc_t, Yc_t)
        t1 = "Arr.AR.A.put(d, Arr.AR.A.put(d, %s, Q, %s), 1n+Q, %s)" % (T, Xc_t, Ym_t)
        tree_eq = trans(BT, model_tree, t1, code_tree,
                        cong(U, BT, "x => Arr.AR.A.put(d, Arr.AR.A.put(d, %s, Q, x), 1n+Q, %s)" % (T, Ym_t), Xm_t, Xc_t, ex),
                        cong(U, BT, "y => Arr.AR.A.put(d, Arr.AR.A.put(d, %s, Q, %s), 1n+Q, y)" % (T, Xc_t), Ym_t, Yc_t, ey))
        inner = "Arr.AR.A.put(d, %s, Q, %s)" % (T, Xc_t)
        q = "U32.shrn(pos, 2n)"
        hq1 = "Lk.succ.ok(d, h2, %s, Q, hQ, h1B)" % q
        hi1 = trans("Bool", "Nat.is_lt(U32.to_nat((%s + 1 : U32)), Arr.AR.P2(d))" % q, "Nat.is_lt(1n+Q, Arr.AR.P2(d))", "True{}",
                    cong("Nat", "Bool", "z => Nat.is_lt(z, Arr.AR.P2(d))", "U32.to_nat((%s + 1 : U32))" % q, "1n+Q", "hq1"), "hQ1")
        setok = "Arr.AR.set.ok(d, Arr.AR.toArr(%s), %s, {==}, Arr.AR.perf.put(d, %s, Q, %s, hT), hd, (%s + 1 : U32), %s, %s)" % (inner, inner, T, Xc_t, q, Yc_t, hi1)
        code_pf = trans("Array<U32>", "D.inf_word(Arr.AR.toArr(%s), pos, %s)" % (T, Vt),
                        "Array.set(U32, Arr.AR.toArr(%s), (%s + 1 : U32), %s)" % (inner, q, Yc_t),
                        "Arr.AR.toArr(%s)" % code_tree,
                        "Ob.iw.code(d, hd, %s, hT, pos, %s, Q, hQ, hQ0, %d, hS)" % (T, Vt, Sv),
                        trans("Array<U32>", "Array.set(U32, Arr.AR.toArr(%s), (%s + 1 : U32), %s)" % (inner, q, Yc_t),
                              "Arr.AR.toArr(Arr.AR.A.put(d, %s, U32.to_nat((%s + 1 : U32)), %s))" % (inner, q, Yc_t),
                              "Arr.AR.toArr(%s)" % code_tree, setok,
                              cong("Nat", "Array<U32>", "k => Arr.AR.toArr(Arr.AR.A.put(d, %s, k, %s))" % (inner, Yc_t), "U32.to_nat((%s + 1 : U32))" % q, "1n+Q", "hq1")))
        body = """  +hT = Pk.packr.perf(d, os)
  +hq1 = %(hq1)s
  Equal.trans(Array<U32>, D.inf_word(Arr.AR.toArr(%(T)s), pos, %(V)s), Arr.AR.toArr(%(code)s), Arr.AR.toArr(%(tgt)s),
    %(codepf)s,
    Equal.cong(%(BT)s, Array<U32>, t => Arr.AR.toArr(t), %(code)s, %(tgt)s, Equal.sym(%(BT)s, %(tgt)s, %(code)s, Equal.trans(%(BT)s, %(tgt)s, %(mt)s, %(code)s, %(mf)s, %(teq)s))))
""" % dict(T=T, V=Vt, code=code_tree, tgt=tgt, codepf=code_pf, BT=BT, mt=model_tree, mf=model_full, teq=tree_eq, hq1=hq1)
    w("""
# offset %d
def iw%d(%s) -> {D.inf_word(Arr.AR.toArr(%s), pos, %s) == Arr.AR.toArr(%s) : Array<U32>}:
%s""" % (c, c, params, T, Vt, tgt, body))

w("""
def lt.dbl(+x: Nat, +P: Nat, +h: {Nat.is_lt(x, P) == True{} : Bool}) -> {Nat.is_lt(x, Nat.double(P)) == True{} : Bool}:
  match x P:
    case x 0n:
      Nt.nolt0({Nat.is_lt(x, Nat.double(0n)) == True{} : Bool}, x, h)
    case 0n 1n+(+p):
      {==}
    case 1n+(+y) 1n+(+p):
      Arr.V.Lt.succ(y, Nat.double(p), lt.dbl(y, p, h))

def iw.go(+c: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +v0: Word(8n), +v1: Word(8n), +v2: Word(8n), +v3: Word(8n), +Q: Nat, +hc: {Pk.r4(Pk.lenn(os)) == c : Nat}, +hn: {Pk.lenn(os) == Nat.add(c, Ob.dd(Q)) : Nat}, +hQ: {U32.to_nat(U32.shrn(pos, 2n)) == Q : Nat}, +hS: {U32.shln(U32.and(pos, 3), 3n) == U32.shln(Pk.c4(c), 3n) : U32}, +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +hQ0: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hQ1: {Nat.is_lt(1n+Q, Arr.AR.P2(d)) == True{} : Bool}, +h1B: {Nat.is_lt(1n+Q, Lk.Bd(d)) == True{} : Bool}) -> {D.inf_word(Arr.AR.toArr(Pk.packr(d, os)), pos, %(V)s) == Arr.AR.toArr(%(tgt)s) : Array<U32>}:
  match c:
    case 0n:
      iw0(d, hd, h2, os, pos, v0, v1, v2, v3, Q, hn, hQ, hS, hl, hQ0, hQ1, h1B)
    case 1n:
      iw1(d, hd, h2, os, pos, v0, v1, v2, v3, Q, hn, hQ, hS, hl, hQ0, hQ1, h1B)
    case 2n:
      iw2(d, hd, h2, os, pos, v0, v1, v2, v3, Q, hn, hQ, hS, hl, hQ0, hQ1, h1B)
    case 3n:
      iw3(d, hd, h2, os, pos, v0, v1, v2, v3, Q, hn, hQ, hS, hl, hQ0, hQ1, h1B)
    case 4n+(+x):
      Arr.C1.Bool.clash.ft({D.inf_word(Arr.AR.toArr(Pk.packr(d, os)), pos, %(V)s) == Arr.AR.toArr(%(tgt)s) : Array<U32>}, Equal.trans(Bool, False{}, Nat.is_lt(4n+x, 4n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Nt.lt0(x)), Equal.trans(Bool, Nat.is_lt(4n+x, 4n), Nat.is_lt(Pk.r4(Pk.lenn(os)), 4n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4n), 4n+x, Pk.r4(Pk.lenn(os)), Equal.sym(Nat, Pk.r4(Pk.lenn(os)), 4n+x, hc)), Pk.r4.lt(Pk.lenn(os)))))

# inf_word at the end of the packed output appends the word's four bytes
def iw.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +v0: Word(8n), +v1: Word(8n), +v2: Word(8n), +v3: Word(8n), +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hb: {Nat.is_lt(Nat.add(4n, Pk.lenn(os)), Lk.Bd(d)) == True{} : Bool}) -> {D.inf_word(Arr.AR.toArr(Pk.packr(d, os)), pos, %(V)s) == Arr.AR.toArr(%(tgt)s) : Array<U32>}:
  +n = Pk.lenn(os)
  +Q = Pk.q4(n)
  +c = Pk.r4(n)
  +hl = Nt.lt.addr(4n, n, Lk.Bd(d), hb)
  +hQ0 = Pk.q4.lt(n, Arr.AR.P2(d), hl)
  +hQ1 = Pk.q4.lt(4n+n, Arr.AR.P2(d), hb)
  +h1B = lt.dbl(1n+Q, Nat.double(Arr.AR.P2(d)), lt.dbl(1n+Q, Arr.AR.P2(d), hQ1))
  +hQ = Equal.trans(Nat, U32.to_nat(U32.shrn(pos, 2n)), Pk.q4(U32.to_nat(pos)), Q, Pk.idx.q(pos), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(pos), n, hP))
  +hA = Equal.trans(U32, U32.and(pos, 3), Pk.c4(Pk.r4(U32.to_nat(pos))), Pk.c4(c), Pk.idx.r(pos), Equal.cong(Nat, U32, z => Pk.c4(Pk.r4(z)), U32.to_nat(pos), n, hP))
  +hS = Equal.cong(U32, U32, z => U32.shln(z, 3n), U32.and(pos, 3), Pk.c4(c), hA)
  iw.go(c, d, hd, h2, os, pos, v0, v1, v2, v3, Q, {==}, Ob.dec4(n), hQ, hS, hl, hQ0, hQ1, h1B)
""" % dict(V=b4(V), tgt="Pk.packr(d, Con{%s, Con{%s, Con{%s, Con{%s, os}}}})" % (Bs[3], Bs[2], Bs[1], Bs[0])))

# le32_at: the four bytes from J
def le_case(c):
    q = "U32.shrn(j, 2n)"
    Sv = 8 * c
    m = ["By.byte%d(%s)" % (i, W) for i in range(4)] + ["By.byte%d(%s)" % (i, W1) for i in range(4)]
    Wn = ('var', W, m[:4], "By.split(%s)" % W)
    W1n = ('var', W1, m[4:], "By.split(%s)" % W1)
    lo = ('shr', Wn, Sv, "U32.to_nat(%d)" % Sv)
    hi = ('shl', ('shl', W1n, 24 - Sv, "U32.to_nat(%d)" % (24 - Sv)), 8, "8n")
    val = ('or', lo, hi)
    bs, pv = norm(val)
    assert bs == m[c:c + 4], bs
    sp = ["By.byte0(Pk.Sp(os, %s))" % ("J" if i == 0 else "%dn+J" % i) for i in range(4)]
    eqs = []
    for i in range(4):
        k = c + i
        r = k % 4
        wq = W if k < 4 else W1
        qq = "Q" if k < 4 else "1n+Q"
        byts = m[:4] if k < 4 else m[4:]
        kk = K(k)
        Jt = "J" if i == 0 else "%dn+J" % i
        geti = "By.get%d(%s)" % (r, ", ".join(byts))
        rd = "U32.shrn(%s, %dn)" % (b4(byts), 8 * r) if r else b4(byts)
        rdq = "U32.and(U32.shrn(Arr.AR.A.at(d, %s, %s), %s), 255)" % (T, qq, shift(r))
        hqb = "hQ0" if k < 4 else "hQ1"
        hq = trans("Bool", "Nat.is_lt(Pk.q4(%s), Arr.AR.P2(d))" % kk, "Nat.is_lt(%s, Arr.AR.P2(d))" % qq, "True{}",
                   cong("Nat", "Bool", "z => Nat.is_lt(z, Arr.AR.P2(d))", "Pk.q4(%s)" % kk, qq, q4lem(k)), hqb)
        # Sp(os, J + i) == b4(m_k, Z, Z, Z)
        p0 = cong("Nat", U, "z => Pk.Sp(os, z)", Jt, kk, cong("Nat", "Nat", "z => %s" % ("z" if i == 0 else "%dn+z" % i), "J", "%dn+Ob.dd(Q)" % c, "hJ"))
        p1 = sym(U, "Pk.M.byte(d, %s, %s)" % (T, kk), "Pk.Sp(os, %s)" % kk, "Pk.Read(d, os, %s, %s, hl)" % (kk, hq))
        p2 = "Ob.mb.eq(d, %s, %s, %s, %dn, %s, %s)" % (T, kk, qq, r, q4lem(k), r4lem(k))
        p3 = cong(U, U, "z => U32.and(U32.shrn(z, %s), 255)" % shift(r), wq, b4(byts), "By.split(%s)" % wq)
        spk = chain(U, [("Pk.Sp(os, %s)" % Jt, None), ("Pk.Sp(os, %s)" % kk, p0), ("Pk.M.byte(d, %s, %s)" % (T, kk), p1), (rdq, p2),
                        ("U32.and(%s, 255)" % rd, p3), (b4([byts[r], Z, Z, Z]), geti)])
        e = trans("Word(8n)", m[k], "By.byte0(%s)" % b4([byts[r], Z, Z, Z]), sp[i],
                  sym("Word(8n)", "By.byte0(%s)" % b4([byts[r], Z, Z, Z]), m[k], "By.byte0_b4(%s, %s, %s, %s)" % (byts[r], Z, Z, Z)),
                  cong(U, "Word(8n)", "x => By.byte0(x)", b4([byts[r], Z, Z, Z]), "Pk.Sp(os, %s)" % Jt, sym(U, "Pk.Sp(os, %s)" % Jt, b4([byts[r], Z, Z, Z]), spk)))
        eqs.append(e)
    tgt = b4(sp)
    pval = trans(U, txt(val), b4(bs), tgt, pv, "Ob.b4c(%s)" % ", ".join(bs + sp + eqs))
    A = "Arr.AR.toArr(%s)" % T
    hi1 = trans("Bool", "Nat.is_lt(U32.to_nat((%s + 1 : U32)), Arr.AR.P2(d))" % q, "Nat.is_lt(1n+Q, Arr.AR.P2(d))", "True{}",
                cong("Nat", "Bool", "z => Nat.is_lt(z, Arr.AR.P2(d))", "U32.to_nat((%s + 1 : U32))" % q, "1n+Q", "hq1"), "hQ1")
    hi0 = trans("Bool", "Nat.is_lt(U32.to_nat(%s), Arr.AR.P2(d))" % q, "Nat.is_lt(Q, Arr.AR.P2(d))", "True{}",
                cong("Nat", "Bool", "z => Nat.is_lt(z, Arr.AR.P2(d))", "U32.to_nat(%s)" % q, "Q", "hQ"), "hQ0")
    WW = "Arr.AR.A.at(d, %s, U32.to_nat(%s))" % (T, q)
    WW1 = "Arr.AR.A.at(d, %s, U32.to_nat((%s + 1 : U32)))" % (T, q)
    f_lo = "z => Words.w4_lo(Array.get(U32, %s, %s), %s, z)" % (A, q, q)
    st0 = "Words.w4_lo(Array.get(U32, %s, %s), %s, U32.shln(U32.and(j, 3), 3n))" % (A, q, q)
    st1 = "Words.w4_lo(Array.get(U32, %s, %s), %s, %d)" % (A, q, q, Sv)
    st2 = "Words.w4_lo((%s, %s), %s, %d)" % (A, WW, q, Sv)
    st3 = "Words.w4_hi(Array.get(U32, %s, (%s + 1 : U32)), U32.shrn(%s, U32.to_nat(%d)), %d)" % (A, q, WW, Sv, Sv)
    st4 = "Words.w4_hi((%s, %s), U32.shrn(%s, U32.to_nat(%d)), %d)" % (A, WW1, WW, Sv, Sv)
    fin_raw = "(%s, U32.or(U32.shrn(%s, U32.to_nat(%d)), U32.shln(U32.shln(%s, U32.to_nat(%d)), 8n)))" % (A, WW, Sv, WW1, 24 - Sv)
    fin_q = "(%s, U32.or(U32.shrn(%s, U32.to_nat(%d)), U32.shln(U32.shln(%s, U32.to_nat(%d)), 8n)))" % (A, W, Sv, W1, 24 - Sv)
    PT = "Array<U32> & U32"
    p_a = cong(U, PT, f_lo, "U32.shln(U32.and(j, 3), 3n)", str(Sv), "hS")
    p_b = cong(PT, PT, "r => Words.w4_lo(r, %s, %d)" % (q, Sv), "Array.get(U32, %s, %s)" % (A, q), "(%s, %s)" % (A, WW), "Arr.AR.get.ok(d, %s, %s, {==}, hT, hd, %s, %s)" % (A, T, q, hi0))
    p_c = cong(PT, PT, "r => Words.w4_hi(r, U32.shrn(%s, U32.to_nat(%d)), %d)" % (WW, Sv, Sv), "Array.get(U32, %s, (%s + 1 : U32))" % (A, q), "(%s, %s)" % (A, WW1), "Arr.AR.get.ok(d, %s, %s, {==}, hT, hd, (%s + 1 : U32), %s)" % (A, T, q, hi1))
    p_d = trans(PT, fin_raw, "(%s, U32.or(U32.shrn(%s, U32.to_nat(%d)), U32.shln(U32.shln(%s, U32.to_nat(%d)), 8n)))" % (A, W, Sv, WW1, 24 - Sv), fin_q,
                cong("Nat", PT, "k => (%s, U32.or(U32.shrn(Arr.AR.A.at(d, %s, k), U32.to_nat(%d)), U32.shln(U32.shln(%s, U32.to_nat(%d)), 8n)))" % (A, T, Sv, WW1, 24 - Sv), "U32.to_nat(%s)" % q, "Q", "hQ"),
                cong("Nat", PT, "k => (%s, U32.or(U32.shrn(%s, U32.to_nat(%d)), U32.shln(U32.shln(Arr.AR.A.at(d, %s, k), U32.to_nat(%d)), 8n)))" % (A, W, Sv, T, 24 - Sv), "U32.to_nat((%s + 1 : U32))" % q, "1n+Q", "hq1"))
    p_e = cong(U, PT, "x => (%s, x)" % A, txt(val), tgt, pval)
    full = chain(PT, [(st0, None), (st1, p_a), (st2, p_b), (st3, "{==}"), (st4, p_c), (fin_raw, "{==}"), (fin_q, p_d), ("(%s, %s)" % (A, tgt), p_e)])
    params = ("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +j: U32, +J: Nat, +Q: Nat, "
              "+hJ: {J == %dn+Ob.dd(Q) : Nat}, +hQ: {U32.to_nat(U32.shrn(j, 2n)) == Q : Nat}, +hS: {U32.shln(U32.and(j, 3), 3n) == %d : U32}, "
              "+hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +hQ0: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hQ1: {Nat.is_lt(1n+Q, Arr.AR.P2(d)) == True{} : Bool}, +h1B: {Nat.is_lt(1n+Q, Lk.Bd(d)) == True{} : Bool}") % (c, Sv)
    return """
def le%d(%s) -> {Words.le32_at(%s, j) == (%s, %s) : Array<U32> & U32}:
  +hT = Pk.packr.perf(d, os)
  +hq1 = Lk.succ.ok(d, h2, U32.shrn(j, 2n), Q, hQ, h1B)
  %s
""" % (c, params, A, A, tgt, full)


for c in range(4):
    w(le_case(c))

LEV = b4(["By.byte0(Pk.Sp(os, %s))" % ("J" if i == 0 else "%dn+J" % i) for i in range(4)])
w("""
def le.go(+c: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +j: U32, +J: Nat, +Q: Nat, +hc: {Pk.r4(J) == c : Nat}, +hJ: {J == Nat.add(c, Ob.dd(Q)) : Nat}, +hQ: {U32.to_nat(U32.shrn(j, 2n)) == Q : Nat}, +hS: {U32.shln(U32.and(j, 3), 3n) == U32.shln(Pk.c4(c), 3n) : U32}, +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +hQ0: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +hQ1: {Nat.is_lt(1n+Q, Arr.AR.P2(d)) == True{} : Bool}, +h1B: {Nat.is_lt(1n+Q, Lk.Bd(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(Pk.packr(d, os)), j) == (Arr.AR.toArr(Pk.packr(d, os)), %(V)s) : Array<U32> & U32}:
  match c:
    case 0n:
      le0(d, hd, h2, os, j, J, Q, hJ, hQ, hS, hl, hQ0, hQ1, h1B)
    case 1n:
      le1(d, hd, h2, os, j, J, Q, hJ, hQ, hS, hl, hQ0, hQ1, h1B)
    case 2n:
      le2(d, hd, h2, os, j, J, Q, hJ, hQ, hS, hl, hQ0, hQ1, h1B)
    case 3n:
      le3(d, hd, h2, os, j, J, Q, hJ, hQ, hS, hl, hQ0, hQ1, h1B)
    case 4n+(+x):
      Arr.C1.Bool.clash.ft({Words.le32_at(Arr.AR.toArr(Pk.packr(d, os)), j) == (Arr.AR.toArr(Pk.packr(d, os)), %(V)s) : Array<U32> & U32}, Equal.trans(Bool, False{}, Nat.is_lt(4n+x, 4n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Nt.lt0(x)), Equal.trans(Bool, Nat.is_lt(4n+x, 4n), Nat.is_lt(Pk.r4(J), 4n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4n), 4n+x, Pk.r4(J), Equal.sym(Nat, Pk.r4(J), 4n+x, hc)), Pk.r4.lt(J))))

# the four bytes from j of a packed list, low first
def le.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, J), Lk.Bd(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(Pk.packr(d, os)), j) == (Arr.AR.toArr(Pk.packr(d, os)), %(V)s) : Array<U32> & U32}:
  +Q = Pk.q4(J)
  +c = Pk.r4(J)
  +hJl = Nt.lt.addr(4n, J, Lk.Bd(d), hb)
  +hQ0 = Pk.q4.lt(J, Arr.AR.P2(d), hJl)
  +hQ1 = Pk.q4.lt(4n+J, Arr.AR.P2(d), hb)
  +h1B = lt.dbl(1n+Q, Nat.double(Arr.AR.P2(d)), lt.dbl(1n+Q, Arr.AR.P2(d), hQ1))
  +hQ = Equal.trans(Nat, U32.to_nat(U32.shrn(j, 2n)), Pk.q4(U32.to_nat(j)), Q, Pk.idx.q(j), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(j), J, hj))
  +hA = Equal.trans(U32, U32.and(j, 3), Pk.c4(Pk.r4(U32.to_nat(j))), Pk.c4(c), Pk.idx.r(j), Equal.cong(Nat, U32, z => Pk.c4(Pk.r4(z)), U32.to_nat(j), J, hj))
  +hS = Equal.cong(U32, U32, z => U32.shln(z, 3n), U32.and(j, 3), Pk.c4(c), hA)
  le.go(c, d, hd, h2, os, j, J, Q, {==}, Ob.dec4(J), hQ, hS, hl, hQ0, hQ1, h1B)
""" % dict(V=LEV))

print("".join(out), end="")
