#!/usr/bin/env python3
"""Writes into proof/wtree.bend the lemmas WT0..WT3: four byte puts at
positions n..n+3 (n at byte r of word q) equal the code's word puts. They
replace the part from "# the model's four byte puts" up to the hand-written
tail ("# ow_split on a mirrored array"); the rest of the file is hand-written.

    python3 proof/gen_wtree.py   (run from deflate/)
"""
Z = "Word.zero(8n)"


def b4(l):
    return "By.b4(%s, %s, %s, %s)" % tuple(l)


def at(t, k):
    return "Arr.AR.A.at(d, %s, %s)" % (t, k)


def put(t, k, x):
    return "Arr.AR.A.put(d, %s, %s, %s)" % (t, k, x)


def shl(b, s):
    return "U32.shln(%s, sh(%dn))" % (b, s)


def bv(i):
    return "Sk.bv(By.byte%d(v))" % i


POS = ["n", "1n+n", "2n+n", "3n+n"]
V = ["By.byte%d(v)" % i for i in range(4)]
out = []
out.append("""
# the model's four byte puts and the code's word puts
def Mw(+d: Nat, +T: Arr.D.BT, +n: Nat, +v: U32) -> Arr.D.BT:
  Pk.M.put(d, Pk.M.put(d, Pk.M.put(d, Pk.M.put(d, T, n, Sk.bv(By.byte0(v))), 1n+n, Sk.bv(By.byte1(v))), 2n+n, Sk.bv(By.byte2(v))), 3n+n, Sk.bv(By.byte3(v)))

def RWs(+d: Nat, +t: Arr.D.BT, +q: Nat, +v: U32, +s: U32, c: Bool) -> Arr.D.BT:
  match c:
    case True{}:
      Arr.AR.A.put(d, t, 1n+q, U32.shrn(v, U32.to_nat(U32.sub(32, s))))
    case False{}:
      t

def RW(+d: Nat, +T: Arr.D.BT, +q: Nat, +r: Nat, +v: U32) -> Arr.D.BT:
  RWs(d, Arr.AR.A.put(d, T, q, U32.or(Arr.AR.A.at(d, T, q), U32.shln(v, sh(r)))), q, v, U32.shln(Pk.c4(r), 3n), U32.is_ne(U32.shln(Pk.c4(r), 3n), 0))
""")
for r in range(4):
    Q = []
    R = []
    for i in range(4):
        k = r + i
        Q.append("q" if k < 4 else "1n+q")
        R.append(k if k < 4 else k - 4)
    eqs = ["eq"]
    ers = ["er"]
    for i in range(3):
        eqs.append("qsucc(%s, %s, %dn, %s, %s)" % (POS[i], Q[i], R[i], eqs[i], ers[i]))
        ers.append("rsucc(%s, %dn, %s)" % (POS[i], R[i], ers[i]))
    E = []
    C = []
    pf = []
    X = None
    Y = None
    e_prev = "T"
    c_prev = "T"
    pf_prev = None
    for i in range(4):
        b = bv(i)
        e = "Pk.M.put(d, %s, %s, %s)" % (e_prev, POS[i], b)
        mid = "Pk.M.put_at(d, %s, %s, %dn, %s)" % (c_prev, Q[i], R[i], b)
        mp = "MPq(d, %s, %s, %s, %dn, %s, %s, %s)" % (c_prev, POS[i], Q[i], R[i], b, eqs[i], ers[i])
        if i == 0:
            X = "U32.or(%s, %s)" % (at("T", "q"), shl(b, R[i]))
            c = put("T", "q", X)
            K = "{==}"
        elif Q[i] == "q":
            K = "PP(d, T, q, %s, %dn, %s, h)" % (X, R[i], b)
            X = "U32.or(%s, %s)" % (X, shl(b, R[i]))
            c = put("T", "q", X)
        elif Y is None:
            K = "PO(d, T, q, %s, 0n, %s, h, hq, hq1)" % (X, b)
            Y = "U32.or(%s, %s)" % (at("T", "1n+q"), shl(b, 0))
            c = put(put("T", "q", X), "1n+q", Y)
        else:
            K = "PP(d, %s, 1n+q, %s, %dn, %s, Arr.AR.perf.put(d, T, q, %s, h))" % (put("T", "q", X), Y, R[i], b, X)
            Y = "U32.or(%s, %s)" % (Y, shl(b, R[i]))
            c = put(put("T", "q", X), "1n+q", Y)
        step = "Equal.trans(Arr.D.BT, %s, %s, %s, %s, %s)" % ("Pk.M.put(d, %s, %s, %s)" % (c_prev, POS[i], b), mid, c, mp, K)
        if i == 0:
            p = step
        else:
            cg = "Equal.cong(Arr.D.BT, Arr.D.BT, z => Pk.M.put(d, z, %s, %s), %s, %s, %s)" % (POS[i], b, e_prev, c_prev, pf_prev)
            p = "Equal.trans(Arr.D.BT, %s, %s, %s, %s, %s)" % (e, "Pk.M.put(d, %s, %s, %s)" % (c_prev, POS[i], b), c, cg, step)
        e_prev, c_prev, pf_prev = e, c, p
    # values
    A = at("T", "q")
    ws = ["By.byte%d(%s)" % (i, A) for i in range(r)]
    Wb = b4(ws + [Z] * (4 - r))
    Xreal = "U32.or(%s, %s)" % (A, "U32.shln(v, sh(%dn))" % r)
    motX = "z => " + X.replace(A, "z", 1)
    XW = X.replace(A, Wb, 1)
    vx = "Wd.VX%d(%s)" % (r, ", ".join(ws + V))
    mid = "U32.or(%s, U32.shln(%s, sh(%dn)))" % (Wb, b4(V), r)
    c2 = ("Equal.trans(U32, %s, %s, %s, Equal.cong(U32, U32, z => U32.or(z, U32.shln(%s, sh(%dn))), %s, %s, Equal.sym(U32, %s, %s, hW)), "
          "Equal.cong(U32, U32, z => U32.or(%s, U32.shln(z, sh(%dn))), %s, v, Equal.sym(U32, v, %s, By.split(v))))") % (
        mid, "U32.or(%s, U32.shln(%s, sh(%dn)))" % (A, b4(V), r), Xreal, b4(V), r, Wb, A, A, Wb, A, r, b4(V), b4(V))
    valX = "Equal.trans(U32, %s, %s, %s, Equal.cong(U32, U32, %s, %s, %s, hW), Equal.trans(U32, %s, %s, %s, %s, %s))" % (
        X, XW, Xreal, motX, A, Wb, XW, mid, Xreal, vx, c2)
    hyps = "+d: Nat, +T: Arr.D.BT, +n: Nat, +q: Nat, +v: U32, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +eq: {Pk.q4(n) == q : Nat}, +er: {Pk.r4(n) == %dn : Nat}, +hq: {Nat.is_lt(q, Arr.AR.P2(d)) == True{} : Bool}" % r
    hyps += ", +hW: {%s == %s : U32}" % (A, Wb)
    if r == 0:
        body = "Equal.trans(Arr.D.BT, Mw(d, T, n, v), %s, %s, %s, Equal.cong(U32, Arr.D.BT, z => %s, %s, %s, %s))" % (
            c_prev, put("T", "q", Xreal), pf_prev, put("T", "q", "z"), X, Xreal, valX)
    else:
        hyps += ", +hq1: {Nat.is_lt(1n+q, Arr.AR.P2(d)) == True{} : Bool}, +hW1: {%s == %s : U32}" % (at("T", "1n+q"), b4([Z] * 4))
        A1 = at("T", "1n+q")
        Z4 = b4([Z] * 4)
        k = 4 - r
        Yreal = "U32.shrn(v, U32.to_nat(U32.sub(32, U32.shln(Pk.c4(%dn), 3n))))" % r
        motY = "z => " + Y.replace(A1, "z", 1)
        YZ = Y.replace(A1, Z4, 1)
        vy = "Wd.VY%d(%s)" % (r, ", ".join(V))
        srb = "U32.shrn(%s, %dn)" % (b4(V), 8 * k)
        c2y = "Equal.cong(U32, U32, z => U32.shrn(z, %dn), %s, v, Equal.sym(U32, v, %s, By.split(v)))" % (8 * k, b4(V), b4(V))
        valY = "Equal.trans(U32, %s, %s, %s, Equal.cong(U32, U32, %s, %s, %s, hW1), Equal.trans(U32, %s, %s, %s, %s, %s))" % (
            Y, YZ, Yreal, motY, A1, Z4, YZ, srb, Yreal, vy, c2y)
        C3 = c_prev
        mid1 = put(put("T", "q", Xreal), "1n+q", Y)
        fin = put(put("T", "q", Xreal), "1n+q", Yreal)
        body = ("Equal.trans(Arr.D.BT, Mw(d, T, n, v), %s, %s, %s, Equal.trans(Arr.D.BT, %s, %s, %s, "
                "Equal.cong(U32, Arr.D.BT, z => %s, %s, %s, %s), Equal.cong(U32, Arr.D.BT, z => %s, %s, %s, %s)))") % (
            C3, fin, pf_prev, C3, mid1, fin,
            put(put("T", "q", "z"), "1n+q", Y), X, Xreal, valX,
            put(put("T", "q", Xreal), "1n+q", "z"), Y, Yreal, valY)
    out.append("""
# the word v written at byte %d of word q
def WT%d(%s) -> {Mw(d, T, n, v) == RW(d, T, q, %dn, v) : Arr.D.BT}:
  %s
""" % (r, r, hyps, r, body))
G = "".join(out)
f = open("proof/wtree.bend").read()
a = f.rfind("\n", 0, f.index("# the model's four byte puts"))
b = f.index("\n# ow_split on a mirrored array")
open("proof/wtree.bend", "w").write(f[:a] + G + f[b:])
