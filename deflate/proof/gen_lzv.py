import sys
X="S.kend(B, ks)"
def cs(fuel, th="th", tp="tp", fin="False{}"):
    return [f"Nat.is_eq(U32.to_nat(i), 1n+{X})", f"S.kv(d, t, B, ks)", "Nat.is_lt(2n, U32.to_nat(bl))",
     f"C.valid(d, t, {X}, 258n, bl, bd)", f"Nat.is_lt(Nat.add({X}, U32.to_nat(bl)), 1n+N)",
     f"C.tle(1n+{X}, {th})", f"C.tle(1n+{X}, {tp})", f"Arr.AR.perf(17n, {th})", f"Arr.AR.perf(15n, {tp})",
     "Arr.AR.perf(4n, ob)", "Nat.is_lt(U32.to_nat(S.mnt(ks)), 1n+K)", "Nat.is_lt(0n, U32.to_nat(left))",
     f"Nat.is_lt(U32.to_nat(left), {fuel})", f"Bool.not({fin})"]
def nest(c):
    return c[0] if len(c)==1 else f"Bool.and({c[0]}, {nest(c[1:])})"
def mk(c, ps):
    if len(c)==1: return ps[0]
    return f"Arr.BP.and.mk({c[0]}, {nest(c[1:])}, {ps[0]}, {mk(c[1:], ps[1:])})"
def ext(c, h, ind, want, pre="c"):
    # emit lets c1..c14 (1-based) for those in want
    out=[]; cur=h
    for k in range(len(c)-1):
        nm=f"{pre}{k+1}"
        if (k+1) in want: out.append(f"{ind}+{nm} = Arr.BP.and.l({c[k]}, {nest(c[k+1:])}, {cur})")
        out.append(f"{ind}+{pre}r{k+1} = Arr.BP.and.r({c[k]}, {nest(c[k+1:])}, {cur})")
        cur=f"{pre}r{k+1}"
    if len(c) in want: out.append(f"{ind}+{pre}{len(c)} = {cur}")
    return "\n".join(out)

CTXP=("+d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +B: Nat, +N: Nat, +K: Nat, +Db: Nat, "
 "+h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, "
 "+hE: {Nat.is_lt(E, 31n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, "
 "+hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool}, "
 "+heK: {U32.to_nat(32760) == K : Nat}, +hKD: {Nat.is_lt(1n+Nat.double(K), Arr.AR.P2(1n+E)) == True{} : Bool}")
CTXA="d, E, t, n, ch, nice, B, N, K, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, heK, hKD"
def GOAL(f, r): return f"Bool.and(Z.blc({f}, d, 1n+E, t, n, ch, nice, {r}), lcg(d, t, B, N, K, Z.mlc({f}, d, t, n, ch, nice, {r})))"
def IHT(p): return f"@r2:Z.MC -> {{linv(d, t, B, N, K, {p}, r2) == True{{}} : Bool}} -> {{{GOAL(p, 'r2')} == True{{}} : Bool}}"
TS="S.TS{ks, ob, mk}"
ST0=f"Z.MC{{T.MT{{th, tp}}, {TS}, i, bl, bd, left, False{{}}}}"
def HINV(th="th", tp="tp"): return f"+hinv: {{linv(d, t, B, N, K, 1n+p, Z.MC{{T.MT{{{th}, {tp}}}, {TS}, i, bl, bd, left, False{{}}}}) == True{{}} : Bool}}"
def T3(A, R):  # and(and(A, blc(p,R)), lcg(mlc(p,R)))
    return f"Bool.and(Bool.and({A}, Z.blc(p, d, 1n+E, t, n, ch, nice, {R})), lcg(d, t, B, N, K, Z.mlc(p, d, t, n, ch, nice, {R})))"
def BL3(R): return f"Z.blc(p, d, 1n+E, t, n, ch, nice, {R})"
def LG3(R): return f"lcg(d, t, B, N, K, Z.mlc(p, d, t, n, ch, nice, {R}))"

o=[]
w=o.append
c0=cs("fuel", fin="fin")
w(f"""
# The invariant of the lookahead chain
# ------------------------------------

# at a state whose match (bl, bd) starts at X = kend(B, ks) = i - 1
def linv(+d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +K: Nat, +fuel: Nat, r: Z.MC) -> Bool:
  match r:
    case Z.MC{{tb, s, +i, +bl, +bd, +left, fin}}:
      match tb:
        case T.MT{{+th, +tp}}:
          match s:
            case S.TS{{+ks, +ob, +mk}}:
              {nest(c0)}

# at its end: fin, the match token appended and valid, the position after it
def lcg(+d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +K: Nat, r: Z.MC) -> Bool:
  match r:
    case Z.MC{{+tb, s, +i, +bl, +bd, left, fin}}:
      match s:
        case S.TS{{+ks, +ob, +mk}}:
          Bool.and(fin, Bool.and(S.kv(d, t, B, Con{{P.TMC{{bl, bd}}, ks}}), Bool.and(Nat.is_eq(S.kend(B, Con{{P.TMC{{bl, bd}}, ks}}), U32.to_nat(i)), Bool.and(T.tle2(U32.to_nat(i), tb), Bool.and(Nat.is_lt(U32.to_nat(S.mnt(ks)), 1n+K), Bool.and(Arr.AR.perf(4n, ob), Bool.and(Nat.is_lt(U32.to_nat(i), 1n+N), P.mperf(tb))))))))

def asc(+A: Bool, +Bt: Bool, +Lg: Bool, +ha: {{A == True{{}} : Bool}}, +hb: {{Bool.and(Bt, Lg) == True{{}} : Bool}}) -> {{Bool.and(Bool.and(A, Bt), Lg) == True{{}} : Bool}}:
  Arr.BP.and.mk(Bool.and(A, Bt), Lg, Arr.BP.and.mk(A, Bt, ha, Arr.BP.and.l(Bt, Lg, hb)), Arr.BP.and.r(Bt, Lg, hb))

def asc3(+W: Bool, +A: Bool, +Bt: Bool, +Lg: Bool, +hw: {{W == True{{}} : Bool}}, +h: {{Bool.and(Bool.and(A, Bt), Lg) == True{{}} : Bool}}) -> {{Bool.and(Bool.and(Bool.and(W, A), Bt), Lg) == True{{}} : Bool}}:
  +l1 = Arr.BP.and.l(Bool.and(A, Bt), Lg, h)
  Arr.BP.and.mk(Bool.and(Bool.and(W, A), Bt), Lg, Arr.BP.and.mk(Bool.and(W, A), Bt, Arr.BP.and.mk(W, A, hw, Arr.BP.and.l(A, Bt, l1)), Arr.BP.and.r(A, Bt, l1)), Arr.BP.and.r(Bool.and(A, Bt), Lg, h))

# a finished state stays as it is
def FT(p: Nat, +d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +B: Nat, +N: Nat, +K: Nat, +tb: T.MT, +s: S.TS, +i: U32, +bl: U32, +bd: U32, +left: U32, +hg: {{lcg(d, t, B, N, K, Z.MC{{tb, s, i, bl, bd, left, True{{}}}}) == True{{}} : Bool}}) -> {{{GOAL('p', 'Z.MC{tb, s, i, bl, bd, left, True{}}')} == True{{}} : Bool}}:
  match p:
    case 0n:
      hg
    case 1n+q:
      hg

def xb(X: Nat, +BL: Nat, h: {{Nat.is_lt(2n, BL) == True{{}} : Bool}}) -> {{Nat.is_lt(2n+X, Nat.add(X, BL)) == True{{}} : Bool}}:
  match X:
    case 0n:
      h
    case 1n+x:
      xb(x, BL, h)

def lt.le(b: Nat, c: Nat, +a: Nat, h1: {{Nat.is_lt(a, b) == True{{}} : Bool}}, h2: {{Nat.is_lt(b, 1n+c) == True{{}} : Bool}}) -> {{Nat.is_lt(a, c) == True{{}} : Bool}}:
  match b c:
    case 0n c0:
      L.lt0.no({{Nat.is_lt(a, c0) == True{{}} : Bool}}, a, h1)
    case 1n+q 0n:
      L.lt0.no({{Nat.is_lt(a, 0n) == True{{}} : Bool}}, q, h2)
    case 1n+q 1n+r:
      ltle.s(a, q, r, h1, h2)

def ltle.s(a: Nat, q: Nat, r: Nat, h1: {{Nat.is_lt(a, 1n+q) == True{{}} : Bool}}, h2: {{Nat.is_lt(q, 1n+r) == True{{}} : Bool}}) -> {{Nat.is_lt(a, 1n+r) == True{{}} : Bool}}:
  L.le.lt(a, q, 1n+r, h1, h2)

def subl(X: Nat, h: {{Nat.is_lt(0n, X) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.sub(X, 1n), X) == True{{}} : Bool}}:
  match X:
    case 0n:
      C.clash.ft({{Nat.is_lt(Nat.sub(0n, 1n), 0n) == True{{}} : Bool}}, h)
    case 1n+q:
      Equal.trans(Bool, Nat.is_lt(Nat.sub(q, 0n), 1n+q), Nat.is_lt(q, 1n+q), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+q), Nat.sub(q, 0n), q, C.sub0(q)), L.lt.self(q))

def subp(X: Nat, +p: Nat, h0: {{Nat.is_lt(0n, X) == True{{}} : Bool}}, h: {{Nat.is_lt(X, 1n+p) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.sub(X, 1n), p) == True{{}} : Bool}}:
  match X:
    case 0n:
      C.clash.ft({{Nat.is_lt(Nat.sub(0n, 1n), p) == True{{}} : Bool}}, h0)
    case 1n+q:
      Equal.trans(Bool, Nat.is_lt(Nat.sub(q, 0n), p), Nat.is_lt(q, p), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, p), Nat.sub(q, 0n), q, C.sub0(q)), h)

def pos1(X: Nat, h: {{Nat.is_lt(1n, X) == True{{}} : Bool}}) -> {{Nat.is_lt(0n, Nat.sub(X, 1n)) == True{{}} : Bool}}:
  match X:
    case 0n:
      C.clash.ft({{Nat.is_lt(0n, Nat.sub(0n, 1n)) == True{{}} : Bool}}, h)
    case 1n+q:
      Equal.trans(Bool, Nat.is_lt(0n, Nat.sub(q, 0n)), Nat.is_lt(0n, q), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Nat.sub(q, 0n), q, C.sub0(q)), h)

def kd(K: Nat) -> {{Nat.is_lt(K, 1n+Nat.double(K)) == True{{}} : Bool}}:
  match K:
    case 0n:
      {{==}}
    case 1n+k:
      L.lt.succ(k, 1n+Nat.double(k), kd(k))

# 2 + Y below Q from Y <= N, 3 + N < Q
def p2l(+Y: Nat, +N: Nat, +Q: Nat, +hY: {{Nat.is_lt(Y, 1n+N) == True{{}} : Bool}}, +hQ: {{Nat.is_lt(3n+N, Q) == True{{}} : Bool}}) -> {{Nat.is_lt(2n+Y, Q) == True{{}} : Bool}}:
  L.le.lt(2n+Y, 2n+N, Q, hY, L.lt.pred(2n+N, Q, hQ))

def p1l(+Y: Nat, +N: Nat, +Q: Nat, +hY: {{Nat.is_lt(Y, 1n+N) == True{{}} : Bool}}, +hQ: {{Nat.is_lt(3n+N, Q) == True{{}} : Bool}}) -> {{Nat.is_lt(1n+Y, Q) == True{{}} : Bool}}:
  L.lt.pred(1n+Y, Q, p2l(Y, N, Q, hY, hQ))

# a finished match at X ending at X + bl
def LGF(+d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +K: Nat, +tb: T.MT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +bl: U32, +bd: U32, +left: U32,
    +eJ: {{U32.to_nat(i) == Nat.add({X}, U32.to_nat(bl)) : Nat}}, +c2: {{S.kv(d, t, B, ks) == True{{}} : Bool}}, +c3: {{Nat.is_lt(2n, U32.to_nat(bl)) == True{{}} : Bool}}, +c4: {{C.valid(d, t, {X}, 258n, bl, bd) == True{{}} : Bool}},
    +c5: {{Nat.is_lt(Nat.add({X}, U32.to_nat(bl)), 1n+N) == True{{}} : Bool}}, +ht2: {{T.tle2(Nat.add({X}, U32.to_nat(bl)), tb) == True{{}} : Bool}},
    +c11: {{Nat.is_lt(U32.to_nat(S.mnt(ks)), 1n+K) == True{{}} : Bool}}, +c10: {{Arr.AR.perf(4n, ob) == True{{}} : Bool}}, +hpf: {{P.mperf(tb) == True{{}} : Bool}})
    -> {{lcg(d, t, B, N, K, Z.MC{{tb, {TS}, i, bl, bd, left, True{{}}}}) == True{{}} : Bool}}:
  +Y = Nat.add({X}, U32.to_nat(bl))
  +KV = S.kv(d, t, B, Con{{P.TMC{{bl, bd}}, ks}})
  +M8 = Nat.is_lt(U32.to_nat(S.mnt(ks)), 1n+K)
  +hkv = Arr.BP.and.mk(S.kv(d, t, B, ks), Bool.and(Nat.is_lt(2n, U32.to_nat(bl)), C.valid(d, t, {X}, 258n, bl, bd)), c2, Arr.BP.and.mk(Nat.is_lt(2n, U32.to_nat(bl)), C.valid(d, t, {X}, 258n, bl, bd), c3, c4))
  Equal.trans(Bool, Bool.and(KV, Bool.and(Nat.is_eq(Y, U32.to_nat(i)), Bool.and(T.tle2(U32.to_nat(i), tb), Bool.and(M8, Bool.and(Arr.AR.perf(4n, ob), Bool.and(Nat.is_lt(U32.to_nat(i), 1n+N), P.mperf(tb))))))), Bool.and(KV, Bool.and(Nat.is_eq(Y, Y), Bool.and(T.tle2(Y, tb), Bool.and(M8, Bool.and(Arr.AR.perf(4n, ob), Bool.and(Nat.is_lt(Y, 1n+N), P.mperf(tb))))))), True{{}},
    Equal.cong(Nat, Bool, z => Bool.and(KV, Bool.and(Nat.is_eq(Y, z), Bool.and(T.tle2(z, tb), Bool.and(M8, Bool.and(Arr.AR.perf(4n, ob), Bool.and(Nat.is_lt(z, 1n+N), P.mperf(tb))))))), U32.to_nat(i), Y, eJ),
    {mk(["KV","Nat.is_eq(Y, Y)","T.tle2(Y, tb)","M8","Arr.AR.perf(4n, ob)","Nat.is_lt(Y, 1n+N)","P.mperf(tb)"], ["hkv","P.eqn.refl(Y)","ht2","c11","c10","c5","hpf"])})
""")
open('/tmp/gen/part1.bend','w').write("".join(o))

# ---------------- LBT ----------------
o2=[]; w=o2.append
c=cs("1n+p", "th0", "tp0")
G1="U32.is_gt(left, 1)"; G2="U32.is_lt(S.mnt(ks), 32760)"; G3="U32.is_ge(nl, bl)"
G4="U32.is_gt((4 * (nl - bl) + U32.from_nat(U32.log2(bd)) : U32), (2 + U32.from_nat(U32.log2(nd)) : U32))"
BYT="Pk.M.byte(d, t, U32.to_nat(((i + 1) - 2 : U32)))"
R1=f"Z.MC{{T.MT{{th, tp}}, S.TS{{Con{{P.TML{{{BYT}}}, ks}}, ob, mk}}, (i + 1 : U32), nl, nd, (left - 1 : U32), False{{}}}}"
RL=f"Z.lbt(d, t, th, tp, {TS}, (i + 1 : U32), n, bl, bd, nl, nd, left, better)"
X1="1n+S.kend(B, ks)"
c1n=cs("p")
c1n=[f"Nat.is_eq(U32.to_nat((i + 1 : U32)), 1n+(1n+{X}))", f"S.kv(d, t, B, Con{{P.TML{{{BYT}}}, ks}})", "Nat.is_lt(2n, U32.to_nat(nl))",
  f"C.valid(d, t, 1n+{X}, 258n, nl, nd)", f"Nat.is_lt(Nat.add(1n+{X}, U32.to_nat(nl)), 1n+N)", f"C.tle(1n+(1n+{X}), th)", f"C.tle(1n+(1n+{X}), tp)",
  "Arr.AR.perf(17n, th)", "Arr.AR.perf(15n, tp)", "Arr.AR.perf(4n, ob)", "Nat.is_lt(U32.to_nat((S.mnt(ks) + 1 : U32)), 1n+K)",
  "Nat.is_lt(0n, U32.to_nat((left - 1 : U32)))", "Nat.is_lt(U32.to_nat((left - 1 : U32)), p)", "Bool.not(False{})"]
A3="Nat.is_lt(U32.to_nat(bl), 1n+258n)"
w(f"""
# lc_better: a later match better by enough becomes the chain's match after a
# literal; otherwise the match ends the chain
def LBT(better: Bool, {CTXP}, +p: Nat, +th0: Arr.D.BT, +tp0: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +bl: U32, +bd: U32, +left: U32, +nl: U32, +nd: U32, +ML: Nat,
    {HINV('th0','tp0')},
    +hth: {{Arr.AR.perf(17n, th) == True{{}} : Bool}}, +htp: {{Arr.AR.perf(15n, tp) == True{{}} : Bool}}, +ht2: {{C.tle(1n+(1n+{X}), th) == True{{}} : Bool}}, +hp2: {{C.tle(1n+(1n+{X}), tp) == True{{}} : Bool}},
    +eb: {{Z.lbet(S.mnt(ks), left, bl, bd, nl, nd) == better : Bool}}, +hk: {{C.keep(d, t, 1n+{X}, ML, (bl - 1 : U32), nl, nd) == True{{}} : Bool}},
    +hML: {{Nat.is_lt(Nat.add(1n+{X}, ML), 1n+N) == True{{}} : Bool}}, +hM8: {{Nat.is_lt(ML, 259n) == True{{}} : Bool}},
    ih: {IHT('p')})
    -> {{{T3(f"Z.bbt(d, 1n+E, {TS}, (i + 1 : U32), n, bl, better)", RL)} == True{{}} : Bool}}:
  match better:
    case True{{}}:
      +X = {X}
      +BL = U32.to_nat(bl)
      +NL = U32.to_nat(nl)
      +NT = U32.to_nat(S.mnt(ks))
      +LEFT = U32.to_nat(left)
{ext(c, 'hinv', '      ', {1,2,3,4,5,10,11,12,13})}
      +hi = Pk.eq.true(U32.to_nat(i), 1n+X, c1)
      +q1 = Arr.BP.and.l(Bool.and(Bool.and({G1}, {G2}), {G3}), {G4}, eb)
      +hge = Arr.BP.and.r(Bool.and({G1}, {G2}), {G3}, q1)
      +q2 = Arr.BP.and.l(Bool.and({G1}, {G2}), {G3}, q1)
      +hg1 = Arr.BP.and.l({G1}, {G2}, q2)
      +hlt = Arr.BP.and.r({G1}, {G2}, q2)
      +hNP = L.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +hQ3 = Equal.trans(Bool, Nat.is_lt(3n+N, Arr.AR.P2(Db)), Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(Db)), 3n+N, Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)), hNb)
      +hX1 = L.le.lt(X, Nat.add(X, BL), 1n+N, L.le.add(X, BL), c5)
      +h2X = p2l(X, N, Arr.AR.P2(Db), hX1, hQ3)
      +hBN = uge.le(nl, bl, hge)
      +h0B = L.lt.trans(0n, 2n, BL, {{==}}, c3)
      +eb0 = SUB1(bl, BL, {{==}}, h0B)
      +hb0n = Equal.trans(Bool, Nat.is_lt(U32.to_nat((bl - 1 : U32)), NL), Nat.is_lt(Nat.sub(BL, 1n), NL), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, NL), U32.to_nat((bl - 1 : U32)), Nat.sub(BL, 1n), eb0), lt.le(BL, NL, Nat.sub(BL, 1n), subl(BL, h0B), hBN))
      +hgt = C.ugt.of(nl, (bl - 1 : U32), hb0n)
      +hv = KV(U32.is_eq(nl, (bl - 1 : U32)), d, t, 1n+X, ML, (bl - 1 : U32), nl, nd, {{==}}, hk, hgt)
      +n4 = V258(d, t, 1n+X, ML, nl, nd, hM8, hv)
      +n3 = lt.le(BL, NL, 2n, c3, hBN)
      +n5 = P.KB(d, t, 1n+X, ML, N, nl, nd, hv, hML)
      +eIM = IM2(i, X, Db, hi, hDb, h2X)
      +hkt = Equal.trans(Bool, U32.is_eq({BYT}, Pk.M.byte(d, t, X)), U32.is_eq(Pk.M.byte(d, t, X), Pk.M.byte(d, t, X)), True{{}}, Equal.cong(Nat, Bool, z => U32.is_eq(Pk.M.byte(d, t, z), Pk.M.byte(d, t, X)), U32.to_nat(((i + 1) - 2 : U32)), X, eIM), G.ueq.refl(Pk.M.byte(d, t, X)))
      +n2 = Arr.BP.and.mk(S.kv(d, t, B, ks), U32.is_eq({BYT}, Pk.M.byte(d, t, X)), c2, hkt)
      +e1 = I1(i, X, Db, hi, hDb, h2X)
      +n1 = Equal.trans(Bool, Nat.is_eq(U32.to_nat((i + 1 : U32)), 2n+X), Nat.is_eq(2n+X, 2n+X), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 2n+X), U32.to_nat((i + 1 : U32)), 2n+X, e1), P.eqn.refl(2n+X))
      +hNTK = Equal.trans(Bool, Nat.is_lt(NT, K), Nat.is_lt(NT, U32.to_nat(32760)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(NT, z), K, U32.to_nat(32760), Equal.sym(Nat, U32.to_nat(32760), K, heK)), S.ult.nat(S.mnt(ks), 32760, hlt))
      +hKP = L.lt.trans(K, 1n+Nat.double(K), Arr.AR.P2(1n+E), kd(K), hKD)
      +eN1 = L.inc.ok(1n+E, hE, S.mnt(ks), NT, {{==}}, L.le.lt(1n+NT, K, Arr.AR.P2(1n+E), hNTK, hKP))
      +n11 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((S.mnt(ks) + 1 : U32)), 1n+K), Nat.is_lt(1n+NT, 1n+K), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+K), U32.to_nat((S.mnt(ks) + 1 : U32)), 1n+NT, eN1), hNTK)
      +eL = SUB1(left, LEFT, {{==}}, c12)
      +h1L = C.ugt.nat(left, 1, hg1)
      +n12 = Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat((left - 1 : U32))), Nat.is_lt(0n, Nat.sub(LEFT, 1n)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat((left - 1 : U32)), Nat.sub(LEFT, 1n), eL), pos1(LEFT, h1L))
      +n13 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((left - 1 : U32)), p), Nat.is_lt(Nat.sub(LEFT, 1n), p), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, p), U32.to_nat((left - 1 : U32)), Nat.sub(LEFT, 1n), eL), subp(LEFT, p, c12, c13))
      +inv = {mk(c1n, ["n1","n2","n3","n4","n5","ht2","hp2","hth","htp","c10","n11","n12","n13","{==}"])}
      +hX4 = L.le.lt(X, N, 1n+(4n+N), hX1, R.le4(N))
      +hq = L.le.lt(Pk.q4(X), Pk.q4(4n+N), Arr.AR.P2(d), L.q4.mono(X, 4n+N, hX4), L.lt.pred(Pk.q4(4n+N), Arr.AR.P2(d), hZ))
      +hsh = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(X), Arr.AR.P2(d)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Pk.q4(X), Equal.trans(Nat, U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Pk.q4(U32.to_nat(((i + 1) - 2 : U32))), Pk.q4(X), Pk.idx.q(((i + 1) - 2 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(((i + 1) - 2 : U32)), X, eIM))), hq)
      +hbb = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Arr.AR.P2(d)), Z.tkb(1n+E, S.mnt(ks)), hsh, TKK(E, K, S.mnt(ks), NT, {{==}}, hE, hKD, c11))
      asc(Z.bbt(d, 1n+E, {TS}, (i + 1 : U32), n, bl, True{{}}), {BL3(R1)}, {LG3(R1)}, hbb, ih({R1}, inv))
    case False{{}}:
      +X = {X}
      +BL = U32.to_nat(bl)
      +Y = Nat.add(X, BL)
{ext(c, 'hinv', '      ', {1,2,3,4,5,10,11})}
      +hi = Pk.eq.true(U32.to_nat(i), 1n+X, c1)
      +hNP = L.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +hQ3 = Equal.trans(Bool, Nat.is_lt(3n+N, Arr.AR.P2(Db)), Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(Db)), 3n+N, Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)), hNb)
      +hX1 = L.le.lt(X, Y, 1n+N, L.le.add(X, BL), c5)
      +h2X = p2l(X, N, Arr.AR.P2(Db), hX1, hQ3)
      +e1 = I1(i, X, Db, hi, hDb, h2X)
      +e2 = SUB2(bl, BL, {{==}}, L.lt.trans(1n, 2n, BL, {{==}}, c3))
      +eJ = Equal.trans(Nat, Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), Nat.add(2n+X, Nat.sub(BL, 2n)), Y, Equal.cong(Nat, Nat, z => Nat.add(2n+X, z), U32.to_nat((bl - 2 : U32)), Nat.sub(BL, 2n), e2), ej2(X, BL, c3))
      +hJN = Equal.trans(Bool, Nat.is_lt(Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), 1n+N), Nat.is_lt(Y, 1n+N), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), Y, eJ), c5)
      +hJY = Equal.trans(Bool, Nat.is_lt(Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), 1n+Y), Nat.is_lt(Y, 1n+Y), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Y), Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), Y, eJ), L.lt.self(Y))
      +hib = T.IB(U32.to_nat((bl - 2 : U32)), d, (i + 1 : U32), n, 2n+X, N, Db, e1, hJN, hDb, hNP, R.hXZ(d, N, hZ))
      +hKb = L.le.lt(Y, N, Arr.AR.P2(Db), c5, hNP)
      +hk2 = L.lt.succ(2n+X, Y, xb(X, BL, c3))
      +ht2b = T.ILI(U32.to_nat((bl - 2 : U32)), d, t, th, tp, (i + 1 : U32), n, 2n+X, Y, 2n+X, Db, ht2, hp2, hk2, e1, hJY, hDb, hKb)
      +eI = AS2(i, bl, X, Db, hi, hDb, p2l(Y, N, Arr.AR.P2(Db), c5, hQ3))
      +TB = T.iloop(U32.to_nat((bl - 2 : U32)), d, t, th, tp, (i + 1 : U32), n)
      +hg = LGF(d, t, B, N, K, TB, ks, ob, mk, ((i + 1) + bl - 2 : U32), bl, bd, left, eI, c2, c3, c4, c5, ht2b, c11, c10, P.ILP(U32.to_nat((bl - 2 : U32)), d, t, th, tp, (i + 1 : U32), n, hth, htp))
      asc(T.ib(U32.to_nat((bl - 2 : U32)), d, (i + 1 : U32), n), {BL3(f"Z.MC{{TB, {TS}, ((i + 1) + bl - 2 : U32), bl, bd, left, True{{}}}}")}, {LG3(f"Z.MC{{TB, {TS}, ((i + 1) + bl - 2 : U32), bl, bd, left, True{{}}}}")}, hib, FT(p, d, E, t, n, ch, nice, B, N, K, TB, {TS}, ((i + 1) + bl - 2 : U32), bl, bd, left, hg))
""")
open('/tmp/gen/part2.bend','w').write("".join(o2))
