# Generates proof/lzv.bend: proof/lzv.head (hand-written: imports and the
# arithmetic lemmas) followed by the lookahead chain's invariant, LBT and
# LCM/LNX/LNI/LCV. python3 proof/gen_lzv.py   (run from deflate/)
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
      Nt.lt0.no({{Nat.is_lt(a, c0) == True{{}} : Bool}}, a, h1)
    case 1n+q 0n:
      Nt.lt0.no({{Nat.is_lt(a, 0n) == True{{}} : Bool}}, q, h2)
    case 1n+q 1n+r:
      Nt.le.lt(a, q, 1n+r, h1, h2)

def subl(X: Nat, h: {{Nat.is_lt(0n, X) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.sub(X, 1n), X) == True{{}} : Bool}}:
  match X:
    case 0n:
      C.clash.ft({{Nat.is_lt(Nat.sub(0n, 1n), 0n) == True{{}} : Bool}}, h)
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.sub(q, 0n), 1n+q), Nat.is_lt(q, 1n+q), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+q), Nat.sub(q, 0n), q, C.sub0(q)), Nt.lt.self2(q))

def subp(X: Nat, +p: Nat, h0: {{Nat.is_lt(0n, X) == True{{}} : Bool}}, h: {{Nat.is_lt(X, 1n+p) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.sub(X, 1n), p) == True{{}} : Bool}}:
  match X:
    case 0n:
      C.clash.ft({{Nat.is_lt(Nat.sub(0n, 1n), p) == True{{}} : Bool}}, h0)
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.sub(q, 0n), p), Nat.is_lt(q, p), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, p), Nat.sub(q, 0n), q, C.sub0(q)), h)

def pos1(X: Nat, h: {{Nat.is_lt(1n, X) == True{{}} : Bool}}) -> {{Nat.is_lt(0n, Nat.sub(X, 1n)) == True{{}} : Bool}}:
  match X:
    case 0n:
      C.clash.ft({{Nat.is_lt(0n, Nat.sub(0n, 1n)) == True{{}} : Bool}}, h)
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(0n, Nat.sub(q, 0n)), Nat.is_lt(0n, q), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Nat.sub(q, 0n), q, C.sub0(q)), h)

def kd(K: Nat) -> {{Nat.is_lt(K, 1n+Nat.double(K)) == True{{}} : Bool}}:
  match K:
    case 0n:
      {{==}}
    case 1n+(+k):
      Nt.lt.succ(k, 1n+Nat.double(k), kd(k))

# 2 + Y below Q from Y <= N, 3 + N < Q
def p2l(+Y: Nat, +N: Nat, +Q: Nat, +hY: {{Nat.is_lt(Y, 1n+N) == True{{}} : Bool}}, +hQ: {{Nat.is_lt(3n+N, Q) == True{{}} : Bool}}) -> {{Nat.is_lt(2n+Y, Q) == True{{}} : Bool}}:
  Nt.le.lt(2n+Y, 2n+N, Q, hY, L.lt.pred(2n+N, Q, hQ))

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
P1 = "".join(o)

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
      +hNP = Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +hQ3 = Equal.trans(Bool, Nat.is_lt(3n+N, Arr.AR.P2(Db)), Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(Db)), 3n+N, Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)), hNb)
      +hX1 = Nt.le.lt(X, Nat.add(X, BL), 1n+N, L.le.add(X, BL), c5)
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
      +eN1 = L.inc.ok(1n+E, hE, S.mnt(ks), NT, {{==}}, Nt.le.lt(1n+NT, K, Arr.AR.P2(1n+E), hNTK, hKP))
      +n11 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((S.mnt(ks) + 1 : U32)), 1n+K), Nat.is_lt(1n+NT, 1n+K), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+K), U32.to_nat((S.mnt(ks) + 1 : U32)), 1n+NT, eN1), hNTK)
      +eL = SUB1(left, LEFT, {{==}}, c12)
      +h1L = C.ugt.nat(left, 1, hg1)
      +n12 = Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat((left - 1 : U32))), Nat.is_lt(0n, Nat.sub(LEFT, 1n)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat((left - 1 : U32)), Nat.sub(LEFT, 1n), eL), pos1(LEFT, h1L))
      +n13 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((left - 1 : U32)), p), Nat.is_lt(Nat.sub(LEFT, 1n), p), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, p), U32.to_nat((left - 1 : U32)), Nat.sub(LEFT, 1n), eL), subp(LEFT, p, c12, c13))
      +inv = {mk(c1n, ["n1","n2","n3","n4","n5","ht2","hp2","hth","htp","c10","n11","n12","n13","{==}"])}
      +hX4 = Nt.le.lt(X, N, 1n+(4n+N), hX1, R.le4(N))
      +hq = Nt.le.lt(Pk.q4(X), Pk.q4(4n+N), Arr.AR.P2(d), L.q4.mono(X, 4n+N, hX4), L.lt.pred(Pk.q4(4n+N), Arr.AR.P2(d), hZ))
      +hsh = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(X), Arr.AR.P2(d)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Pk.q4(X), Equal.trans(Nat, U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Pk.q4(U32.to_nat(((i + 1) - 2 : U32))), Pk.q4(X), Pk.idx.q(((i + 1) - 2 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(((i + 1) - 2 : U32)), X, eIM))), hq)
      +hbb = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(U32.shrn(((i + 1) - 2 : U32), 2n)), Arr.AR.P2(d)), Z.tkb(1n+E, S.mnt(ks)), hsh, TKK(E, K, S.mnt(ks), NT, {{==}}, hE, hKD, c11))
      asc(Z.bbt(d, 1n+E, {TS}, (i + 1 : U32), n, bl, True{{}}), {BL3(R1)}, {LG3(R1)}, hbb, ih({R1}, inv))
    case False{{}}:
      +X = {X}
      +BL = U32.to_nat(bl)
      +Y = Nat.add(X, BL)
{ext(c, 'hinv', '      ', {1,2,3,4,5,10,11})}
      +hi = Pk.eq.true(U32.to_nat(i), 1n+X, c1)
      +hNP = Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +hQ3 = Equal.trans(Bool, Nat.is_lt(3n+N, Arr.AR.P2(Db)), Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(Db)), 3n+N, Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)), hNb)
      +hX1 = Nt.le.lt(X, Y, 1n+N, L.le.add(X, BL), c5)
      +h2X = p2l(X, N, Arr.AR.P2(Db), hX1, hQ3)
      +e1 = I1(i, X, Db, hi, hDb, h2X)
      +e2 = SUB2(bl, BL, {{==}}, L.lt.trans(1n, 2n, BL, {{==}}, c3))
      +eJ = Equal.trans(Nat, Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), Nat.add(2n+X, Nat.sub(BL, 2n)), Y, Equal.cong(Nat, Nat, z => Nat.add(2n+X, z), U32.to_nat((bl - 2 : U32)), Nat.sub(BL, 2n), e2), ej2(X, BL, c3))
      +hJN = Equal.trans(Bool, Nat.is_lt(Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), 1n+N), Nat.is_lt(Y, 1n+N), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), Y, eJ), c5)
      +hJY = Equal.trans(Bool, Nat.is_lt(Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), 1n+Y), Nat.is_lt(Y, 1n+Y), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Y), Nat.add(2n+X, U32.to_nat((bl - 2 : U32))), Y, eJ), Nt.lt.self2(Y))
      +hib = T.IB(U32.to_nat((bl - 2 : U32)), d, (i + 1 : U32), n, 2n+X, N, Db, e1, hJN, hDb, hNP, R.hXZ(d, N, hZ))
      +hKb = Nt.le.lt(Y, N, Arr.AR.P2(Db), c5, hNP)
      +hk2 = Nt.lt.succ(2n+X, Y, xb(X, BL, c3))
      +ht2b = T.ILI(U32.to_nat((bl - 2 : U32)), d, t, th, tp, (i + 1 : U32), n, 2n+X, Y, 2n+X, Db, ht2, hp2, hk2, e1, hJY, hDb, hKb)
      +eI = AS2(i, bl, X, Db, hi, hDb, p2l(Y, N, Arr.AR.P2(Db), c5, hQ3))
      +TB = T.iloop(U32.to_nat((bl - 2 : U32)), d, t, th, tp, (i + 1 : U32), n)
      +hg = LGF(d, t, B, N, K, TB, ks, ob, mk, ((i + 1) + bl - 2 : U32), bl, bd, left, eI, c2, c3, c4, c5, ht2b, c11, c10, P.ILP(U32.to_nat((bl - 2 : U32)), d, t, th, tp, (i + 1 : U32), n, hth, htp))
      asc(T.ib(U32.to_nat((bl - 2 : U32)), d, (i + 1 : U32), n), {BL3(f"Z.MC{{TB, {TS}, ((i + 1) + bl - 2 : U32), bl, bd, left, True{{}}}}")}, {LG3(f"Z.MC{{TB, {TS}, ((i + 1) + bl - 2 : U32), bl, bd, left, True{{}}}}")}, hib, FT(p, d, E, t, n, ch, nice, B, N, K, TB, {TS}, ((i + 1) + bl - 2 : U32), bl, bd, left, hg))
""")
P2 = "".join(o2)

# ---------------- LCM, LNX, LNI, LCV ----------------
o3=[]; w=o3.append
cA=cs("1n+p")
def lcmT(r, th="th", tp="tp"): return T3(f"Z.bcm(d, 1n+E, {TS}, (i + 1 : U32), n, bl, bd, left, {r})", f"Z.lcm(d, t, {th}, {tp}, {TS}, (i + 1 : U32), n, bl, bd, left, {r})")
w(f"""
def LCM(r: C.ChR, {CTXP}, +p: Nat, +th0: Arr.D.BT, +tp0: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +bl: U32, +bd: U32, +left: U32, +ML: Nat,
    {HINV('th0','tp0')},
    +hth: {{Arr.AR.perf(17n, th) == True{{}} : Bool}}, +htp: {{Arr.AR.perf(15n, tp) == True{{}} : Bool}}, +ht2: {{C.tle(1n+(1n+{X}), th) == True{{}} : Bool}}, +hp2: {{C.tle(1n+(1n+{X}), tp) == True{{}} : Bool}},
    +hc: {{C.cinv(d, t, 1n+{X}, ML, (bl - 1 : U32), i, r) == True{{}} : Bool}},
    +hML: {{Nat.is_lt(Nat.add(1n+{X}, ML), 1n+N) == True{{}} : Bool}}, +hM8: {{Nat.is_lt(ML, 259n) == True{{}} : Bool}},
    ih: {IHT('p')})
    -> {{{lcmT('r')} == True{{}} : Bool}}:
  match r:
    case C.ChR{{+nl, +nd, +tail, +cand, +more}}:
      +hk = Arr.BP.and.l(C.keep(d, t, 1n+{X}, ML, (bl - 1 : U32), nl, nd), Bool.pick(Bool, more, C.cok(1n+{X}, i, cand), True{{}}), hc)
      LBT(Z.lbet(S.mnt(ks), left, bl, bd, nl, nd), {CTXA}, p, th0, tp0, th, tp, ks, ob, mk, i, bl, bd, left, nl, nd, ML, hinv, hth, htp, ht2, hp2, {{==}}, hk, hML, hM8, ih)
""")
WR="Z.wR(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32))"
WLst=["C.wb(d, i)","C.wb(d, G.mj2(i, c3v))","C.wb(d, G.mj3(b0, c3v, i, F, v))","BLPt"]
A=["Nat.is_lt(0n, U32.to_nat(bd))","U32.is_le(bd, 32768)",f"Nat.is_lt(U32.to_nat(bd), 1n+{X})","Nat.is_lt(U32.to_nat(bl), 1n+258n)",f"L.eqrun(U32.to_nat(bl), d, t, {X}, Nat.sub({X}, U32.to_nat(bd)))"]
w(f"""
# lc_next: the search at i (when four bytes remain) after inserting i
def LNX(ok: Bool, {CTXP}, +p: Nat, +th: Arr.D.BT, +tp: Arr.D.BT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +bl: U32, +bd: U32, +left: U32,
    {HINV()}, +eok: {{U32.is_lt((i + 3 : U32), n) == ok : Bool}},
    ih: {IHT('p')})
    -> {{{T3(f"Z.bnx(d, 1n+E, t, th, tp, {TS}, i, n, bl, bd, left, ch, nice, ok)", f"Z.lnx(d, t, th, tp, {TS}, i, n, bl, bd, left, ch, nice, ok)")} == True{{}} : Bool}}:
  match ok:
    case True{{}}:
      +X = {X}
      +BL = U32.to_nat(bl)
      +Y = Nat.add(X, BL)
{ext(cA, 'hinv', '      ', {1,3,4,5,6,7,8,9})}
      +hi = Pk.eq.true(U32.to_nat(i), 1n+X, c1)
      +hNP = Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +h2N = lt.le(Y, N, 2n+X, xb(X, BL, c3), c5)
      +hin = L.lt.pred(1n+X, N, h2N)
      +hn = P.hn.of(i, n, (1n+X), N, Db, hi, hN, hin, hDb, hNb, eok)
      +ML = U32.to_nat(G.mml(i, n))
      +mb = R.MLB(i, n, (1n+X), N, hi, hN, hn)
      +hm = Arr.BP.and.l(Nat.is_lt(3n, ML), Nat.is_lt(Nat.add((1n+X), ML), 1n+N), mb)
      +hle = Arr.BP.and.r(Nat.is_lt(3n, ML), Nat.is_lt(Nat.add((1n+X), ML), 1n+N), mb)
      +hZ1 = R.ZB(d, (1n+X), ML, N, hle, hZ)
      +M = T.mix(d, t, th, tp, i)
      +th1 = T.mth(M)
      +tp1 = T.mtp(M)
      +c4v = P.mc4(M)
      +c3v = P.mc3(M)
      +F = L.V4(d, t, U32.to_nat(i))
      +v = L.V4(d, t, U32.to_nat(G.mj2(i, c3v)))
      +b0 = (bl - 1 : U32)
      +chn = (ch >> 1n : U32)
      +hp1 = T.INSp(True{{}}, d, t, th, tp, i, (1n+X), c6, c7)
      +h2X = L.lt.trans(2n+X, N, Arr.AR.P2(Db), h2N, hNP)
      +e1 = I1(i, X, Db, hi, hDb, h2X)
      +hj = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + 1 : U32)), 1n+(1n+(1n+X))), Nat.is_lt(2n+X, 1n+(1n+(1n+X))), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(1n+(1n+X))), U32.to_nat((i + 1 : U32)), 2n+X, e1), Nt.lt.self2(2n+X))
      +mkk = T.INS(True{{}}, d, t, th, tp, i, (1n+X), 1n+(1n+X), c6, c7, Nt.lt.succ((1n+X), 1n+(1n+X), Nt.lt.self2((1n+X))), hj)
      +hc3 = P.mok.c3((1n+X), 1n+(1n+X), M, mkk)
      +hcand = P.mok.c4((1n+X), 1n+(1n+X), M, mkk)
      +ht2 = T.mok.th((1n+X), 1n+(1n+X), M, mkk)
      +hp2 = T.mok.tp((1n+X), 1n+(1n+X), M, mkk)
      +pf = T.INSf(True{{}}, d, t, th, tp, i, c8, c9)
      +hth1 = Arr.BP.and.l(Arr.AR.perf(17n, th1), Arr.AR.perf(15n, tp1), pf)
      +htp1 = Arr.BP.and.r(Arr.AR.perf(17n, th1), Arr.AR.perf(15n, tp1), pf)
      +inv = R.ENT.inv(d, t, tp1, i, n, c4v, c3v, chn, nice, b0, (1n+X), hi, hp1, hc3, hcand, hm, h2, hZ1)
      +hf = Equal.cong(Nat, U32, z => L.V4(d, t, z), U32.to_nat(i), (1n+X), hi)
      +ci = G.CI(d, t, (1n+X), F, v, c3v, c4v, i, n, chn, nice, b0, hi, hf, {{==}}, hc3, hcand, Nt.lt.succ(3n, ML, hm))
      +h0B = L.lt.trans(0n, 2n, BL, {{==}}, c3)
      +eb0 = SUB1(bl, BL, {{==}}, h0B)
      +vr1 = Arr.BP.and.r({A[0]}, {nest(A[1:])}, c4)
      +vr2 = Arr.BP.and.r({A[1]}, {nest(A[2:])}, vr1)
      +vr3 = Arr.BP.and.r({A[2]}, {nest(A[3:])}, vr2)
      +a3 = Arr.BP.and.l({A[3]}, {A[4]}, vr3)
      +h8n = L.lt.trans(Nat.sub(BL, 1n), BL, 259n, subl(BL, h0B), a3)
      +hYn = Equal.trans(Bool, Nat.is_lt(Nat.add((1n+X), Nat.sub(BL, 1n)), 1n+N), Nat.is_lt(Y, 1n+N), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add((1n+X), Nat.sub(BL, 1n)), Y, P.ejn(X, BL, c3)), c5)
      +h8 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b0), 259n), Nat.is_lt(Nat.sub(BL, 1n), 259n), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 259n), U32.to_nat(b0), Nat.sub(BL, 1n), eb0), h8n)
      +hY = Equal.trans(Bool, Nat.is_lt(Nat.add((1n+X), U32.to_nat(b0)), 1n+N), Nat.is_lt(Nat.add((1n+X), Nat.sub(BL, 1n)), 1n+N), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add((1n+X), z), 1n+N), U32.to_nat(b0), Nat.sub(BL, 1n), eb0), hYn)
      +hge = MLGE(i, n, (1n+X), N, U32.to_nat(b0), hi, hN, hn, h8, hY)
      +hb0 = Nt.le.lt(U32.to_nat(b0), ML, 5n+ML, hge, R.le4(ML))
      +blv = G.mbl(b0, c3v, i, F, v)
      +w1 = R.rdi(d, i, (1n+X), ML, hi, hZ1)
      +w2 = R.rd2(U32.is_eq(c3v, 0), d, i, c3v, (1n+X), ML, hi, {{==}}, hc3, hZ1)
      +w3 = R.rdI(d, i, D.pick(U32.is_lt(blv, 3), 3, blv), (1n+X), ML, hi, R.pk3.lo(U32.is_lt(blv, 3), blv, {{==}}), R.pk3.hi(U32.is_lt(blv, 3), blv, ML, R.pk3.hi(G.mhit(b0, c3v, i, F, v), b0, ML, hb0)), h2, hZ1)
      +S0 = G.mstart(d, t, F, v, c3v, c4v, i, chn, nice, b0)
      +BLPt = C.bloop(U32.to_nat(chn), d, t, tp1, F, S0, i, G.mml(i, n), nice, chn)
      +wl = R.BLP(U32.to_nat(chn), d, t, tp1, F, S0, i, G.mml(i, n), nice, chn, (1n+X), b0, hi, hp1, hf, hm, h2, hZ1, hb0, ci)
      +hw = {mk(WLst, ["w1","w2","w3","wl"])}
      +lc = LCM({WR}, {CTXA}, p, th, tp, th1, tp1, ks, ob, mk, i, bl, bd, left, ML, hinv, hth1, htp1, ht2, hp2, inv, hle, S.ML258(i, n), ih)
      asc3({nest(WLst)}, Z.bcm(d, 1n+E, {TS}, (i + 1 : U32), n, bl, bd, left, {WR}), {BL3(f"Z.lcm(d, t, th1, tp1, {TS}, (i + 1 : U32), n, bl, bd, left, {WR})")}, {LG3(f"Z.lcm(d, t, th1, tp1, {TS}, (i + 1 : U32), n, bl, bd, left, {WR})")}, hw, lc)
    case False{{}}:
      +X = {X}
      +BL = U32.to_nat(bl)
      +Y = Nat.add(X, BL)
      +b0 = (bl - 1 : U32)
{ext(cA, 'hinv', '      ', {3,5,6,7,8,9})}
      +h2N = lt.le(Y, N, 2n+X, xb(X, BL, c3), c5)
      +hin = L.lt.pred(1n+X, N, h2N)
      +hXN = L.lt.trans(X, 1n+X, N, Nt.lt.self2(X), hin)
      +hML = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(X, 0n), 1n+N), Nat.is_lt(1n+X, 1n+N), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, 1n+N), Nat.add(X, 0n), X, Arr.C4.Nat.add_zero(X)), hXN)
      +hmo = Nt.lt.succ(1n+X, 1n+(1n+X), Nt.lt.self2(1n+X))
      +ht2 = T.tle.mono(1n+X, 1n+(1n+X), th, c6, hmo)
      +hp2 = T.tle.mono(1n+X, 1n+(1n+X), tp, c7, hmo)
      +hc = Arr.BP.and.mk(C.keep(d, t, 1n+X, 0n, b0, b0, 0), True{{}}, G.or.l(U32.is_eq(b0, b0), Bool.and(U32.is_gt(b0, b0), C.valid(d, t, 1n+X, 0n, b0, 0)), G.ueq.refl(b0)), {{==}})
      LCM(C.ChR{{b0, 0, 0, 0, False{{}}}}, {CTXA}, p, th, tp, th, tp, ks, ob, mk, i, bl, bd, left, 0n, hinv, c8, c9, ht2, hp2, hc, hML, {{==}}, ih)
""")
RA=f"Z.MC{{TB, {TS}, (i + bl - 1 : U32), bl, bd, left, True{{}}}}"
w(f"""
# lc_nice: a match reaching nice ends the chain
def LNI(take: Bool, {CTXP}, +p: Nat, +th: Arr.D.BT, +tp: Arr.D.BT, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +i: U32, +bl: U32, +bd: U32, +left: U32,
    {HINV()},
    ih: {IHT('p')})
    -> {{{T3(f"Z.bnice(d, 1n+E, t, th, tp, {TS}, i, n, bl, bd, left, ch, nice, take)", f"Z.lnice(d, t, th, tp, {TS}, i, n, bl, bd, left, ch, nice, take)")} == True{{}} : Bool}}:
  match take:
    case True{{}}:
      +X = {X}
      +BL = U32.to_nat(bl)
      +Y = Nat.add(X, BL)
{ext(cA, 'hinv', '      ', {1,2,3,4,5,6,7,8,9,10,11})}
      +hi = Pk.eq.true(U32.to_nat(i), 1n+X, c1)
      +hNP = Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +hQ3 = Equal.trans(Bool, Nat.is_lt(3n+N, Arr.AR.P2(Db)), Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(Db)), 3n+N, Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)), hNb)
      +h0B = L.lt.trans(0n, 2n, BL, {{==}}, c3)
      +e1s = SUB1(bl, BL, {{==}}, h0B)
      +eJ = Equal.trans(Nat, Nat.add(1n+X, U32.to_nat((bl - 1 : U32))), Nat.add(1n+X, Nat.sub(BL, 1n)), Y, Equal.cong(Nat, Nat, z => Nat.add(1n+X, z), U32.to_nat((bl - 1 : U32)), Nat.sub(BL, 1n), e1s), P.ejn(X, BL, c3))
      +hJN = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+X, U32.to_nat((bl - 1 : U32))), 1n+N), Nat.is_lt(Y, 1n+N), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(1n+X, U32.to_nat((bl - 1 : U32))), Y, eJ), c5)
      +hJY = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+X, U32.to_nat((bl - 1 : U32))), 1n+Y), Nat.is_lt(Y, 1n+Y), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Y), Nat.add(1n+X, U32.to_nat((bl - 1 : U32))), Y, eJ), Nt.lt.self2(Y))
      +hib = T.IB(U32.to_nat((bl - 1 : U32)), d, i, n, 1n+X, N, Db, hi, hJN, hDb, hNP, R.hXZ(d, N, hZ))
      +hKb = Nt.le.lt(Y, N, Arr.AR.P2(Db), c5, hNP)
      +hk1 = Nt.lt.succ(1n+X, Y, L.lt.pred(1n+X, Y, xb(X, BL, c3)))
      +ht2b = T.ILI(U32.to_nat((bl - 1 : U32)), d, t, th, tp, i, n, 1n+X, Y, 1n+X, Db, c6, c7, hk1, hi, hJY, hDb, hKb)
      +eI = AS1(i, bl, X, Db, hi, hDb, p1l(Y, N, Arr.AR.P2(Db), c5, hQ3))
      +TB = T.iloop(U32.to_nat((bl - 1 : U32)), d, t, th, tp, i, n)
      +hg = LGF(d, t, B, N, K, TB, ks, ob, mk, (i + bl - 1 : U32), bl, bd, left, eI, c2, c3, c4, c5, ht2b, c11, c10, P.ILP(U32.to_nat((bl - 1 : U32)), d, t, th, tp, i, n, c8, c9))
      asc(T.ib(U32.to_nat((bl - 1 : U32)), d, i, n), {BL3(RA)}, {LG3(RA)}, hib, FT(p, d, E, t, n, ch, nice, B, N, K, TB, {TS}, (i + bl - 1 : U32), bl, bd, left, hg))
    case False{{}}:
      LNX(U32.is_lt((i + 3 : U32), n), {CTXA}, p, th, tp, ks, ob, mk, i, bl, bd, left, hinv, {{==}}, ih)
""")
c00=cs("0n", fin="fin"); c1T=cs("1n+p", fin="True{}")
SF=f"Z.MC{{T.MT{{th, tp}}, {TS}, i, bl, bd, left, fin}}"
ST=f"Z.MC{{T.MT{{th, tp}}, {TS}, i, bl, bd, left, True{{}}}}"
w(f"""
# The lookahead chain, from a state satisfying the invariant with left below
# the fuel, reads inside the arrays and ends with the invariant's match
# appended, valid, and the position after it
def LCV(fuel: Nat, {CTXP}, r: Z.MC, +hinv: {{linv(d, t, B, N, K, fuel, r) == True{{}} : Bool}}) -> {{{GOAL('fuel', 'r')} == True{{}} : Bool}}:
  match fuel:
    case 0n:
      match r:
        case Z.MC{{tb, s, +i, +bl, +bd, +left, +fin}}:
          match tb:
            case T.MT{{+th, +tp}}:
              match s:
                case S.TS{{+ks, +ob, +mk}}:
{ext(c00, 'hinv', '                  ', {13})}
                  Nt.lt0.no({{{GOAL('0n', SF)} == True{{}} : Bool}}, U32.to_nat(left), c13)
    case 1n+(+p):
      match r:
        case Z.MC{{tb, s, +i, +bl, +bd, +left, fin}}:
          match tb:
            case T.MT{{+th, +tp}}:
              match s:
                case S.TS{{+ks, +ob, +mk}}:
                  match fin:
                    case True{{}}:
{ext(c1T, 'hinv', '                      ', {14})}
                      C.clash.ft({{{GOAL('1n+p', ST)} == True{{}} : Bool}}, c14)
                    case False{{}}:
                      LNI(U32.is_ge(bl, nice), {CTXA}, p, th, tp, ks, ob, mk, i, bl, bd, left, hinv, rr => hh => LCV(p, {CTXA}, rr, hh))
""")
P3 = "".join(o3)
# proof/lzv.head is the hand-written part (imports, arithmetic lemmas)
open('proof/lzv.bend', 'w').write(open('proof/lzv.head').read() + (P1 + P2 + P3)[1:])
