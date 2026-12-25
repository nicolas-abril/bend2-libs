# Generates the second half of gx6.bend (HDB, HDC) after its hand-written
# part 1 (BA .. STX), which ends where the marker below starts.
# Usage: python3 gen_gx6.py gx6.bend (idempotent: re-cuts at the marker)
import sys
p = sys.argv[1]
s = open(p).read()
M = "# The fast path backwards\n# -----------------------\n"
if M in s:
  s = s[:s.index(M)].rstrip("\n") + "\n"
s = s.replace("import ./gzw7.bend as W7\n", "")

# HDB
# appends HDB (the fast path backwards) to gx6.bend; run once on the part-1 file
FXL="[31, 139, 8, f, m0, m1, m2, m3, xfl, osb]"
c4="U32.is_ne(U32.and(f, 4), 0)"; c8="U32.is_ne(U32.and(f, 8), 0)"; c16="U32.is_ne(U32.and(f, 16), 0)"; c2="U32.is_ne(U32.and(f, 2), 0)"
P1=f"BL.app(W, {FXL})"; P2=f"BL.app({P1}, ex)"; P3=f"BL.app({P2}, nm)"; P4=f"BL.app({P3}, cm)"
AZ="H2.AZ(d, zw)"
L="List<&2, U32>"
CP=("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +p: U32, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, "
    f"+f: U32, +hf: {{U32.is_lt(f, 32) == True{{}} : Bool}}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +y10: List<&2, U32>, +hy10: {{y == BL.app({FXL}, y10) : List<&2, U32>}}, +hz1: {{zw == BL.app({P1}, y10) : List<&2, U32>}}")
CA="d, hd, h2, zw, hL, n, hn, isb, W, y, p, B, hzB, hB2, f, hf, m0, m1, m2, m3, xfl, osb, y10, hy10, hz1"
XQ="xq(d, zw, p, n)"
HDT="HD<d, zw, p, n, W, y>"
P1p=("+ex: List<&2, U32>, +post1: List<&2, U32>, +hy1: {y10 == BL.app(ex, post1) : List<&2, U32>}, "
     f"+hok1: {{G.extra_ok.if(ex, {c4}) == True{{}} : Bool}}")
P1a="ex, post1, hy1, hok1"
P2p=("+nm: List<&2, U32>, +post2: List<&2, U32>, +hy2: {post1 == BL.app(nm, post2) : List<&2, U32>}, "
     f"+hok2: {{G.zstr_ok.if(nm, {c8}) == True{{}} : Bool}}")
P2a="nm, post2, hy2, hok2"
out=[]
w=out.append
w(f'''
# The fast path backwards
# -----------------------

# the header as the fast path read it (HOk: SPEC.bend's header fields, the
# CRC16's shape, the rest; the walk's end xq after them) or the walk's end
# at or past the window's end (HFar)
type HD<-d: Nat, -zw: List<&2, U32>, -p: U32, -n: U32, -W: List<&2, U32>, -y: List<&2, U32>> is Data:
  HOk{{flg: U32, hf: {{U32.is_lt(flg, 32) == True{{}} : Bool}}, m0: U32, m1: U32, m2: U32, m3: U32, xfl: U32, osb: U32, ex: List<&2, U32>, hx: {{G.extra_ok(flg, ex) == True{{}} : Bool}}, nm: List<&2, U32>, hn: {{G.zstr_ok(flg, 3n, nm) == True{{}} : Bool}}, cm: List<&2, U32>, hc: {{G.zstr_ok(flg, 4n, cm) == True{{}} : Bool}}, c16: List<&2, U32>, h16: {{H2.C2(c16, G.flag(flg, 1n)) == True{{}} : Bool}}, rest: List<&2, U32>, hy: {{y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}}, hq: {{U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) : Nat}}}}
  HFar{{ho: {{Nat.is_lt(U32.to_nat(xq(d, zw, p, n)), Pk.lenn(zw)) == False{{}} : Bool}}}}

# a >= b from a2 >= b2 and a = a2, b = b2
def GEW(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {{a == a2 : Nat}}, +eb: {{b == b2 : Nat}}, +h: {{Nat.is_lt(a2, b2) == False{{}} : Bool}}) -> {{Nat.is_lt(a, b) == False{{}} : Bool}}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b2), False{{}}, Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b), Nat.is_lt(a2, b2), Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), a, a2, ea), Equal.cong(Nat, Bool, x => Nat.is_lt(a2, x), b, b2, eb)), h)

# the walk's end out of the window, along xq's equation
def FAR(+d: Nat, +zw: List<&2, U32>, +p: U32, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +E: U32, +eQ: {{{XQ} == E : U32}}, +h: {{Nat.is_lt(U32.to_nat(E), Pk.lenn(zw)) == False{{}} : Bool}}) -> {HDT}:
  HFar{{Equal.trans(Bool, Nat.is_lt(U32.to_nat({XQ}), Pk.lenn(zw)), Nat.is_lt(U32.to_nat(E), Pk.lenn(zw)), False{{}}, Equal.cong(U32, Bool, v => Nat.is_lt(U32.to_nat(v), Pk.lenn(zw)), {XQ}, E, eQ), h)}}

# after FNAME: g3's walk
def G3E(+d: Nat, +zw: List<&2, U32>, +r: U32, +n: U32, +c16: Bool, +c2: Bool) -> {{Gx5.g3(({AZ}, r), n, c16, c2) == ({AZ}, U32.add(xs2(d, zw, r, n, c16), Gzh.pick(c2, 2, 0))) : Array<U32> & U32}}:
  Equal.cong(Array<U32> & U32, Array<U32> & U32, rr => Gx5.g4(rr, c2), Gzh.skip_nul(({AZ}, r), n, c16), ({AZ}, xs2(d, zw, r, n, c16)), NA(tz(d, zw), r, n, c16))

# a prefix's length and k <= 2 more is a U32
def ULT(+Lp: Nat, +zw: List<&2, U32>, +hl: {{Nat.is_lt(Lp, 1n+Pk.lenn(zw)) == True{{}} : Bool}}, +B: Nat, +hzB: {{Nat.is_lt(Pk.lenn(zw), 1n+B) == True{{}} : Bool}}, +hB2: {{Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{{}} : Bool}}, +k: Nat, +hk: {{Nat.is_lt(k, 3n) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.add(Lp, k), Arr.C4.Nat.up(32n, 1n)) == True{{}} : Bool}}:
  Nt.le.lt(Nat.add(Lp, k), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.add.le(Lp, k, B, 2n, Nt.le.trans(Lp, Pk.lenn(zw), B, hl, hzB), hk), hB2)
''')
# HB4: FHCRC
hyc=lambda c16x, restx: f"BL.app({FXL}, BL.app(ex, BL.app(nm, BL.app(cm, BL.app({c16x}, {restx})))))"
def hychain(c16x, restx):
  # y == FXL ++ (ex ++ (nm ++ (cm ++ (c16 ++ rest)))) from hy10, hy1, hy2, hy3 (post3 == c16 ++ rest by conversion)
  e3="hy3"
  t3=f"BL.app(cm, BL.app({c16x}, {restx}))"
  e2=f"Equal.trans({L}, post1, BL.app(nm, post2), BL.app(nm, {t3}), hy2, Equal.cong({L}, {L}, l => BL.app(nm, l), post2, {t3}, {e3}))"
  t2=f"BL.app(nm, {t3})"
  e1=f"Equal.trans({L}, y10, BL.app(ex, post1), BL.app(ex, {t2}), hy1, Equal.cong({L}, {L}, l => BL.app(ex, l), post1, {t2}, {e2}))"
  t1=f"BL.app(ex, {t2})"
  return f"Equal.trans({L}, y, BL.app({FXL}, y10), BL.app({FXL}, {t1}), hy10, Equal.cong({L}, {L}, l => BL.app({FXL}, l), y10, {t1}, {e1}))"
hx=f"Equal.trans(Bool, G.extra_ok(f, ex), G.extra_ok.if(ex, {c4}), True{{}}, Equal.cong(Bool, Bool, v => G.extra_ok.if(ex, v), G.flag(f, 2n), {c4}, Equal.sym(Bool, {c4}, G.flag(f, 2n), H1.FL2(f))), hok1)"
hnm=f"Equal.trans(Bool, G.zstr_ok(f, 3n, nm), G.zstr_ok.if(nm, {c8}), True{{}}, Equal.cong(Bool, Bool, v => G.zstr_ok.if(nm, v), G.flag(f, 3n), {c8}, Equal.sym(Bool, {c8}, G.flag(f, 3n), H1.FL3(f))), hok2)"
hcm=f"Equal.trans(Bool, G.zstr_ok(f, 4n, cm), G.zstr_ok.if(cm, {c16}), True{{}}, Equal.cong(Bool, Bool, v => G.zstr_ok.if(cm, v), G.flag(f, 4n), {c16}, Equal.sym(Bool, {c16}, G.flag(f, 4n), H1.FL4(f))), hok3)"
def h16(c16x, kv):
  return f"Equal.trans(Bool, H2.C2({c16x}, G.flag(f, 1n)), H2.C2({c16x}, {kv}), True{{}}, Equal.cong(Bool, Bool, v => H2.C2({c16x}, v), G.flag(f, 1n), {kv}, Equal.trans(Bool, G.flag(f, 1n), {c2}, {kv}, Equal.sym(Bool, {c2}, G.flag(f, 1n), H1.FL1(f)), hk)), {{==}})"
eQk=lambda kv: f"Equal.trans(U32, {XQ}, U32.add(r3, Gzh.pick({c2}, 2, 0)), U32.add(r3, Gzh.pick({kv}, 2, 0)), eQ, Equal.cong(Bool, U32, v => U32.add(r3, Gzh.pick(v, 2, 0)), {c2}, {kv}, hk))"
lez=f"H2.LEZ(zw, {P4}, post3, hz4)"
w(f'''
# the end with no CRC16: the walk's end is FCOMMENT's
def HQ0(+d: Nat, +zw: List<&2, U32>, +p: U32, +n: U32, +P4: List<&2, U32>, +r3: U32, +hpr3: {{U32.to_nat(r3) == Pk.lenn(P4) : Nat}}, +eQ: {{{XQ} == U32.add(r3, 0) : U32}}) -> {{U32.to_nat({XQ}) == Pk.lenn(BL.app(P4, Nil{{}})) : Nat}}:
  +hb = Nt.lt.rw(Nat.add(Pk.lenn(P4), 0n), Pk.lenn(P4), Arr.C4.Nat.up(32n, 1n), Arr.C4.Nat.add_zero(Pk.lenn(P4)), Nt.lt.rw(Pk.lenn(P4), U32.to_nat(r3), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, U32.to_nat(r3), Pk.lenn(P4), hpr3), Nt.u.val(r3)))
  +e0 = Gx5.NWB(r3, Pk.lenn(P4), hpr3, 0, 0n, {{==}}, hb)
  Equal.trans(Nat, U32.to_nat({XQ}), U32.to_nat(U32.add(r3, 0)), Pk.lenn(BL.app(P4, Nil{{}})), Equal.cong(U32, Nat, v => U32.to_nat(v), {XQ}, U32.add(r3, 0), eQ),
    Equal.trans(Nat, U32.to_nat(U32.add(r3, 0)), Nat.add(Pk.lenn(P4), 0n), Pk.lenn(BL.app(P4, Nil{{}})), e0, Equal.trans(Nat, Nat.add(Pk.lenn(P4), 0n), Pk.lenn(P4), Pk.lenn(BL.app(P4, Nil{{}})), Arr.C4.Nat.add_zero(Pk.lenn(P4)), Equal.sym(Nat, Pk.lenn(BL.app(P4, Nil{{}})), Pk.lenn(P4), Gx5.LN0(P4)))))

# FHCRC (k: FLG's bit 1): none (the end is FCOMMENT's), two bytes in the
# window, or past its end
def HB4(k: Bool, {CP}, {P1p}, {P2p}, +cm: List<&2, U32>, post3: List<&2, U32>, +hy3: {{post2 == BL.app(cm, post3) : List<&2, U32>}}, +hok3: {{G.zstr_ok.if(cm, {c16}) == True{{}} : Bool}}, +r3: U32, +hpr3: {{U32.to_nat(r3) == Pk.lenn({P4}) : Nat}}, +hz4: {{zw == BL.app({P4}, post3) : List<&2, U32>}}, +hk: {{{c2} == k : Bool}}, +eQ: {{{XQ} == U32.add(r3, Gzh.pick({c2}, 2, 0)) : U32}}) -> {HDT}:
  match k:
    case False{{}}:
      HOk{{f, hf, m0, m1, m2, m3, xfl, osb, ex, {hx}, nm, {hnm}, cm, {hcm}, Nil{{}}, {h16("Nil{}", "False{}")}, post3, {hychain("Nil{}", "post3")}, HQ0(d, zw, p, n, {P4}, r3, hpr3, {eQk("False{}")})}}
    case True{{}}:
      match post3:
        case Nil{{}}:
          +eQ2 = {eQk("True{}")}
          +e2 = Gx5.NWB(r3, Pk.lenn({P4}), hpr3, 2, 2n, {{==}}, ULT(Pk.lenn({P4}), zw, {lez}, B, hzB, hB2, 2n, {{==}}))
          +eT = Equal.trans(Nat, U32.to_nat({XQ}), U32.to_nat(U32.add(r3, 2)), Nat.add(Pk.lenn({P4}), 2n), Equal.cong(U32, Nat, v => U32.to_nat(v), {XQ}, U32.add(r3, 2), eQ2), e2)
          +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app({P4}, post3)), Nat.add(Pk.lenn({P4}), Pk.lenn(post3)), Equal.cong({L}, Nat, l => Pk.lenn(l), zw, BL.app({P4}, post3), hz4), Lk.lenn.app({P4}, post3))
          HFar{{GEW(U32.to_nat({XQ}), Nat.add(Pk.lenn({P4}), 2n), Pk.lenn(zw), Nat.add(Pk.lenn({P4}), 0n), eT, eZ, Nt.le.nlt(Nat.add(Pk.lenn({P4}), 0n), Nat.add(Pk.lenn({P4}), 2n), Nt.add.le.r(Pk.lenn({P4}), 0n, 2n, {{==}})))}}
        case Con{{+c0, +t}}:
          match t:
            case Nil{{}}:
              +eQ2 = {eQk("True{}")}
              +e2 = Gx5.NWB(r3, Pk.lenn({P4}), hpr3, 2, 2n, {{==}}, ULT(Pk.lenn({P4}), zw, {lez}, B, hzB, hB2, 2n, {{==}}))
              +eT = Equal.trans(Nat, U32.to_nat({XQ}), U32.to_nat(U32.add(r3, 2)), Nat.add(Pk.lenn({P4}), 2n), Equal.cong(U32, Nat, v => U32.to_nat(v), {XQ}, U32.add(r3, 2), eQ2), e2)
              +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app({P4}, post3)), Nat.add(Pk.lenn({P4}), Pk.lenn(post3)), Equal.cong({L}, Nat, l => Pk.lenn(l), zw, BL.app({P4}, post3), hz4), Lk.lenn.app({P4}, post3))
              HFar{{GEW(U32.to_nat({XQ}), Nat.add(Pk.lenn({P4}), 2n), Pk.lenn(zw), Nat.add(Pk.lenn({P4}), 1n), eT, eZ, Nt.le.nlt(Nat.add(Pk.lenn({P4}), 1n), Nat.add(Pk.lenn({P4}), 2n), Nt.add.le.r(Pk.lenn({P4}), 1n, 2n, {{==}})))}}
            case Con{{+c1, +rest}}:
              +eQ2 = {eQk("True{}")}
              +e2 = Gx5.NWB(r3, Pk.lenn({P4}), hpr3, 2, 2n, {{==}}, ULT(Pk.lenn({P4}), zw, {lez}, B, hzB, hB2, 2n, {{==}}))
              +eT = Equal.trans(Nat, U32.to_nat({XQ}), U32.to_nat(U32.add(r3, 2)), Nat.add(Pk.lenn({P4}), 2n), Equal.cong(U32, Nat, v => U32.to_nat(v), {XQ}, U32.add(r3, 2), eQ2), e2)
              +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app({P4}, post3)), Nat.add(Pk.lenn({P4}), Pk.lenn(post3)), Equal.cong({L}, Nat, l => Pk.lenn(l), zw, BL.app({P4}, post3), hz4), Lk.lenn.app({P4}, post3))
              +hq = Equal.trans(Nat, U32.to_nat({XQ}), Nat.add(Pk.lenn({P4}), 2n), Pk.lenn(BL.app({P4}, [c0, c1])), eT, Equal.sym(Nat, Pk.lenn(BL.app({P4}, [c0, c1])), Nat.add(Pk.lenn({P4}), 2n), Lk.lenn.app({P4}, [c0, c1])))
              HOk{{f, hf, m0, m1, m2, m3, xfl, osb, ex, {hx}, nm, {hnm}, cm, {hcm}, [c0, c1], {h16("[c0, c1]", "True{}")}, rest, {hychain("[c0, c1]", "rest")}, hq}}
''')
# HB3: FCOMMENT
FN3=f"Gx5.FN<{AZ}, r2, n, {c16}, post2, {P3}, Pk.lenn(zw), B>"
w(f'''
# FCOMMENT's step: out of the window (O4), or on to FHCRC
def HB3({CP}, {P1p}, {P2p}, +r2: U32, +eQ: {{{XQ} == U32.add(xs2(d, zw, r2, n, {c16}), Gzh.pick({c2}, 2, 0)) : U32}}, +hz3: {{zw == BL.app({P3}, post2) : List<&2, U32>}}, fn: {FN3}) -> {HDT}:
  match fn:
    case Gx5.FOut{{+r, +hr, +ho, +hb}}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul(({AZ}, r2), n, {c16}), ({AZ}, r), hr)
      +eQ2 = Equal.trans(U32, {XQ}, U32.add(xs2(d, zw, r2, n, {c16}), Gzh.pick({c2}, 2, 0)), U32.add(r, Gzh.pick({c2}, 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(v, Gzh.pick({c2}, 2, 0)), xs2(d, zw, r2, n, {c16}), r, e1))
      +h = Gx5.O4({AZ}, r, U32.to_nat(r), {{==}}, B, hb, hB2, {c2}, {AZ}, U32.add(r, Gzh.pick({c2}, 2, 0)), {{==}})
      FAR(d, zw, p, n, W, y, U32.add(r, Gzh.pick({c2}, 2, 0)), eQ2, Lk.ge.trans(U32.to_nat(U32.add(r, Gzh.pick({c2}, 2, 0))), U32.to_nat(r), Pk.lenn(zw), h, ho))
    case Gx5.FIn{{+cm, +post3, +hy, +hok, +r, +hr, +hpr}}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul(({AZ}, r2), n, {c16}), ({AZ}, r), hr)
      +eQ2 = Equal.trans(U32, {XQ}, U32.add(xs2(d, zw, r2, n, {c16}), Gzh.pick({c2}, 2, 0)), U32.add(r, Gzh.pick({c2}, 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(v, Gzh.pick({c2}, 2, 0)), xs2(d, zw, r2, n, {c16}), r, e1))
      +hz4 = Equal.trans({L}, zw, BL.app({P3}, post2), BL.app({P4}, post3), hz3, Equal.trans({L}, BL.app({P3}, post2), BL.app({P3}, BL.app(cm, post3)), BL.app({P4}, post3), Equal.cong({L}, {L}, l => BL.app({P3}, l), post2, BL.app(cm, post3), hy), Equal.sym({L}, BL.app({P4}, post3), BL.app({P3}, BL.app(cm, post3)), Lk.app.assoc({P3}, cm, post3))))
      HB4({c2}, {CA}, {P1a}, {P2a}, cm, post3, hy, hok, r, hpr, hz4, {{==}}, eQ2)
''')
FN2=f"Gx5.FN<{AZ}, r1, n, {c8}, post1, {P2}, Pk.lenn(zw), B>"
w(f'''
# FNAME's step: out of the window (OY), or on to FCOMMENT
def HB2({CP}, {P1p}, +r1: U32, +eQ: {{{XQ} == xe2(d, zw, r1, n, f) : U32}}, +hz2: {{zw == BL.app({P2}, post1) : List<&2, U32>}}, fn: {FN2}) -> {HDT}:
  match fn:
    case Gx5.FOut{{+r, +hr, +ho, +hb}}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul(({AZ}, r1), n, {c8}), ({AZ}, r), hr)
      +eQ2 = Equal.trans(U32, {XQ}, xe2(d, zw, r1, n, f), U32.add(xs2(d, zw, r, n, {c16}), Gzh.pick({c2}, 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(xs2(d, zw, v, n, {c16}), Gzh.pick({c2}, 2, 0)), xs2(d, zw, r1, n, {c8}), r, e1))
      +h = Gx5.OY({AZ}, r, U32.to_nat(r), {{==}}, n, Pk.lenn(zw), hn, ho, B, hb, hB2, {c16}, {c2}, {AZ}, U32.add(xs2(d, zw, r, n, {c16}), Gzh.pick({c2}, 2, 0)), G3E(d, zw, r, n, {c16}, {c2}))
      FAR(d, zw, p, n, W, y, U32.add(xs2(d, zw, r, n, {c16}), Gzh.pick({c2}, 2, 0)), eQ2, Lk.ge.trans(U32.to_nat(U32.add(xs2(d, zw, r, n, {c16}), Gzh.pick({c2}, 2, 0))), U32.to_nat(r), Pk.lenn(zw), h, ho))
    case Gx5.FIn{{+nm, +post2, +hy, +hok, +r, +hr, +hpr}}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul(({AZ}, r1), n, {c8}), ({AZ}, r), hr)
      +eQ2 = Equal.trans(U32, {XQ}, xe2(d, zw, r1, n, f), U32.add(xs2(d, zw, r, n, {c16}), Gzh.pick({c2}, 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(xs2(d, zw, v, n, {c16}), Gzh.pick({c2}, 2, 0)), xs2(d, zw, r1, n, {c8}), r, e1))
      +hz3 = Equal.trans({L}, zw, BL.app({P2}, post1), BL.app({P3}, post2), hz2, Equal.trans({L}, BL.app({P2}, post1), BL.app({P2}, BL.app(nm, post2)), BL.app({P3}, post2), Equal.cong({L}, {L}, l => BL.app({P2}, l), post1, BL.app(nm, post2), hy), Equal.sym({L}, BL.app({P3}, post2), BL.app({P2}, BL.app(nm, post2)), Lk.app.assoc({P2}, nm, post2))))
      HB3({CA}, {P1a}, nm, post2, hy, hok, r, eQ2, hz3, Gx5.STN({c16}, d, hd, h2, zw, hL, n, hn, isb, {P3}, post2, hz3, r, hpr, B, hzB))
''')
FX1=f"FX<{AZ}, s0, {c4}, y10, {P1}, Pk.lenn(zw), B>"
w(f'''
# FEXTRA's step: out of the window (OX), or on to FNAME
def HB1({CP}, +s0: U32, +eQ: {{{XQ} == xe2(d, zw, xs1(d, zw, s0, {c4}), n, f) : U32}}, fx: {FX1}) -> {HDT}:
  match fx:
    case XOut{{+r, +hr, +ho, +hb}}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_extra(({AZ}, s0), {c4}), ({AZ}, r), hr)
      +eQ2 = Equal.trans(U32, {XQ}, xe2(d, zw, xs1(d, zw, s0, {c4}), n, f), xe2(d, zw, r, n, f), eQ, Equal.cong(U32, U32, v => xe2(d, zw, v, n, f), xs1(d, zw, s0, {c4}), r, e1))
      +h = Gx5.OX({AZ}, r, U32.to_nat(r), {{==}}, n, Pk.lenn(zw), hn, ho, B, hb, hB2, {c8}, {c16}, {c2}, {AZ}, xe2(d, zw, r, n, f), G2E(d, zw, r, n, f))
      FAR(d, zw, p, n, W, y, xe2(d, zw, r, n, f), eQ2, Lk.ge.trans(U32.to_nat(xe2(d, zw, r, n, f)), U32.to_nat(r), Pk.lenn(zw), h, ho))
    case XIn{{+ex, +post1, +hy, +hok, +r, +hr, +hpr}}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_extra(({AZ}, s0), {c4}), ({AZ}, r), hr)
      +eQ2 = Equal.trans(U32, {XQ}, xe2(d, zw, xs1(d, zw, s0, {c4}), n, f), xe2(d, zw, r, n, f), eQ, Equal.cong(U32, U32, v => xe2(d, zw, v, n, f), xs1(d, zw, s0, {c4}), r, e1))
      +hz2 = Equal.trans({L}, zw, BL.app({P1}, y10), BL.app({P2}, post1), hz1, Equal.trans({L}, BL.app({P1}, y10), BL.app({P1}, BL.app(ex, post1)), BL.app({P2}, post1), Equal.cong({L}, {L}, l => BL.app({P1}, l), y10, BL.app(ex, post1), hy), Equal.sym({L}, BL.app({P2}, post1), BL.app({P1}, BL.app(ex, post1)), Lk.app.assoc({P1}, ex, post1))))
      HB2({CA}, ex, post1, hy, hok, r, eQ2, hz2, Gx5.STN({c8}, d, hd, h2, zw, hL, n, hn, isb, {P2}, post1, hz2, r, hpr, B, hzB))
''')
# SP10
def conslist(xs, tail):
  r=tail
  for x in reversed(xs): r=f"Con{{{x}, {r}}}"
  return r
w('''
# l without its first k elements (by k first, so that a known k reduces)
def tl(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      t

def dr(k: Nat, l: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      l
    case 1n+j:
      dr(j, tl(l))

# the k-th element (unmasked)
def nth(l: List<&2, U32>, +k: Nat) -> U32:
  match l, k:
    case Nil{}, j:
      0
    case Con{x, t}, 0n:
      x
    case Con{x, t}, 1n+j:
      nth(t, j)
''')
S10body=conslist([f"nth(y, {i}n)" for i in range(10)], "dr(10n, y)")
w(f'''
# y's first ten elements and the rest
def S10(+y: List<&2, U32>) -> List<&2, U32>:
  {S10body}

# a list of 10 or more is S10 of it
def SP10(y: List<&2, U32>, +hl: {{Nat.is_lt(Pk.lenn(y), 10n) == False{{}} : Bool}}) -> {{y == S10(y) : List<&2, U32>}}:
''')
ind="  "
lines=[]
for k in range(10):
  lines.append(ind+"match "+("y" if k==0 else f"t{k}")+":")
  ind2=ind+"  "
  pat=conslist([f"x{i}" for i in range(k)], "Nil{}")
  lines.append(ind2+"case Nil{}:")
  lines.append(ind2+f"  Nt.clash.ft({{{pat} == S10({pat}) : List<&2, U32>}}, Equal.sym(Bool, Nat.is_lt({k}n, 10n), False{{}}, hl))")
  lines.append(ind2+f"case Con{{+x{k}, +t{k+1}}}:")
  ind=ind2+"  "
lines.append(ind+"{==}")
w("\n".join(lines)+"\n")
# bounds for the short case
w(f'''
# 4 + 2^16 fits in 131070
def K4P() -> {{Nat.is_lt(Nat.add(4n, Arr.AR.P2(16n)), 1n+131070n) == True{{}} : Bool}}:
  {{==}}

def K4() -> {{Nat.is_lt(4n, 1n+131070n) == True{{}} : Bool}}:
  {{==}}

# B + 2 < 2^32 (d < 29), B spelled out (gx5's PB)
def PBX(+d: Nat, +h29: {{Nat.is_lt(d, 29n) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.add(Nat.add(Lk.Bd(d), 131070n), 2n), Arr.C4.Nat.up(32n, 1n)) == True{{}} : Bool}}:
  +X = Nat.add(Lk.Bd(d), 131070n)
  +e = Equal.trans(Nat, Nat.add(X, 2n), 2n+X, Nat.add(Lk.Bd(d), 131072n), Nt.add.comm(X, 2n), Equal.sym(Nat, Nat.add(Lk.Bd(d), 131072n), 2n+X, Gx5.ADD2R(Lk.Bd(d), 131070n)))
  Nt.lt.rw(Nat.add(X, 2n), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), e, Gs.BK(d, h29))

# A at most Bd + 4: A + 2^16 below B
def ZBS(+d: Nat, +A: Nat, +hA: {{Nat.is_lt(A, 1n+Nat.add(Lk.Bd(d), 4n)) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.add(A, Arr.AR.P2(16n)), 1n+Nat.add(Lk.Bd(d), 131070n)) == True{{}} : Bool}}:
  +X = Lk.Bd(d)
  +h1 = Nt.add.le.l(A, Nat.add(X, 4n), Arr.AR.P2(16n), hA)
  +h2 = Nt.le.rw(Nat.add(Nat.add(X, 4n), Arr.AR.P2(16n)), Nat.add(X, Nat.add(4n, Arr.AR.P2(16n))), Nat.add(X, 131070n), Arr.C4.Nat.add_assoc(X, 4n, Arr.AR.P2(16n)), Nt.add.le.r(X, Nat.add(4n, Arr.AR.P2(16n)), 131070n, K4P()))
  Nt.le.trans(Nat.add(A, Arr.AR.P2(16n)), Nat.add(Nat.add(X, 4n), Arr.AR.P2(16n)), Nat.add(X, 131070n), h1, h2)
''')
B="Nat.add(Lk.Bd(d), 131070n)"
CPT=("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hok: {Gf.hd_ok(y) == True{} : Bool}")
CAT="d, hd, h2, h29, zw, hL, n, hn, isb, W, y, hz, p, hp, hok"
fv="fl(d, zw, p)"
c4v=f"U32.is_ne(U32.and({fv}, 4), 0)"; c8v=f"U32.is_ne(U32.and({fv}, 8), 0)"; c16v=f"U32.is_ne(U32.and({fv}, 16), 0)"; c2v=f"U32.is_ne(U32.and({fv}, 2), 0)"
hzB=f"Nt.lt.le1(Pk.lenn(zw), {B}, Nt.lt.le(Lk.Bd(d), Pk.lenn(zw), {B}, Gx5.ZB(d, zw, hL), Nt.le.addr(Lk.Bd(d), 131070n)))"
w(f'''
# fewer than 10 bytes: the walk starts past the window (OW)
def HDB.s({CPT}, +hk: {{Nat.is_lt(Pk.lenn(y), 10n) == True{{}} : Bool}}) -> {HDT}:
  +Wn = Pk.lenn(W)
  +S = Nat.add(Wn, 10n)
  +hW8 = Nt.le.lt(Nat.add(Wn, 8n), Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d), Nt.add.le.l(Wn, Pk.lenn(zw), 8n, H2.LEZ(zw, W, y, hz)), hL)
  +e12 = Equal.trans(Nat, Nat.add(S, 2n), Nat.add(Wn, Nat.add(10n, 2n)), Nat.add(Nat.add(Wn, 8n), 4n), Arr.C4.Nat.add_assoc(Wn, 10n, 2n), Equal.sym(Nat, Nat.add(Nat.add(Wn, 8n), 4n), Nat.add(Wn, Nat.add(8n, 4n)), Arr.C4.Nat.add_assoc(Wn, 8n, 4n)))
  +hA4 = Nt.le.rw(Nat.add(S, 2n), Nat.add(Nat.add(Wn, 8n), 4n), Nat.add(Lk.Bd(d), 4n), e12, Nt.add.le.l(Nat.add(Wn, 8n), Lk.Bd(d), 4n, Nt.lt.le1(Nat.add(Wn, 8n), Lk.Bd(d), hW8)))
  +hSB = ZBS(d, Nat.add(S, 2n), hA4)
  +hB2 = PBX(d, h29)
  +hSb = Nt.le.trans(S, Nat.add(Lk.Bd(d), 4n), {B}, Nt.le.trans(S, Nat.add(S, 2n), Nat.add(Lk.Bd(d), 4n), Nt.le.addr(S, 2n), hA4), Nt.add.le.r(Lk.Bd(d), 4n, 131070n, K4()))
  +hs = Gx5.NWB(p, Wn, hp, 10, 10n, {{==}}, Nt.le.lt(S, Nat.add({B}, 2n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(S, {B}, Nat.add({B}, 2n), hSb, Nt.le.addr({B}, 2n)), hB2))
  +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(W, y)), Nat.add(Wn, Pk.lenn(y)), Equal.cong({L}, Nat, l => Pk.lenn(l), zw, BL.app(W, y), hz), Lk.lenn.app(W, y))
  +hge = Nt.le.nlt(Pk.lenn(zw), S, Nt.lt.le1(Pk.lenn(zw), S, LTRW(Pk.lenn(zw), Nat.add(Wn, Pk.lenn(y)), S, S, eZ, {{==}}, Nt.lt.addl(Wn, Pk.lenn(y), 10n, hk))))
  +h = Gx5.OW(d, zw, (p + 10 : U32), S, hs, n, Pk.lenn(zw), hn, hge, {B}, hSB, hB2, {c4v}, {c8v}, {c16v}, {c2v}, {AZ}, {XQ}, G1E(d, zw, (p + 10 : U32), n, {fv}))
  HFar{{Lk.ge.trans(U32.to_nat({XQ}), S, Pk.lenn(zw), h, hge)}}
''')
N=[f"nth(y, {i}n)" for i in range(10)]
FXLv="["+", ".join(["31","139","8"]+N[3:])+"]"
y10="dr(10n, y)"
REST3=conslist(N[3:], y10)
R4list="["+", ".join(N[4:])+"]"
w(f'''
# 10 bytes or more: the fixed part (hd_ok: ID1 ID2 CM, FLG below 32), FLG
# read at p + 3 (ghm F3), then the walk from p + 10
def HDB.l({CPT}, +hk: {{Nat.is_lt(Pk.lenn(y), 10n) == False{{}} : Bool}}) -> {HDT}:
  +e10 = SP10(y, hk)
  +hok2 = Equal.trans(Bool, Gf.hd_ok(S10(y)), Gf.hd_ok(y), True{{}}, Equal.cong({L}, Bool, l => Gf.hd_ok(l), S10(y), y, Equal.sym({L}, y, S10(y), e10)), hok)
  +hA = Arr.BP.and.l(Bool.and(U32.is_eq({N[0]}, 31), U32.is_eq({N[1]}, 139)), Bool.and(U32.is_eq({N[2]}, 8), U32.is_lt({N[3]}, 32)), hok2)
  +hB = Arr.BP.and.r(Bool.and(U32.is_eq({N[0]}, 31), U32.is_eq({N[1]}, 139)), Bool.and(U32.is_eq({N[2]}, 8), U32.is_lt({N[3]}, 32)), hok2)
  +e0 = Nt.ueq({N[0]}, 31, Arr.BP.and.l(U32.is_eq({N[0]}, 31), U32.is_eq({N[1]}, 139), hA))
  +e1 = Nt.ueq({N[1]}, 139, Arr.BP.and.r(U32.is_eq({N[0]}, 31), U32.is_eq({N[1]}, 139), hA))
  +e2 = Nt.ueq({N[2]}, 8, Arr.BP.and.l(U32.is_eq({N[2]}, 8), U32.is_lt({N[3]}, 32), hB))
  +hf = Arr.BP.and.r(U32.is_eq({N[2]}, 8), U32.is_lt({N[3]}, 32), hB)
  +hy10 = Equal.trans({L}, y, S10(y), BL.app({FXLv}, {y10}), e10, Gx1.CONS({N[0]}, 31, e0, Con{{{N[1]}, Con{{{N[2]}, {REST3}}}}}, Con{{139, Con{{8, {REST3}}}}}, Gx1.CONS({N[1]}, 139, e1, Con{{{N[2]}, {REST3}}}, Con{{8, {REST3}}}, Gx1.CONS({N[2]}, 8, e2, {REST3}, {REST3}, {{==}}))))
  +hz2 = Equal.trans({L}, zw, BL.app(W, y), BL.app(W, BL.app({FXLv}, {y10})), hz, Equal.cong({L}, {L}, l => BL.app(W, l), y, BL.app({FXLv}, {y10}), hy10))
  +hz1 = Equal.trans({L}, zw, BL.app(W, BL.app({FXLv}, {y10})), BL.app(BL.app(W, {FXLv}), {y10}), hz2, Equal.sym({L}, BL.app(BL.app(W, {FXLv}), {y10}), BL.app(W, BL.app({FXLv}, {y10})), Lk.app.assoc(W, {FXLv}, {y10})))
  +hbF = Equal.trans(Bool, Sp.is_bytes(BL.app({FXLv}, {y10})), Sp.is_bytes(y), True{{}}, Equal.cong({L}, Bool, l => Sp.is_bytes(l), BL.app({FXLv}, {y10}), y, Equal.sym({L}, y, BL.app({FXLv}, {y10}), hy10)), Gf.IBR(zw, W, y, hz, isb))
  +hfb = Arr.BP.and.l(U32.is_lt({N[3]}, 256), Sp.is_bytes(BL.app({R4list}, {y10})), Arr.BP.and.r(U32.is_lt(8, 256), Sp.is_bytes(Con{{{N[3]}, BL.app({R4list}, {y10})}}), Arr.BP.and.r(U32.is_lt(139, 256), Sp.is_bytes(Con{{8, Con{{{N[3]}, BL.app({R4list}, {y10})}}}}), Arr.BP.and.r(U32.is_lt(31, 256), Sp.is_bytes(Con{{139, Con{{8, Con{{{N[3]}, BL.app({R4list}, {y10})}}}}}}), hbF))))
  +ef = Equal.cong(Array<U32> & U32, U32, r => Gx3.sq(r), Words.byte_at({AZ}, (p + 3 : U32)), ({AZ}, {N[3]}), Hm.F3(d, hd, h2, zw, hL, W, p, hp, {", ".join(N[3:])}, Nil{{}}, Nil{{}}, Nil{{}}, hfb, {y10}, hz2))
  +hs0 = H5.WA(d, h2, zw, hL, p, W, hp, 10, {FXLv}, {{==}}, {y10}, hz1)
  +eQ = Equal.cong(U32, U32, v => xend(d, zw, (p + 10 : U32), n, v), {fv}, {N[3]}, ef)
  +hzB = {hzB}
  +hB2 = PBX(d, h29)
  HB1(d, hd, h2, zw, hL, n, hn, isb, W, y, p, {B}, hzB, hB2, {", ".join(N[3:4])}, hf, {", ".join(N[4:])}, {y10}, hy10, hz1, (p + 10 : U32), eQ, STX(U32.is_ne(U32.and({N[3]}, 4), 0), d, hd, h2, zw, hL, isb, BL.app(W, {FXLv}), {y10}, hz1, (p + 10 : U32), hs0, {B}, ZB2(d, zw, hL), hB2))

def HDB.k(k: Bool, {CPT}, +hk: {{Nat.is_lt(Pk.lenn(y), 10n) == k : Bool}}) -> {HDT}:
  match k:
    case True{{}}:
      HDB.s({CAT}, hk)
    case False{{}}:
      HDB.l({CAT}, hk)

# Exported: the fast path backwards. The member at p = |W| of the window
# zw = W ++ y (bytes, packed at depth d < 29 as AZ, n = |zw|) whose bytes
# pass hd_ok (gx1 HDM): gz_body_at's end xq (CH) is past SPEC.bend's
# header and its CRC16 (each optional field as FLG says), or at or past
# the window's end
def HDB({CPT}) -> {HDT}:
  HDB.k(Nat.is_lt(Pk.lenn(y), 10n), {CAT}, {{==}})
''')
s = s + "".join(out)

# HDC
H = "G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)"
F10 = "[31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]"
def Y(c): return f"BL.app({F10}, BL.app(ex, BL.app(nm, BL.app(cm, BL.app({c}, rest)))))"
def Q(c): return f"Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, {F10}), ex), nm), cm), {c}))"
T = "List<&2, U32>"
B = "Bool"
AZ = "H2.AZ(d, zw)"
def pre(): return (f"+d: Nat, +hd: {{Nat.is_lt(d, 32n) == True{{}} : Bool}}, +h2: {{Nat.is_lt(2n+d, 32n) == True{{}} : Bool}}, +zw: {T}, +hL: {{Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{{}} : Bool}}, +n: U32, "
  f"+W: {T}, +y: {T}, +hz: {{zw == BL.app(W, y) : {T}}}, +p: U32, +hp: {{U32.to_nat(p) == Pk.lenn(W) : Nat}}, "
  f"+flg: U32, +hf: {{U32.is_lt(flg, 32) == True{{}} : Bool}}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: {T}, +nm: {T}, +cm: {T}")
def tail(c, plus=True):
  pl = "+" if plus else ""
  cdecl = f"{pl}c16: {T}, " if c == "c16" else "+c0: U32, +c1: U32, "
  cl = "c16" if c == "c16" else "[c0, c1]"
  return (f"{cdecl}+rest: {T}, +hy: {{y == {Y(cl)} : {T}}}, +hq: {{U32.to_nat(xq(d, zw, p, n)) == {Q(cl)} : Nat}}, "
    f"+hT: {{Gzh.hcrc_at({AZ}, p, xq(d, zw, p, n)) == ({AZ}, True{{}}) : Array<U32> & Bool}}")
def args(c):
  cs = "c16" if c == "c16" else "c0, c1"
  return f"d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, {cs}, rest, hy, hq, hT"
def yb(c):
  E = f"List.append(&2, U32, {H}, List.append(&2, U32, {c}, rest))"
  return f"""  +eWy = Equal.trans({T}, List.append(&2, U32, W, y), BL.app(W, y), zw, Gh4.LA(W, y), Equal.sym({T}, zw, BL.app(W, y), hz))
  +hyb = Gh4.IAR(W, y, Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, W, y)), Sp.is_bytes(zw), True{{}}, Equal.cong({T}, Bool, l => Sp.is_bytes(l), List.append(&2, U32, W, y), zw, eWy), isb))
  +eE = Equal.trans({T}, {E}, {Y(c)}, y, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, {c}, rest), Equal.sym({T}, y, {Y(c)}, hy))
  +hE = Equal.trans(Bool, Sp.is_bytes({E}), Sp.is_bytes(y), True{{}}, Equal.cong({T}, Bool, l => Sp.is_bytes(l), {E}, y, eE), hyb)
"""
ISB = f"+isb: {{Sp.is_bytes(zw) == True{{}} : Bool}}"
out2 = f"""
# The header's CRC16 (HDC)
# ------------------------
# From HDB's HOk and hcrc_at passing at its end xq: the header is bytes
# (Member's hby) and FHCRC's check holds (h16). FHCRC clear: C2 is the
# empty CRC16; set: C2 makes it two bytes, and a wrong one fails hcrc_at
# there (ghm's HMB), against the reader's pass.

# a pair's Bool
def sb(r: Array<U32> & Bool) -> Bool:
  (a, b) = r
  b

# the header and its CRC16 with the rest are bytes
def HDY({pre()}, {ISB}, +c16: {T}, +rest: {T}, +hy: {{y == {Y("c16")} : {T}}}) -> {{Sp.is_bytes({H}) == True{{}} : Bool}}:
{yb("c16")}  Gh4.IAL({H}, List.append(&2, U32, c16, rest), hE)

def HDR({pre()}, {ISB}, +c16: {T}, +rest: {T}, +hy: {{y == {Y("c16")} : {T}}}) -> {{Sp.is_bytes(List.append(&2, U32, c16, rest)) == True{{}} : Bool}}:
{yb("c16")}  Gh4.IAR({H}, List.append(&2, U32, c16, rest), hE)

# two CRC16 bytes: a wrong value would fail hcrc_at
def HDC.v({pre()}, {tail("c01")}, +hs: {{G.flag(flg, 1n) == True{{}} : Bool}}, +hby: {{Sp.is_bytes({H}) == True{{}} : Bool}}, +hb0: {{U32.is_lt(c0, 256) == True{{}} : Bool}}, +hb1: {{U32.is_lt(c1, 256) == True{{}} : Bool}}, b: Bool, +hb: {{G.hcrc_ok.if({H}, [c0, c1], True{{}}) == b : Bool}}) -> {{G.hcrc_ok.if({H}, [c0, c1], True{{}}) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      hb
    case False{{}}:
      +hzR = Equal.trans({T}, zw, BL.app(W, y), BL.app(W, {Y("[c0, c1]")}), hz, Equal.cong({T}, {T}, l => BL.app(W, l), y, {Y("[c0, c1]")}, hy))
      +hbad = Equal.trans(Bool, G.hcrc_ok(flg, {H}, [c0, c1]), G.hcrc_ok.if({H}, [c0, c1], True{{}}), False{{}}, Equal.cong(Bool, Bool, s => G.hcrc_ok.if({H}, [c0, c1], s), G.flag(flg, 1n), True{{}}, hs), hb)
      +hF = Hm.HMB(d, hd, h2, zw, hL, W, p, hp, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, rest, hzR, xq(d, zw, p, n), hq, W7.LT256(flg, hf), hs, hby, hb0, hb1, hbad)
      +eP = Equal.trans(Array<U32> & Bool, ({AZ}, False{{}}), Gzh.hcrc_at({AZ}, p, xq(d, zw, p, n)), ({AZ}, True{{}}), Equal.sym(Array<U32> & Bool, Gzh.hcrc_at({AZ}, p, xq(d, zw, p, n)), ({AZ}, False{{}}), hF), hT)
      Nt.clash.ft({{G.hcrc_ok.if({H}, [c0, c1], True{{}}) == True{{}} : Bool}}, Equal.cong(Array<U32> & Bool, Bool, r => sb(r), ({AZ}, False{{}}), ({AZ}, True{{}}), eP))

# FHCRC set: C2 gives the CRC16's two bytes
def HDC.t({pre()}, {ISB}, {tail("c16")}, +hs: {{G.flag(flg, 1n) == True{{}} : Bool}}, +h16: {{H2.C2(c16, True{{}}) == True{{}} : Bool}}) -> {{G.hcrc_ok.if({H}, c16, True{{}}) == True{{}} : Bool}}:
  match c16:
    case Nil{{}}:
      Nt.clash.ft({{G.hcrc_ok.if({H}, Nil{{}}, True{{}}) == True{{}} : Bool}}, h16)
    case Con{{+c0, +t1}}:
      match t1:
        case Nil{{}}:
          Nt.clash.ft({{G.hcrc_ok.if({H}, [c0], True{{}}) == True{{}} : Bool}}, h16)
        case Con{{+c1, +t2}}:
          match t2:
            case Nil{{}}:
              +hcr = HDR(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, [c0, c1], rest, hy)
              +hb0 = Arr.BP.and.l(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hcr)
              +hb1 = Arr.BP.and.l(U32.is_lt(c1, 256), Sp.is_bytes(rest), Arr.BP.and.r(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hcr))
              +hby = HDY(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, [c0, c1], rest, hy)
              HDC.v({args("c01")}, hs, hby, hb0, hb1, G.hcrc_ok.if({H}, [c0, c1], True{{}}), {{==}})
            case Con{{+c2, +t3}}:
              Nt.clash.ft({{G.hcrc_ok.if({H}, Con{{c0, Con{{c1, Con{{c2, t3}}}}}}, True{{}}) == True{{}} : Bool}}, h16)

def HDC.s(set: Bool, {pre()}, {ISB}, {tail("c16")}, +hs: {{G.flag(flg, 1n) == set : Bool}}, +h16: {{H2.C2(c16, set) == True{{}} : Bool}}) -> {{G.hcrc_ok.if({H}, c16, set) == True{{}} : Bool}}:
  match set:
    case False{{}}:
      h16
    case True{{}}:
      HDC.t(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, c16, rest, hy, hq, hT, hs, h16)

# Exported: HOk's header with hcrc_at passing at xq: FHCRC's check holds
def HDC({pre()}, {ISB}, {tail("c16")}, +h16: {{H2.C2(c16, G.flag(flg, 1n)) == True{{}} : Bool}}) -> {{G.hcrc_ok(flg, {H}, c16) == True{{}} : Bool}}:
  HDC.s(G.flag(flg, 1n), d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, c16, rest, hy, hq, hT, {{==}}, h16)
"""
if "import ./gzw7.bend as W7" not in s:
  s = s.replace("import ./gzwf.bend as Gf\n", "import ./gzwf.bend as Gf\nimport ./gzw7.bend as W7\n", 1)
s = s.rstrip("\n") + "\n" + out2

open(p, "w").write(s)
