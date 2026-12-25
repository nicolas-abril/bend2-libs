# Generates gsc.bend: the streaming reader's header walk over an input
# window that ends inside the member's header (HWC), dispatched field by
# field to gsw.bend's cases.
#   python3 gen_gsc.py > gsc.bend
import sys

A = "H2.AZ(d, z)"
AU = "Array<U32> & U32"
U = "Arr.C4.Nat.up(32n, 1n)"
L = "List<&2, U32>"
Z = "Pk.lenn(z)"
F10 = "[31, 139, 8, flg, m0, m1, m2, m3, xfl, os]"
R3 = "BL.app(c16, rest)"
R2 = f"BL.app(cm, {R3})"
R1 = f"BL.app(nm, {R2})"
R0 = f"BL.app(ex, {R1})"
P0 = f"BL.app(W, {F10})"
P1 = f"BL.app({P0}, ex)"
P2 = f"BL.app({P1}, nm)"
P3 = f"BL.app({P2}, cm)"
P4 = f"BL.app({P3}, c16)"
ZF = f"BL.app(W, BL.app({F10}, {R0}))"
FE = "U32.is_ne(U32.and(flg, 4), 0)"
FN = "U32.is_ne(U32.and(flg, 8), 0)"
FC = "U32.is_ne(U32.and(flg, 16), 0)"
FH = "U32.is_ne(U32.and(flg, 2), 0)"
p0 = "(w + 10 : U32)"


def ln(x):
    return f"Pk.lenn({x})"


def lt(a, b, v):
    return f"{{Nat.is_lt({a}, {b}) == {v} : Bool}}"


def WALK(fe=FE, fn=FN, fc=FC, fh=FH):
    return f"Gzh.skip_n(Gzh.skip_nul(Gzh.skip_nul(Gzh.skip_extra(({A}, {p0}), {fe}), n, {fn}), n, {fc}), 2, {fh})"


KZ = "Nat.add(Pk.lenn(z), 65600n)"
RES = f"Gh.HQ({A}, {WALK()}, {Z}, {KZ})"

# gsw's context
CPD = ("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, "
       "+hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, "
       "+Qt: Nat, +hK: {Nat.is_lt(Nat.add(Pk.lenn(z), 131072n), " + U + ") == True{} : Bool}")
CPA = "d, hd, h2, z, hL, n, hn, Qt, hK"


def GSW(V, hV):
    # gsw's context with its bound Qt taken as V (V <= |z| + 65600: hV)
    return f"d, hd, h2, z, hL, n, hn, {V}, KV({V}, {Z}, {hV}, hK)"


def HQV(walk, V, hV, h):
    # gsw's result below V + 512, so below |z| + 65600 + 512
    return f"HQV({A}, {walk}, {Z}, {V}, {KZ}, {hV}, {h})"

# the member's layout and the facts every case takes
CXL = [
    ("w", "U32"), ("W", L), ("flg", "U32"), ("m0", "U32"), ("m1", "U32"), ("m2", "U32"), ("m3", "U32"), ("xfl", "U32"), ("os", "U32"),
    ("ex", L), ("nm", L), ("cm", L), ("c16", L), ("rest", L),
    ("hp0", f"{{U32.to_nat({p0}) == {ln(P0)} : Nat}}"),
    ("hb4", lt(f"Nat.add(4n, {ln(P0)})", "Lk.Bd(d)", "True{}")),
    ("hz0", f"{{z == List.take(&2, U32, BL.app({P0}, {R0}), {Z}) : {L}}}"),
    ("hQ", f"{{{ln(P4)} == Qt : Nat}}"), ("hcut", lt(Z, "Qt", "True{}")),
    ("o0", lt("Qt", ln(P0), "False{}")), ("o1", lt("Qt", ln(P1), "False{}")),
    ("hbx", "{Sp.is_bytes(ex) == True{} : Bool}"), ("hbn", "{Sp.is_bytes(nm) == True{} : Bool}"), ("hbc", "{Sp.is_bytes(cm) == True{} : Bool}"),
    ("hxe", f"{{G.extra_ok.if(ex, {FE}) == True{{}} : Bool}}"), ("hnz", f"{{G.zstr_ok.if(nm, {FN}) == True{{}} : Bool}}"),
    ("hcz", f"{{G.zstr_ok.if(cm, {FC}) == True{{}} : Bool}}"), ("h16e", f"{{H2.C2(c16, {FH}) == True{{}} : Bool}}"),
]
CX = CPD + ", " + ", ".join(f"+{a}: {t}" for a, t in CXL)
CA = CPA + ", " + ", ".join(a for a, t in CXL)


def RR(a, b, c, v, e, h):
    return f"RR({a}, {b}, {c}, {v}, {e}, {h})"


def LA(x, y):
    return f"Lk.lenn.app({x}, {y})"


def NADD(x, y):
    return f"Nat.add({ln(x)}, {ln(y)})"


def HQR(walk2, e, h):
    return f"HQR({A}, {WALK()}, {walk2}, {Z}, {KZ}, {e}, {h})"


def FLAGEQ(var, b2, eq):
    # the walk with one flag variable b for the flag expr var, at var and b2
    pass


def CONGW(which, val, ef):
    args = {"fe": FE, "fn": FN, "fc": FC, "fh": FH}
    lam = dict(args)
    lam[which] = "b"
    tgt = dict(args)
    tgt[which] = val
    return (f"Equal.cong(Bool, {AU}, b => {WALK(lam['fe'], lam['fn'], lam['fc'], lam['fh'])}, {args[which]}, {val}, {ef})",
            WALK(tgt["fe"], tgt["fn"], tgt["fc"], tgt["fh"]))


def ZGO(xs, flag, hif):
    # zstr_ok.go(xs) from zstr_ok.if(xs, flag) and flag == True (ef)
    return (f"Equal.trans(Bool, G.zstr_ok.if({xs}, True{{}}), G.zstr_ok.if({xs}, {flag}), True{{}}, "
            f"Equal.cong(Bool, Bool, b => G.zstr_ok.if({xs}, b), True{{}}, {flag}, Equal.sym(Bool, {flag}, True{{}}, ef)), {hif})")


def CUTNUL(ind, P, X, R, hzP, g, e, flag, hif, hb):
    """the lets of a window cut in the NUL field X after P: hzc, hk, ef, hnzk, hbk"""
    k = f"Nat.sub({Z}, {ln(P)})"
    LEN = f"List.length(&2, U32, {X})"
    KL = f"Nat.sub({LEN}, 1n)"
    s = ""
    s += f"{ind}+hzc = Gh.WCUT(z, {P}, {X}, {R}, {hzP}, {g}, {e})\n"
    s += f"{ind}+hk = Gh.WK(z, {P}, {X}, {g}, {e})\n"
    s += f"{ind}+ef = Gh.ON.z({flag}, {X}, {hif}, Gh.POS({k}, {ln(X)}, hk))\n"
    s += f"{ind}+hgo = {ZGO(X, flag, hif)}\n"
    s += (f"{ind}+hall = Arr.BP.and.r(G.bytes_eq(List.drop(&2, U32, {X}, {KL}), [0]), G.all_nonzero(List.take(&2, U32, {X}, {KL})), hgo)\n")
    s += (f"{ind}+hkL = Gh.SUB1({k}, {LEN}, {RR(k, ln(X), LEN, 'True{}', f'Equal.sym(Nat, {LEN}, {ln(X)}, H2.lenL({X}))', 'hk')})\n")
    s += f"{ind}+hnzk = Gh.NZT({X}, {k}, {KL}, hall, hkL)\n"
    s += f"{ind}+hbk = Gh.BYT({X}, {k}, {hb})\n"
    return s, k


out = []
w = out.append
w("""# The streaming reader's header walk over an input window that ends inside
# the member's header (law source_complete; gralha-deflate's PROOF-PLAN.md,
# "Streaming"). HWC: the window z is the first |z| bytes of W (the bytes
# before the member) then the member (its 10 fixed bytes, the optional
# fields, the CRC16, then the rest), at least FLG in it but not the whole
# header (|z| < Qt, the header's end); the walk from w (gzip.bend's
# gz_body_from, as hd_magic runs it) ends at or past the window's end and
# below |z| + 65600 + 512 (gsh's HQ with its bound |z| + 65600), so the
# reader asks for more input. The bound is on the window, not on Qt: a
# header can be longer than 2^32 bytes (FNAME, FCOMMENT), the window not
# (hK: |z| + 2^17 < 2^32); each case calls gsw with its own bound V (the
# position the walk is known to stay below, V <= |z| + 65600) and HQV
# weakens it. The cases,
# by where the window ends: before the optional fields (gsw C0), in the
# extra field (DE.m), FNAME (CN), FCOMMENT (CC), the CRC16 (CH); a field the
# window ends in is not empty, so its flag is set.
# Generated by gen_gsc.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gch5.bend as H5
import ./gsh.bend as Gh
import ./gsw.bend as Gsw
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# Small facts
# -----------

def RR(+a: Nat, +b: Nat, +c: Nat, +v: Bool, +e: {b == c : Nat}, +h: {Nat.is_lt(a, b) == v : Bool}) -> {Nat.is_lt(a, c) == v : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, c), Nat.is_lt(a, b), v, Equal.cong(Nat, Bool, x => Nat.is_lt(a, x), c, b, Equal.sym(Nat, b, c, e)), h)

def RL(+a: Nat, +b: Nat, +c: Nat, +v: Bool, +e: {a == b : Nat}, +h: {Nat.is_lt(a, c) == v : Bool}) -> {Nat.is_lt(b, c) == v : Bool}:
  Equal.trans(Bool, Nat.is_lt(b, c), Nat.is_lt(a, c), v, Equal.cong(Nat, Bool, x => Nat.is_lt(x, c), b, a, Equal.sym(Nat, a, b, e)), h)

# X ++ Y within Qt: X too
def PLE(+X: List<&2, U32>, +Y: List<&2, U32>, +Qt: Nat, +h: {Nat.is_lt(Qt, Pk.lenn(BL.app(X, Y))) == False{} : Bool}) -> {Nat.is_lt(Qt, Pk.lenn(X)) == False{} : Bool}:
  Nt.le.nlt(Pk.lenn(X), Qt, Nt.le.trans(Pk.lenn(X), Pk.lenn(BL.app(X, Y)), Qt, Nt.nlt.le(Pk.lenn(X), Pk.lenn(BL.app(X, Y)), Gh.GEA(X, Y)), Nt.nlt.le(Pk.lenn(BL.app(X, Y)), Qt, h)))

def A414(a: Nat) -> {Nat.add(4n, Nat.add(a, 10n)) == Nat.add(a, 14n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(4n, Nat.add(p, 10n)), Nat.add(p, 14n), A414(p))

# a CRC16 that is the two bytes le16(v) has length 2
def C16L(+c16: List<&2, U32>, +v: U32, +h: {G.bytes_eq(c16, G.le16(v)) == True{} : Bool}) -> {Pk.lenn(c16) == 2n : Nat}:
  Gh.C16(c16, (v .&. 255 : U32), ((v >> 8n : U32) .&. 255 : U32), h)

# a CRC16 of FHCRC's shape (gch2's C2) when set has length 2
def C2L(c16: List<&2, U32>, +h: {H2.C2(c16, True{}) == True{} : Bool}) -> {Pk.lenn(c16) == 2n : Nat}:
  match c16:
    case Nil{}:
      Nt.clash.ft({Pk.lenn(Nil{}) == 2n : Nat}, h)
    case Con{+a, +r}:
      match r:
        case Nil{}:
          Nt.clash.ft({Pk.lenn(Con{a, Nil{}}) == 2n : Nat}, h)
        case Con{+b, +r2}:
          match r2:
            case Nil{}:
              {==}
            case Con{+c, +r3}:
              Nt.clash.ft({Pk.lenn(Con{a, Con{b, Con{c, r3}}}) == 2n : Nat}, h)

# a CRC16 of C2's shape with bytes: the flag is set
def ON.c(b: Bool, +xs: List<&2, U32>, +h: {H2.C2(xs, b) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(xs)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      match xs:
        case Nil{}:
          Nt.clash.ft({False{} == True{} : Bool}, hne)
        case Con{+x, +t}:
          Nt.clash.ft({False{} == True{} : Bool}, h)

# 2^32 beyond a bound on the window: X <= |z| + c, c <= 2^17
def ZKU(+X: Nat, +Z: Nat, +c: Nat, +hc: {Nat.is_lt(c, 131073n) == True{} : Bool}, +h: {Nat.is_lt(X, 1n+Nat.add(Z, c)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(Z, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.le.lt(X, Nat.add(Z, 131072n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(X, Nat.add(Z, c), Nat.add(Z, 131072n), h, Nt.add.le.r(Z, c, 131072n, hc)), hK)

# X <= |z|: below 2^32
def ZK0(+X: Nat, +Z: Nat, +h: {Nat.is_lt(X, 1n+Z) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(Z, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.le.lt(X, Nat.add(Z, 131072n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(X, Z, Nat.add(Z, 131072n), h, Nt.le.addr(Z, 131072n)), hK)

# a bound V <= |z| + 65600 leaves room for gsw's V + 512
def KV(+V: Nat, +Z: Nat, +hV: {Nat.is_lt(Nat.add(Z, 65600n), V) == False{} : Bool}, +hK: {Nat.is_lt(Nat.add(Z, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(V, 512n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 = Nt.add.le.l(V, Nat.add(Z, 65600n), 512n, Nt.nlt.le(V, Nat.add(Z, 65600n), hV))
  ZKU(Nat.add(V, 512n), Z, Nat.add(65600n, 512n), {==}, Nt.le.rwb(Nat.add(V, 512n), Nat.add(Nat.add(Z, 65600n), 512n), Nat.add(Z, Nat.add(65600n, 512n)), Arr.C4.Nat.add_assoc(Z, 65600n, 512n), h1), hK)

# V <= |z| + c, c <= 65600: V within the bound
def VLE(+V: Nat, +Z: Nat, +c: Nat, +hc: {Nat.is_lt(c, 65601n) == True{} : Bool}, +h: {Nat.is_lt(V, 1n+Nat.add(Z, c)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Z, 65600n), V) == False{} : Bool}:
  Nt.le.nlt(V, Nat.add(Z, 65600n), Nt.le.trans(V, Nat.add(Z, c), Nat.add(Z, 65600n), h, Nt.add.le.r(Z, c, 65600n, hc)))

# q + 1024 below 2^32 for q below |z| + 65600 + 512
def QK(+Q: Nat, +Z: Nat, +hlt: {Nat.is_lt(Q, Nat.add(Nat.add(Z, 65600n), 512n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(Z, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, 1024n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +b1 = Nt.lt.add2(Q, Nat.add(Nat.add(Z, 65600n), 512n), 1024n, 1024n, hlt, Nt.le.refl(1024n))
  +e = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Z, 65600n), 512n), 1024n), Nat.add(Nat.add(Z, 65600n), Nat.add(512n, 1024n)), Nat.add(Z, Nat.add(65600n, Nat.add(512n, 1024n))), Arr.C4.Nat.add_assoc(Nat.add(Z, 65600n), 512n, 1024n), Arr.C4.Nat.add_assoc(Z, 65600n, Nat.add(512n, 1024n)))
  ZKU(Nat.add(Q, 1024n), Z, Nat.add(65600n, Nat.add(512n, 1024n)), {==}, Nt.lt.le1(Nat.add(Q, 1024n), Nat.add(Z, Nat.add(65600n, Nat.add(512n, 1024n))), Nt.lt.sub2(Nat.add(Q, 1024n), Nat.add(Z, Nat.add(65600n, Nat.add(512n, 1024n))), Nat.add(Nat.add(Nat.add(Z, 65600n), 512n), 1024n), Equal.sym(Nat, Nat.add(Nat.add(Nat.add(Z, 65600n), 512n), 1024n), Nat.add(Z, Nat.add(65600n, Nat.add(512n, 1024n))), e), b1)), hK)

# a * b <= a * c for b <= c
def MLE(a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(a, b), 1n+Nat.mul(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.add.le(b, Nat.mul(p, b), c, Nat.mul(p, c), h, MLE(p, b, c, h))

def E256() -> {U32.to_nat(256) == 256n : Nat}:
  {==}

# XLEN, two bytes, is below 2^16
def XB(+x0: U32, +x1: U32, +h0: {U32.is_lt(x0, 256) == True{} : Bool}, +h1: {U32.is_lt(x1, 256) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((x0 + 256 * x1 : U32)), 65536n) == True{} : Bool}:
  +a0 = Nt.u.lt(x0, 256, h0)
  +m1 = MLE(256n, U32.to_nat(x1), 255n, Nt.u.lt(x1, 256, h1))
  +hm = Nt.le.lt(Nat.mul(256n, U32.to_nat(x1)), Nat.mul(256n, 255n), Arr.C4.Nat.up(32n, 1n), m1, {==})
  +hm2 = Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(256), U32.to_nat(x1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.mul(256n, U32.to_nat(x1)), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.mul(v, U32.to_nat(x1)), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(256), 256n, E256()), hm)
  +em = Equal.trans(Nat, U32.to_nat(U32.mul(256, x1)), Nat.mul(U32.to_nat(256), U32.to_nat(x1)), Nat.mul(256n, U32.to_nat(x1)), Nt.mulfit(256, x1, hm2), Equal.cong(Nat, Nat, v => Nat.mul(v, U32.to_nat(x1)), U32.to_nat(256), 256n, E256()))
  +hs = Nt.lt.add2(U32.to_nat(x0), 256n, Nat.mul(256n, U32.to_nat(x1)), Nat.mul(256n, 255n), a0, m1)
  +eu = Gh.UA(x0, (256 * x1 : U32), U32.to_nat(x0), Nat.mul(256n, U32.to_nat(x1)), {==}, em, Nt.lt.le2(Nat.add(U32.to_nat(x0), Nat.mul(256n, U32.to_nat(x1))), Nat.add(256n, Nat.mul(256n, 255n)), Arr.C4.Nat.up(32n, 1n), hs, {==}))
  Nt.lt.le2(U32.to_nat((x0 + 256 * x1 : U32)), Nat.add(256n, Nat.mul(256n, 255n)), 65536n, Nt.lt.rw(U32.to_nat((x0 + 256 * x1 : U32)), Nat.add(U32.to_nat(x0), Nat.mul(256n, U32.to_nat(x1))), Nat.add(256n, Nat.mul(256n, 255n)), eu, hs), {==})

# an extra field (XLEN, then XLEN bytes) is below 65538 bytes
def EXL(ex: List<&2, U32>, +hgo: {G.extra_ok.go(ex) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(ex), 65538n) == True{} : Bool}:
  match ex:
    case Nil{}:
      Nt.clash.ft({Nat.is_lt(Pk.lenn([]), 65538n) == True{} : Bool}, hgo)
    case Con{+x0, +mm}:
      match mm:
        case Nil{}:
          Nt.clash.ft({Nat.is_lt(Pk.lenn([x0]), 65538n) == True{} : Bool}, hgo)
        case Con{+x1, +data}:
          +hb0 = Arr.BP.and.l(U32.is_lt(x0, 256), Sp.is_bytes(Con{x1, data}), hbx)
          +hb1 = Arr.BP.and.l(U32.is_lt(x1, 256), Sp.is_bytes(data), Arr.BP.and.r(U32.is_lt(x0, 256), Sp.is_bytes(Con{x1, data}), hbx))
          +eL = Equal.trans(Nat, U32.to_nat((x0 + 256 * x1 : U32)), List.length(&2, U32, data), Pk.lenn(data), Equal.sym(Nat, List.length(&2, U32, data), U32.to_nat((x0 + 256 * x1 : U32)), Pk.eq.true(List.length(&2, U32, data), U32.to_nat((x0 + 256 * x1 : U32)), hgo)), H2.lenL(data))
          Nt.lt.rw(Pk.lenn(data), U32.to_nat((x0 + 256 * x1 : U32)), 65536n, Equal.sym(Nat, U32.to_nat((x0 + 256 * x1 : U32)), Pk.lenn(data), eL), XB(x0, x1, hb0, hb1))

# |W| + 10 <= |z| + 6 when |W| + 4 <= |z|
def P06(+Wl: Nat, +P0: Nat, +Z: Nat, +e: {P0 == Nat.add(Wl, 10n) : Nat}, +h4: {Nat.is_lt(Z, Nat.add(Wl, 4n)) == False{} : Bool}) -> {Nat.is_lt(P0, 1n+Nat.add(Z, 6n)) == True{} : Bool}:
  +e2 = Equal.trans(Nat, P0, Nat.add(Wl, 10n), Nat.add(Nat.add(Wl, 4n), 6n), e, Equal.sym(Nat, Nat.add(Nat.add(Wl, 4n), 6n), Nat.add(Wl, 10n), Arr.C4.Nat.add_assoc(Wl, 4n, 6n)))
  Nt.le.rw(P0, Nat.add(Nat.add(Wl, 4n), 6n), Nat.add(Z, 6n), e2, Nt.add.le.l(Nat.add(Wl, 4n), Z, 6n, Nt.nlt.le(Nat.add(Wl, 4n), Z, h4)))

# the walk's result below a smaller bound V is below K
def HQV(-a: Array<U32>, -r: Array<U32> & U32, +N: Nat, +V: Nat, +K: Nat, +hV: {Nat.is_lt(K, V) == False{} : Bool}, h: Gh.HQ(a, r, N, V)) -> Gh.HQ(a, r, N, K):
  match h:
    case (+q, rr):
      match rr:
        case (+e, rr2):
          match rr2:
            case (+lo, +hi):
              (q, (e, (lo, Nt.lt.le2(U32.to_nat(q), Nat.add(V, 512n), Nat.add(K, 512n), hi, Nt.add.le.l(V, K, 512n, Nt.nlt.le(V, K, hV))))))

# the walk's result moved along an equation
def HQR(-a: Array<U32>, -r1: Array<U32> & U32, -r2: Array<U32> & U32, +N: Nat, +Qt: Nat, +e: {r1 == r2 : Array<U32> & U32}, h: Gh.HQ(a, r2, N, Qt)) -> Gh.HQ(a, r1, N, Qt):
  match h:
    case (+q, rr):
      match rr:
        case (+e2, +t):
          (q, (Equal.trans(Array<U32> & U32, r1, r2, (a, q), e, e2), t))

# The cases
# ---------
""")

# HW5: cm whole, the window ends in the CRC16
w(f"""
# FCOMMENT whole in the window: it ends in the CRC16, so FHCRC is set and
# the header is 2 bytes past it
def HW5({CX}, +g3: {lt(Z, ln(P3), 'False{}')}, +q2: U32, +es2: {{Gzh.skip_nul(Gzh.skip_extra(({A}, {p0}), {FE}), n, {FN}) == ({A}, q2) : {AU}}}, s3: H2.RS({A}, Gzh.skip_nul(({A}, q2), n, {FC}), {NADD(P2, 'cm')})) -> {RES}:
  match s3:
    case (+q3, r3):
      match r3:
        case (+es3, +hq3):
          +es3c = Equal.trans({AU}, Gzh.skip_nul(Gzh.skip_nul(Gzh.skip_extra(({A}, {p0}), {FE}), n, {FN}), n, {FC}), Gzh.skip_nul(({A}, q2), n, {FC}), ({A}, q3), Equal.cong({AU}, {AU}, r => Gzh.skip_nul(r, n, {FC}), Gzh.skip_nul(Gzh.skip_extra(({A}, {p0}), {FE}), n, {FN}), ({A}, q2), es2), es3)
          +hq3c = Equal.trans(Nat, U32.to_nat(q3), {NADD(P2, 'cm')}, {ln(P3)}, hq3, Equal.sym(Nat, {ln(P3)}, {NADD(P2, 'cm')}, {LA(P2, 'cm')}))
          +ecutP = {RR(Z, 'Qt', ln(P4), 'True{}', f'Equal.sym(Nat, {ln(P4)}, Qt, hQ)', 'hcut')}
          +hk = Gh.WK(z, {P3}, c16, g3, ecutP)
          +ef = ON.c({FH}, c16, h16e, Gh.POS(Nat.sub({Z}, {ln(P3)}), {ln('c16')}, hk))
          +hbe = Equal.trans(Bool, H2.C2(c16, True{{}}), H2.C2(c16, {FH}), True{{}}, Equal.cong(Bool, Bool, b => H2.C2(c16, b), True{{}}, {FH}, Equal.sym(Bool, {FH}, True{{}}, ef)), h16e)
          +e2 = C2L(c16, hbe)
          +eQ = Equal.trans(Nat, Qt, {ln(P4)}, Nat.add({ln(P3)}, 2n), Equal.sym(Nat, {ln(P4)}, Qt, hQ), Equal.trans(Nat, {ln(P4)}, {NADD(P3, 'c16')}, Nat.add({ln(P3)}, 2n), {LA(P3, 'c16')}, Equal.cong(Nat, Nat, x => Nat.add({ln(P3)}, x), {ln('c16')}, 2n, e2)))
          +hN = {RR(Z, 'Qt', f'Nat.add({ln(P3)}, 2n)', 'True{}', 'eQ', 'hcut')}
          +hV = VLE(Nat.add({ln(P3)}, 2n), {Z}, 2n, {{==}}, Nt.add.le.l({ln(P3)}, {Z}, 2n, Nt.nlt.le({ln(P3)}, {Z}, g3)))
          {HQR(CONGW('fh', 'True{}', 'ef')[1], CONGW('fh', 'True{}', 'ef')[0], HQV(CONGW('fh', 'True{}', 'ef')[1], f'Nat.add({ln(P3)}, 2n)', 'hV', f'Gsw.CH({GSW(f"Nat.add({ln(P3)}, 2n)", "hV")}, {p0}, {FE}, {FN}, {FC}, q3, {ln(P3)}, es3c, hq3c, hN, Pk.lt.irrefl(Nat.add({ln(P3)}, 2n)))'))}
""")

# HW4b: nm whole; split on Z < |P3|
lets, k = CUTNUL("      ", P2, "cm", R3, "hz2", "g2", "e3", FC, "hcz", "hbc")
w(f"""
# FNAME whole in the window: it ends in FCOMMENT (CC) or past it
def HW4b(b3: Bool, {CX}, +g2: {lt(Z, ln(P2), 'False{}')}, +q2: U32, +es2: {{Gzh.skip_nul(Gzh.skip_extra(({A}, {p0}), {FE}), n, {FN}) == ({A}, q2) : {AU}}}, +hq2: {{U32.to_nat(q2) == {ln(P2)} : Nat}}, +e3: {lt(Z, ln(P3), 'b3')}) -> {RES}:
  match b3:
    case True{{}}:
      +hz2 = Gh.RE(z, {P1}, nm, {R2}, Gh.RE(z, {P0}, ex, {R1}, hz0))
{lets}      {HQR(CONGW('fc', 'True{}', 'ef')[1], CONGW('fc', 'True{}', 'ef')[0], HQV(CONGW('fc', 'True{}', 'ef')[1], Z, f'VLE({Z}, {Z}, 0n, {{==}}, Nt.le.addr({Z}, 0n))', f'Gsw.CC({GSW(Z, f"VLE({Z}, {Z}, 0n, {{==}}, Nt.le.addr({Z}, 0n))")}, {p0}, {FE}, {FN}, q2, es2, {P2}, List.take(&2, U32, cm, {k}), hzc, hq2, hnzk, hbk, Pk.lt.irrefl({Z}), {FH})'))}
    case False{{}}:
      +hz2 = Gh.RE(z, {P1}, nm, {R2}, Gh.RE(z, {P0}, ex, {R1}, hz0))
      +hzf3 = Gh.WFULL(z, {P2}, cm, {R3}, hz2, e3)
      HW5({CA}, e3, q2, es2, H2.SN(d, hd, h2, z, hL, n, hn, {P2}, cm, List.take(&2, U32, {R3}, Nat.sub({Z}, {ln(P3)})), hzf3, q2, hq2, {FC}, hcz, hbc))
""")

w(f"""
def HW4({CX}, +g2: {lt(Z, ln(P2), 'False{}')}, +q1: U32, +es1: {{Gzh.skip_extra(({A}, {p0}), {FE}) == ({A}, q1) : {AU}}}, s2: H2.RS({A}, Gzh.skip_nul(({A}, q1), n, {FN}), {NADD(P1, 'nm')})) -> {RES}:
  match s2:
    case (+q2, r2):
      match r2:
        case (+es2, +hq2):
          +es2c = Equal.trans({AU}, Gzh.skip_nul(Gzh.skip_extra(({A}, {p0}), {FE}), n, {FN}), Gzh.skip_nul(({A}, q1), n, {FN}), ({A}, q2), Equal.cong({AU}, {AU}, r => Gzh.skip_nul(r, n, {FN}), Gzh.skip_extra(({A}, {p0}), {FE}), ({A}, q1), es1), es2)
          +hq2c = Equal.trans(Nat, U32.to_nat(q2), {NADD(P1, 'nm')}, {ln(P2)}, hq2, Equal.sym(Nat, {ln(P2)}, {NADD(P1, 'nm')}, {LA(P1, 'nm')}))
          HW4b(Nat.is_lt({Z}, {ln(P3)}), {CA}, g2, q2, es2c, hq2c, {{==}})
""")

lets, k = CUTNUL("      ", P1, "nm", R2, "hz1", "g1", "e2", FN, "hnz", "hbn")
w(f"""
# the extra field whole in the window: it ends in FNAME (CN) or past it
def HW3b(b2: Bool, {CX}, +g1: {lt(Z, ln(P1), 'False{}')}, +q1: U32, +es1: {{Gzh.skip_extra(({A}, {p0}), {FE}) == ({A}, q1) : {AU}}}, +hq1: {{U32.to_nat(q1) == {ln(P1)} : Nat}}, +e2: {lt(Z, ln(P2), 'b2')}) -> {RES}:
  match b2:
    case True{{}}:
      +hz1 = Gh.RE(z, {P0}, ex, {R1}, hz0)
{lets}      {HQR(CONGW('fn', 'True{}', 'ef')[1], CONGW('fn', 'True{}', 'ef')[0], HQV(CONGW('fn', 'True{}', 'ef')[1], Z, f'VLE({Z}, {Z}, 0n, {{==}}, Nt.le.addr({Z}, 0n))', f'Gsw.CN({GSW(Z, f"VLE({Z}, {Z}, 0n, {{==}}, Nt.le.addr({Z}, 0n))")}, {p0}, {FE}, q1, es1, {P1}, List.take(&2, U32, nm, {k}), hzc, hq1, hnzk, hbk, Pk.lt.irrefl({Z}), {FC}, {FH})'))}
    case False{{}}:
      +hz1 = Gh.RE(z, {P0}, ex, {R1}, hz0)
      +hzf2 = Gh.WFULL(z, {P1}, nm, {R2}, hz1, e2)
      HW4({CA}, e2, q1, es1, H2.SN(d, hd, h2, z, hL, n, hn, {P1}, nm, List.take(&2, U32, {R2}, Nat.sub({Z}, {ln(P2)})), hzf2, q1, hq1, {FN}, hnz, hbn))
""")

w(f"""
def HW3({CX}, +g1: {lt(Z, ln(P1), 'False{}')}, s1: H2.RS({A}, Gzh.skip_extra(({A}, {p0}), {FE}), {NADD(P0, 'ex')})) -> {RES}:
  match s1:
    case (+q1, r1):
      match r1:
        case (+es1, +hq1):
          +hq1c = Equal.trans(Nat, U32.to_nat(q1), {NADD(P0, 'ex')}, {ln(P1)}, hq1, Equal.sym(Nat, {ln(P1)}, {NADD(P0, 'ex')}, {LA(P0, 'ex')}))
          HW3b(Nat.is_lt({Z}, {ln(P2)}), {CA}, g1, q1, es1, hq1c, {{==}})
""")

w(f"""
# past the fixed bytes: the window ends in the extra field (DE.m) or past it
def HW2(b1: Bool, {CX}, +e0: {lt(ln(P0), Z, 'True{}')}, +e1: {lt(Z, ln(P1), 'b1')}) -> {RES}:
  match b1:
    case True{{}}:
      +e1a = {RR(Z, ln(P1), NADD(P0, 'ex'), 'True{}', LA(P0, 'ex'), 'e1')}
      +ef = Gh.ON.e({FE}, ex, hxe, Gh.NE0({ln(P0)}, {Z}, {ln('ex')}, e0, e1a))
      +hgo = Equal.trans(Bool, G.extra_ok.if(ex, True{{}}), G.extra_ok.if(ex, {FE}), True{{}}, Equal.cong(Bool, Bool, b => G.extra_ok.if(ex, b), True{{}}, {FE}, Equal.sym(Bool, {FE}, True{{}}, ef)), hxe)
      +hV = VLE({NADD(P0, 'ex')}, {Z}, 65537n, {{==}}, Nt.add.le({ln(P0)}, {ln('ex')}, {Z}, 65537n, Nt.lt.le1({ln(P0)}, {Z}, e0), EXL(ex, hgo, hbx)))
      {HQR(CONGW('fe', 'True{}', 'ef')[1], CONGW('fe', 'True{}', 'ef')[0], HQV(CONGW('fe', 'True{}', 'ef')[1], NADD(P0, 'ex'), 'hV', f'Gsw.DE.m({GSW(NADD(P0, "ex"), "hV")}, {p0}, {P0}, hp0, {R1}, ex, hz0, e0, e1a, Pk.lt.irrefl({NADD(P0, "ex")}), hgo, hbx, {FN}, {FC}, {FH})'))}
    case False{{}}:
      +hzf1 = Gh.WFULL(z, {P0}, ex, {R1}, hz0, e1)
      HW3({CA}, e1, H2.SE(d, hd, h2, z, hL, {P0}, ex, List.take(&2, U32, {R1}, Nat.sub({Z}, {ln(P1)})), hzf1, {p0}, hp0, {FE}, hxe, hbx))
""")

w(f"""
# the window ends before the optional fields (C0) or past their start
def HW1(b0: Bool, {CX}, +h4: {lt(Z, 'Nat.add(Pk.lenn(W), 4n)', 'False{}')}, +e0: {lt(ln(P0), Z, 'b0')}) -> {RES}:
  match b0:
    case False{{}}:
      +hV = VLE({ln(P0)}, {Z}, 6n, {{==}}, P06({ln('W')}, {ln(P0)}, {Z}, {LA('W', F10)}, h4))
      {HQV(WALK(), ln(P0), 'hV', f'Gsw.C0({GSW(ln(P0), "hV")}, {p0}, {ln(P0)}, hp0, e0, hb4, Pk.lt.irrefl({ln(P0)}), {FE}, {FN}, {FC}, {FH})')}
    case True{{}}:
      HW2(Nat.is_lt({Z}, {ln(P1)}), {CA}, e0, {{==}})
""")

# HWC
T = f"List.take(&2, U32, BL.app([m0, m1, m2, m3, xfl, os], {R0}), k)"
ZA = f"BL.app(W, Con{{31, Con{{139, Con{{8, Con{{flg, {T}}}}}}}}})"
Z3 = f"BL.app(BL.app(W, [31, 139, 8]), Con{{flg, {T}}})"
TOP = (f"+d: Nat, +hd: {{Nat.is_lt(d, 32n) == True{{}} : Bool}}, +h2: {{Nat.is_lt(2n+d, 32n) == True{{}} : Bool}}, +z: {L}, "
       f"+hL15: {lt(f'Nat.add({Z}, 15n)', 'Lk.Bd(d)', 'True{}')}, +n: U32, +hn: {{U32.to_nat(n) == {Z} : Nat}}, "
       f"+Qt: Nat, +hK: {lt(f'Nat.add({Z}, 131072n)', U, 'True{}')}, "
       f"+w: U32, +W: {L}, +hw: {{U32.to_nat(w) == {ln('W')} : Nat}}, "
       f"+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +os: U32, +ex: {L}, +nm: {L}, +cm: {L}, +c16: {L}, +rest: {L}, "
       f"+hzf: {{z == List.take(&2, U32, {ZF}, {Z}) : {L}}}, +h4: {lt(Z, 'Nat.add(Pk.lenn(W), 4n)', 'False{}')}, "
       f"+hQ: {{{ln(P4)} == Qt : Nat}}, +hcut: {lt(Z, 'Qt', 'True{}')}, "
       "+hfb: {U32.is_lt(flg, 256) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, "
       "+hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, "
       "+h16: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}")


def FLX(name, pred, fl, flagi, h):
    return (f"  +{name} = Equal.trans(Bool, {pred.format(fl)}, {pred.format(f'G.flag(flg, {flagi})')}, True{{}}, "
            f"Equal.cong(Bool, Bool, b => {pred.format('b')}, {fl}, G.flag(flg, {flagi}), H1.FL{flagi[0]}(flg)), {h})\n")


q4 = f"Equal.trans(Bool, Nat.is_lt(Qt, {ln(P4)}), Nat.is_lt(Qt, Qt), False{{}}, Equal.cong(Nat, Bool, x => Nat.is_lt(Qt, x), {ln(P4)}, Qt, hQ), Pk.lt.irrefl(Qt))"
w(f"""
# Exported: a window that holds FLG but ends inside the header: the walk
# ends at or past its end, below |z| + 65600 + 512 (hK: |z| + 2^17 below
# 2^32; Qt, the header's end, may be past 2^32)
def HWC({TOP}) -> Gh.HQ({A}, Gzh.gz_body_from(Words.byte_at({A}, (w + 3 : U32)), w, n), {Z}, {KZ}):
  +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
  +k = Nat.sub({Z}, Nat.add({ln('W')}, 4n))
  +eZ = Equal.trans(Nat, Nat.add({ln('W')}, Nat.add(4n, k)), Nat.add(Nat.add({ln('W')}, 4n), k), {Z}, Equal.sym(Nat, Nat.add(Nat.add({ln('W')}, 4n), k), Nat.add({ln('W')}, Nat.add(4n, k)), Arr.C4.Nat.add_assoc({ln('W')}, 4n, k)), DM.add_sub(Nat.add({ln('W')}, 4n), {Z}, h4))
  +hzA = Equal.trans({L}, z, List.take(&2, U32, {ZF}, {Z}), {ZA}, hzf,
    Equal.trans({L}, List.take(&2, U32, {ZF}, {Z}), List.take(&2, U32, {ZF}, Nat.add({ln('W')}, Nat.add(4n, k))), {ZA},
      Equal.cong(Nat, {L}, x => List.take(&2, U32, {ZF}, x), {Z}, Nat.add({ln('W')}, Nat.add(4n, k)), Equal.sym(Nat, Nat.add({ln('W')}, Nat.add(4n, k)), {Z}, eZ)),
      Gh.TKA(W, BL.app({F10}, {R0}), Nat.add(4n, k))))
  +hz3 = Equal.trans({L}, z, {ZA}, {Z3}, hzA, Equal.sym({L}, {Z3}, BL.app(W, BL.app([31, 139, 8], Con{{flg, {T}}})), Lk.app.assoc(W, [31, 139, 8], Con{{flg, {T}}})))
  +hp3 = H5.WA(d, h2, z, hL, w, W, hw, 3, [31, 139, 8], {{==}}, Con{{flg, {T}}}, hz3)
  +eF = H2.RD(d, hd, h2, z, hL, BL.app(W, [31, 139, 8]), Con{{flg, {T}}}, hz3, (w + 3 : U32), hp3)
  +eF2 = Equal.trans({AU}, Words.byte_at({A}, (w + 3 : U32)), ({A}, U32.and(flg, 255)), ({A}, flg), eF, Equal.cong(U32, {AU}, v => ({A}, v), U32.and(flg, 255), flg, Nt.M255(flg, hfb)))
  +eW = Equal.cong({AU}, {AU}, r => Gzh.gz_body_from(r, w, n), Words.byte_at({A}, (w + 3 : U32)), ({A}, flg), eF2)
  +q4 = {q4}
  +q3 = PLE({P3}, c16, Qt, q4)
  +q2 = PLE({P2}, cm, Qt, q3)
  +o1 = PLE({P1}, nm, Qt, q2)
  +o0 = PLE({P0}, ex, Qt, o1)
  +hp0 = Equal.trans(Nat, U32.to_nat({p0}), Nat.add({ln('W')}, 10n), {ln(P0)}, Gh.UA(w, 10, {ln('W')}, 10n, hw, {{==}}, ZKU(Nat.add({ln('W')}, 10n), {Z}, 6n, {{==}}, P06({ln('W')}, Nat.add({ln('W')}, 10n), {Z}, {{==}}, h4), hK)), Equal.sym(Nat, {ln(P0)}, Nat.add({ln('W')}, 10n), {LA('W', F10)}))
  +e40 = Equal.trans(Nat, Nat.add({ln('W')}, 14n), Nat.add(4n, Nat.add({ln('W')}, 10n)), Nat.add(4n, {ln(P0)}), Equal.sym(Nat, Nat.add(4n, Nat.add({ln('W')}, 10n)), Nat.add({ln('W')}, 14n), A414({ln('W')})), Equal.cong(Nat, Nat, x => Nat.add(4n, x), Nat.add({ln('W')}, 10n), {ln(P0)}, Equal.sym(Nat, {ln(P0)}, Nat.add({ln('W')}, 10n), {LA('W', F10)})))
  +hb4 = RL(Nat.add({ln('W')}, 14n), Nat.add(4n, {ln(P0)}), Lk.Bd(d), True{{}}, e40, Gh.W14({ln('W')}, {Z}, Lk.Bd(d), h4, hL15))
  +hz0 = Equal.trans({L}, z, List.take(&2, U32, {ZF}, {Z}), List.take(&2, U32, BL.app({P0}, {R0}), {Z}), hzf, Equal.cong({L}, {L}, l => List.take(&2, U32, l, {Z}), {ZF}, BL.app({P0}, {R0}), Equal.sym({L}, BL.app({P0}, {R0}), {ZF}, Lk.app.assoc(W, {F10}, {R0}))))
{FLX('hxe', 'G.extra_ok.if(ex, {})', FE, '2n', 'hx')}{FLX('hnz', 'G.zstr_ok.if(nm, {})', FN, '3n', 'hnm')}{FLX('hcz', 'G.zstr_ok.if(cm, {})', FC, '4n', 'hcm')}{FLX('h16e', 'H2.C2(c16, {})', FH, '1n', 'h16')}  HQR({A}, Gzh.gz_body_from(Words.byte_at({A}, (w + 3 : U32)), w, n), {WALK()}, {Z}, {KZ}, eW, HW1(Nat.is_lt({ln(P0)}, {Z}), {CA}, h4, {{==}}))
""")

sys.stdout.write("".join(out))
