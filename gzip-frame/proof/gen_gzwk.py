# Generates gzwk.bend: python3 gen_gzwk.py > gzwk.bend (run from this
# directory). LAWS.bend's rejected for multi-member gzip.
import sys

L = 'List<&2, U32>'
PR = 'Array<U32> & U32'
AZ = 'H2.AZ(d, z)'
N4 = '(n - 4 : U32)'
N8 = '(n - 8 : U32)'
P30 = 'Arr.AR.P2(30n)'


def EO(x):
    return 'Words.depth_for(((%s >> 2n) + 3 : U32))' % x


def NEW(x):
    return 'Array.new(U32, %s, 0)' % EO(x)


def A(e, l):
    return 'Arr.AR.toArr(Pk.packr(%s, %s))' % (e, l)


def APP(a, b):
    return 'List.append(&2, U32, %s, %s)' % (a, b)


def trans(T, a, b, c, p, q):
    return 'Equal.trans(%s, %s, %s, %s, %s, %s)' % (T, a, b, c, p, q)


def sym(T, a, b, p):
    return 'Equal.sym(%s, %s, %s, %s)' % (T, a, b, p)


def cong(A_, B, f, x, y, p):
    return 'Equal.cong(%s, %s, %s, %s, %s, %s)' % (A_, B, f, x, y, p)


def chain(T, start, steps):
    if len(steps) == 1:
        return steps[0][1]
    nxt, p = steps[0]
    return trans(T, start, nxt, steps[-1][0], p, chain(T, nxt, steps[1:]))


def cons(xs, tl):
    r = tl
    for x in reversed(xs):
        r = 'Con{%s, %s}' % (x, r)
    return r


def P(x):
    return 'Gz.passed(%s)' % x


def FALSE(x):
    return '{%s == False{} : Bool}' % P(x)


def lt(a, b):
    return '{Nat.is_lt(%s, %s) == True{} : Bool}' % (a, b)


def matchn(names, body, ind):
    # nested pair match over r
    out = []
    cur = 'r'
    for i, nm in enumerate(names[:-2]):
        out.append('%smatch %s:' % (' ' * ind, cur))
        out.append('%s  case (%s, r%d):' % (' ' * ind, nm, i))
        cur = 'r%d' % i
        ind += 4
    out.append('%smatch %s:' % (' ' * ind, cur))
    out.append('%s  case (%s, %s):' % (' ' * ind, names[-2], names[-1]))
    out.append('%s    %s' % (' ' * ind, body))
    return '\n'.join(out)


T4 = ['U32.and(crc, 255)', 'U32.and(U32.shrn(crc, 8n), 255)', 'U32.and(U32.shrn(crc, 16n), 255)', 'U32.shrn(crc, 24n)']
S4L = ['U32.and(isize, 255)', 'U32.and(U32.shrn(isize, 8n), 255)', 'U32.and(U32.shrn(isize, 16n), 255)', 'U32.shrn(isize, 24n)']
B4 = lambda xs: 'By.b4(By.byte0(U32.and(%s, 255)), By.byte0(U32.and(%s, 255)), By.byte0(U32.and(%s, 255)), By.byte0(U32.and(%s, 255)))' % tuple(xs)
R8 = cons(T4 + S4L, '[]')
C4 = '[%s]' % ', '.join(T4)
S4 = cons(S4L, '[]')
PC4 = 'BL.app(PRE, %s)' % C4
SZ2 = 'U32.from_nat(List.length(&2, U32, o2))'
E1 = EO('BL.len(o2)')
HO = 'Lk.rev_onto(o2, [])'
A1 = A(E1, HO)
A10 = A(E1, '[]')
CRo = 'G.crc32(o2)'
FX = lambda a: 'Gz.fin(Gz.gz_inf(%s, q, n, %s, 0))' % (AZ, a)
FXN = FX(NEW('isize'))

BP = ('+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: %s, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}') % L
BPA = 'd, hd, h2, z, hL, n, hn'
HDRM = 'G.header(flg, mtime, xfl, osb, ex, nm, cm)'
HBF = ('+flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +mtime: %(L)s, +hm: {List.length(&2, U32, mtime) == 4n : Nat}, +xfl: U32, +osb: U32, +ex: %(L)s, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: %(L)s, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, '
       '+cm: %(L)s, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(%(H)s) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, %(H)s, [c0, c1]) == False{} : Bool}, +rest: %(L)s, +ht: {t == List.append(&2, U32, %(H)s, Con{c0, Con{c1, rest}}) : %(L)s}') % dict(L=L, H=HDRM)
HBFA = 'flg, hf, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht'
BAD = '{Bool.and(U32.is_eq(crc, %s), U32.is_eq(isize, %s)) == False{} : Bool}' % (CRo, SZ2)
HDMF = '+hdmF: %s' % FALSE('Gz.dm(%s, n)' % AZ)
# the one member's facts at depth E1 (gzw8 MFR, tail [])
FPP = ('%s, %s, +crc: U32, +isize: U32, +o2: %s, +bad: %s, +he1: %s, +h2e1: %s, +hbo: %s, +hvd: {U32.to_nat(BL.len(o2)) == Pk.lenn(o2) : Nat}, '
       '+hob: {Sp.is_bytes(o2) == True{} : Bool}, +q: U32, +hm: {Gzh.magic_at(%s, 0) == (%s, True{}) : Array<U32> & Bool}, +hq: {Gzh.gz_body_at(%s, 0, n) == (%s, q) : %s}, +hh: {Gzh.hcrc_at(%s, 0, q) == (%s, True{}) : Array<U32> & Bool}, '
       '+PRE: %s, +en: U32, +hen: {U32.to_nat(en) == Pk.lenn(PRE) : Nat}, +hzP: {z == BL.app(PRE, %s) : %s}, +k: U32, +hk: {U32.to_nat(k) == Pk.lenn(%s) : Nat}, '
       '+hfin: {%s == Gz.Fin{%s, %s, k, en} : Gz.Fin}') % (
    BP, HDMF, L, BAD, lt(E1, '32n'), lt('2n+%s' % E1, '32n'), lt('Pk.lenn(o2)', 'Lk.Bd(%s)' % E1),
    AZ, AZ, AZ, AZ, PR, AZ, AZ, L, R8, L, HO, FX(A10), AZ, A1)
FPA = '%s, hdmF, crc, isize, o2, bad, he1, h2e1, hbo, hvd, hob, q, hm, hq, hh, PRE, en, hen, hzP, k, hk, hfin' % BPA
MFN = ['+hob', '+q', '+hm', '+hq', '+hh', '+PRE', '+en', '+hen', '+hzP', '+k', '+hk', '+hfin']

out = []
w = out.append
w('''# Multi-member gzip, part 20: LAWS.bend's rejected (PROOF-PLAN.md in
# gralha-deflate, "Multi-member gzip"). dm fails on damaged bytes: no
# member where one must start (Stray bytes, or BadHeader's CM or FLG:
# gzwf MAGF, after gzwe's walk over the members), or a member's check
# (gzwj DMB). decode_verified's fast path is
# dm when a first member has bytes after it (gzwc UT.m); for the bad member
# alone it checks the member's own trailer, which fails: its ISIZE is not
# the output's count, or it is and the CRC is not the output's (FP).
# Generated by gen_gzwk.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../head.bend as Gzh
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/dfsc.bend as Fs
import ../../deflate/proof/cs12.bend as C12
import ./gch2.bend as H2
import ./gcf1.bend as Gc1
import ./gzu.bend as U
import ./gzw8.bend as W8
import ./gzw9.bend as W9
import ./gzwa.bend as Ga
import ./gzwc.bend as Wc
import ./gzwe.bend as We
import ./gzwf.bend as Wf
import ./gzwi.bend as Wi
import ./gzwj.bend as Wj
import ./ghb.bend as Hb
import ../../crc32/crc32.bend as Crc32
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/bytes.bend as By
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# Helpers
# -------

# the walk at t (after Wt, at wt), wherever it stands, fails
def BDT(+d: Nat, +z: List<&2, U32>, +n: U32, +out: List<&2, U32>, +t: List<&2, U32>) -> Type:
  @Wt: List<&2, U32> -> @wt: U32 -> @att: U32 -> {z == BL.app(Wt, t) : List<&2, U32>} -> {U32.to_nat(wt) == Pk.lenn(Wt) : Nat} -> {Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), wt, att, n, False{}) == Gz.WbadData{} : Gz.Wk}

def GCF2(x: Bool, y: Bool, -a: Array<U32>, +m: U32, +h: {y == False{} : Bool}) -> %(G2)s:
  match x:
    case False{}:
      {==}
    case True{}:
      match y:
        case False{}:
          {==}
        case True{}:
          Nt.clash.ft(%(G2)s, Equal.sym(Bool, True{}, False{}, h))

# Exported: a count that is not the trailer's fails gv_crc, whatever the CRC
def GCF(r: %(PR)s, +m: U32, +crc: U32, +isize: U32, +h: {U32.is_eq(m, isize) == False{} : Bool}) -> %(G1)s:
  match r:
    case (a, +c):
      GCF2(U32.is_eq(c, crc), U32.is_eq(m, isize), a, m, h)

# Exported: a nonempty list has bytes
def NE(+t: %(L)s, +h: {List.is_empty(&2, U32, t) == False{} : Bool}) -> %(NEt)s:
  match t:
    case Nil{}:
      Nt.clash.ft(%(NEt)s, Equal.sym(Bool, True{}, False{}, h))
    case Con{+x, +r}:
      {==}

# Exported: a list that begins with four bytes has bytes
def NE4(+t: %(L)s, +cm: U32, +flg: U32, +rest: %(L)s, +ht: {t == List.append(&2, U32, [31, 139, cm, flg], rest) : %(L)s}) -> %(NEt)s:
  Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(t)), Nat.is_lt(0n, Pk.lenn(List.append(&2, U32, [31, 139, cm, flg], rest))), True{}, Equal.cong(%(L)s, Bool, l => Nat.is_lt(0n, Pk.lenn(l)), t, List.append(&2, U32, [31, 139, cm, flg], rest), ht), {==})

# Exported: a front part is no longer than the whole
def LB(+a: %(L)s, +b: %(L)s, +c: %(L)s, +h: {c == %(AB)s : %(L)s}) -> {Nat.is_lt(Pk.lenn(a), 1n+Pk.lenn(c)) == True{} : Bool}:
  Nt.le.rwb(Pk.lenn(a), Nat.add(Pk.lenn(a), Pk.lenn(b)), Pk.lenn(c), Wj.LO(a, b, c, h), Nt.le.addr(Pk.lenn(a), Pk.lenn(b)))

# Exported: a back part is no longer than the whole
def LB2(+a: %(L)s, +b: %(L)s, +c: %(L)s, +h: {c == %(AB)s : %(L)s}) -> {Nat.is_lt(Pk.lenn(b), 1n+Pk.lenn(c)) == True{} : Bool}:
  Nt.le.rwb(Pk.lenn(b), Nat.add(Pk.lenn(a), Pk.lenn(b)), Pk.lenn(c), Wj.LO(a, b, c, h), Nt.le.addl(Pk.lenn(a), Pk.lenn(b)))

# Exported: a list X no longer than out, reversed: room at out's depth, at most 2^30
def RB(+X: %(L)s, +out: %(L)s, +ok: {BL.large(out) == True{} : Bool}, +hX: {Nat.is_lt(Pk.lenn(X), 1n+Pk.lenn(out)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), Lk.Bd(%(EOo)s)) == True{} : Bool}:
  Wj.XB(Pk.lenn(Lk.rev_onto(X, [])), Pk.lenn(out), Lk.Bd(%(EOo)s), Nt.le.rw(Pk.lenn(Lk.rev_onto(X, [])), Pk.lenn(X), Pk.lenn(out), Lk.ro.len0(X), hX), Lk.OUT.room(out, ok))

def R30(+X: %(L)s, +out: %(L)s, +ok: {BL.large(out) == True{} : Bool}, +hX: {Nat.is_lt(Pk.lenn(X), 1n+Pk.lenn(out)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), 1n+%(P30)s) == True{} : Bool}:
  Nt.le.rw(Pk.lenn(Lk.rev_onto(X, [])), Pk.lenn(X), %(P30)s, Lk.ro.len0(X), Nt.le.trans(Pk.lenn(X), Pk.lenn(out), %(P30)s, hX, Lk.large.bd(29n, {==}, {==}, {==}, out, ok)))
''' % dict(G2=FALSE('Gz.gv_ok(x, y, a, m)'), G1=FALSE('Gz.gv_crc(r, m, crc, isize)'), PR=PR, L=L, NEt=lt('0n', 'Pk.lenn(t)'),
           AB=APP('a', 'b'), EOo=EO('BL.len(out)'), P30=P30))

# ---------------------------------------------------------------------------
# FP: the fast path on the bad member alone
hzI = chain(L, 'z', [('BL.app(PRE, %s)' % R8, 'hzP'), ('BL.app(%s, %s)' % (PC4, S4), sym(L, 'BL.app(%s, %s)' % (PC4, S4), 'BL.app(PRE, %s)' % R8, 'Lk.app.assoc(PRE, %s, %s)' % (C4, S4)))])
hx4 = chain('Nat', 'U32.to_nat(n)', [('Pk.lenn(z)', 'hn'), ('Pk.lenn(BL.app(%s, %s))' % (PC4, S4), cong(L, 'Nat', 'l => Pk.lenn(l)', 'z', 'BL.app(%s, %s)' % (PC4, S4), hzI)), ('Nat.add(Pk.lenn(%s), U32.to_nat(4))' % PC4, 'Lk.lenn.app(%s, %s)' % (PC4, S4))])
hI4 = chain(PR, 'Words.le32_at(%s, %s)' % (AZ, N4), [
    ('(%s, %s)' % (AZ, B4(S4L)), 'H2.LE(d, hd, h2, z, hL, %s, %s, %s, %s, Fs.SUBB(n, 4, Pk.lenn(%s), %s))' % (PC4, S4, hzI, N4, PC4, hx4)),
    ('(%s, isize)' % AZ, cong('U32', PR, 'u => (%s, u)' % AZ, B4(S4L), 'isize', 'W8.LE4(isize)'))])
hx8 = chain('Nat', 'U32.to_nat(n)', [('Pk.lenn(z)', 'hn'), ('Pk.lenn(BL.app(PRE, %s))' % R8, cong(L, 'Nat', 'l => Pk.lenn(l)', 'z', 'BL.app(PRE, %s)' % R8, 'hzP')), ('Nat.add(Pk.lenn(PRE), U32.to_nat(8))', 'Lk.lenn.app(PRE, %s)' % R8)])
hc8 = chain(PR, 'Words.le32_at(%s, %s)' % (AZ, N8), [
    ('(%s, %s)' % (AZ, B4(T4)), 'H2.LE(d, hd, h2, z, hL, PRE, %s, hzP, %s, Fs.SUBB(n, 8, Pk.lenn(PRE), %s))' % (R8, N8, hx8)),
    ('(%s, crc)' % AZ, cong('U32', PR, 'u => (%s, u)' % AZ, B4(T4), 'crc', 'W8.LE4(crc)'))])
# k, the count, is o2's length; so is SZ2
hko = chain('Nat', 'U32.to_nat(k)', [('Pk.lenn(%s)' % HO, 'hk'), ('Pk.lenn(o2)', 'Lk.ro.len0(o2)')])
eSZ = 'Nt.hfl(BL.len(o2), List.length(&2, U32, o2), %s)' % chain('Nat', 'U32.to_nat(BL.len(o2))', [('Pk.lenn(o2)', 'hvd'), ('List.length(&2, U32, o2)', sym('Nat', 'List.length(&2, U32, o2)', 'Pk.lenn(o2)', 'H2.lenL(o2)'))])
ek = 'Nt.uinj(k, BL.len(o2), %s)' % trans('Nat', 'U32.to_nat(k)', 'Pk.lenn(o2)', 'U32.to_nat(BL.len(o2))', hko, sym('Nat', 'U32.to_nat(BL.len(o2))', 'Pk.lenn(o2)', 'hvd'))
ekS = trans('U32', 'k', 'BL.len(o2)', SZ2, ek, sym('U32', SZ2, 'BL.len(o2)', eSZ))
eCR = chain('U32', 'Crc32.list(0, o2)', [
    ('G.crc32(BL.bytes(o2))', sym('U32', 'G.crc32(BL.bytes(o2))', 'Crc32.list(0, o2)', 'Gc1.CRC(o2)')),
    (CRo, cong(L, 'U32', 'l => G.crc32(l)', 'BL.bytes(o2)', 'o2', 'C12.bytes.id(o2, hob)'))])
hx0 = chain(PR, 'Crc32.fast(%s, 0, k, 0)' % A1, [
    ('(%s, Crc32.list(0, o2))' % A1, 'U.USEG(%s, he1, h2e1, [], o2, hbo, 0, {==}, k, %s, 0)' % (E1, hko)),
    ('(%s, %s)' % (A1, CRo), cong('U32', PR, 'u => (%s, u)' % A1, 'Crc32.list(0, o2)', CRo, eCR))])
GVC = lambda a: P('Gz.gv_crc(Crc32.fast(Fo, 0, k, 0), k, crc, isize)'.replace('Fo', a))
eI = trans('U32', 'isize', SZ2, 'BL.len(o2)', 'Nt.ueq(isize, %s, hb3)' % SZ2, eSZ)
fpc_true = chain('Bool', GVC('Wc.Fo(%s)' % FXN), [
    (GVC('Wc.Fo(%s)' % FX(NEW('BL.len(o2)'))), cong('U32', 'Bool', 'u => %s' % GVC('Wc.Fo(%s)' % FX(NEW('u'))), 'isize', 'BL.len(o2)', eI)),
    (GVC('Wc.Fo(%s)' % FX(A10)), cong('Array<U32>', 'Bool', 'x => %s' % GVC('Wc.Fo(%s)' % FX('x')), NEW('BL.len(o2)'), A10, 'Pk.Zt.new(%s)' % E1)),
    (GVC(A1), cong('Gz.Fin', 'Bool', 'f => %s' % GVC('Wc.Fo(f)'), FX(A10), 'Gz.Fin{%s, %s, k, en}' % (AZ, A1), 'hfin')),
    (P('Gz.gv_crc((%s, %s), k, crc, isize)' % (A1, CRo)), cong(PR, 'Bool', 'r => %s' % P('Gz.gv_crc(r, k, crc, isize)'), 'Crc32.fast(%s, 0, k, 0)' % A1, '(%s, %s)' % (A1, CRo), hx0)),
    ('False{}', cong('Bool', 'Bool', 'b => %s' % P('Gz.gv_ok(b, U32.is_eq(k, isize), %s, k)' % A1), 'U32.is_eq(%s, crc)' % CRo, 'False{}', 'Wj.USYM(crc, %s, Wj.ANDL(U32.is_eq(crc, %s), U32.is_eq(isize, %s), bad, hb3))' % (CRo, CRo, SZ2)))])
hk3 = trans('Bool', 'U32.is_eq(k, isize)', 'U32.is_eq(%s, isize)' % SZ2, 'False{}', cong('U32', 'Bool', 'u => U32.is_eq(u, isize)', 'k', SZ2, ekS), 'Wj.USYM(isize, %s, hb3)' % SZ2)
fpo_true = chain('Bool', P('Gz.dv_check(Words.le32_at(%s, %s), Wc.Fo(%s), k, isize)' % (AZ, N8, FXN)), [
    (P('Gz.dv_check((%s, crc), Wc.Fo(%s), k, isize)' % (AZ, FXN)), cong(PR, 'Bool', 'r => %s' % P('Gz.dv_check(r, Wc.Fo(%s), k, isize)' % FXN), 'Words.le32_at(%s, %s)' % (AZ, N8), '(%s, crc)' % AZ, hc8)),
    ('False{}', 'FP.c(U32.is_eq(isize, %s), %s, {==})' % (SZ2, FPA))])
eE = chain('Ga.FinE', 'Ga.Ef(%s)' % FXN, [
    ('Ga.Ef(%s)' % FX(A10), 'Ga.FEN(d, z, q, n, isize, %s, 0)' % E1),
    ('Ga.FinE{%s, k, en}' % AZ, cong('Gz.Fin', 'Ga.FinE', 'f => Ga.Ef(f)', FX(A10), 'Gz.Fin{%s, %s, k, en}' % (AZ, A1), 'hfin'))])
fps_true = chain('Bool', P('Gz.dv_hdr(Gzh.gz_body_at(%s, 0, n), n, isize)' % AZ), [
    (P('Gz.dv_hdr((%s, q), n, isize)' % AZ), cong(PR, 'Bool', 'r => %s' % P('Gz.dv_hdr(r, n, isize)'), 'Gzh.gz_body_at(%s, 0, n)' % AZ, '(%s, q)' % AZ, 'hq')),
    (P('Gz.dv_body((%s, q), n, isize)' % AZ), cong('Array<U32> & Bool', 'Bool', 'r => %s' % P('Gz.dv_hcv(r, q, n, isize)'), 'Gzh.hcrc_at(%s, 0, q)' % AZ, '(%s, True{})' % AZ, 'hh')),
    (P('Wc.DV2(Ga.Ef(%s), Wc.Fo(%s), n, isize)' % (FXN, FXN)), cong('Gz.Gv', 'Bool', 'g => Gz.passed(g)', 'Gz.dv_fin(%s, n, isize)' % FXN, 'Wc.DV2(Ga.Ef(%s), Wc.Fo(%s), n, isize)' % (FXN, FXN), 'Wc.DF(%s, n, isize)' % FXN)),
    (P('Wc.DV2(Ga.FinE{%s, k, en}, Wc.Fo(%s), n, isize)' % (AZ, FXN)), cong('Ga.FinE', 'Bool', 'f => %s' % P('Wc.DV2(f, Wc.Fo(%s), n, isize)' % FXN), 'Ga.Ef(%s)' % FXN, 'Ga.FinE{%s, k, en}' % AZ, eE)),
    ('False{}', 'FP.o(U32.is_eq(en, %s), %s)' % (N8, FPA))])
fp_chain = chain('Bool', P('Gz.decode_verified(%s, n)' % AZ), [
    (P('Gz.dv_magic((%s, True{}), n)' % AZ), cong('Array<U32> & Bool', 'Bool', 'r => %s' % P('Gz.dv_magic(r, n)'), 'Gzh.magic_at(%s, 0)' % AZ, '(%s, True{})' % AZ, 'hm')),
    (P('Gz.dv_size((%s, isize), n)' % AZ), cong(PR, 'Bool', 'r => %s' % P('Gz.dv_size(r, n)'), 'Words.le32_at(%s, %s)' % (AZ, N4), '(%s, isize)' % AZ, hI4)),
    ('False{}', 'FP.s(U32.is_le(isize, 1073741824), %s)' % FPA)])
w(('''# The bad member alone
# --------------------

# its own trailer's check: ISIZE not the count, or the CRC not the output's
def FP.c(b3: Bool, %(FPP)s, +hb3: {U32.is_eq(isize, %(SZ2)s) == b3 : Bool}) -> {%(GVCN)s == False{} : Bool}:
  match b3:
    case False{}:
      Wc.GCFX
    case True{}:
      %(fpc)s

# its stream ends 8 bytes before the file does, or dm
def FP.o(b2: Bool, %(FPP)s) -> %(FO)s:
  match b2:
    case False{}:
      hdmF
    case True{}:
      %(fpo)s

# its ISIZE at most 2^30, or dm
def FP.s(b: Bool, %(FPP)s) -> %(FS)s:
  match b:
    case False{}:
      hdmF
    case True{}:
      %(fps)s

def FP.r(%(BP)s, %(HDMF)s, +crc: U32, +isize: U32, +o2: %(L)s, +bad: %(BAD)s, +he1: %(HE1)s, +h2e1: %(H2E1)s, +hbo: %(HBO)s, +hvd: {U32.to_nat(BL.len(o2)) == Pk.lenn(o2) : Nat}, r: W8.MFR(d, z, %(E1)s, [], o2, [], 0, 0, n, crc, isize)) -> %(FD)s:
%(m)s
''' % dict(FPP=FPP, SZ2=SZ2, GVCN=GVC('Wc.Fo(%s)' % FXN), fpc=fpc_true, FO=FALSE('Gz.dv_one(b2, %s, Wc.Fo(%s), k, n, isize)' % (AZ, FXN)), fpo=fpo_true,
           FS=FALSE('Gz.dv_sized(b, %s, n, isize)' % AZ), fps=fps_true, BP=BP, HDMF=HDMF, L=L, BAD=BAD, HE1=lt(E1, '32n'), H2E1=lt('2n+%s' % E1, '32n'),
           HBO=lt('Pk.lenn(o2)', 'Lk.Bd(%s)' % E1), E1=E1, FD=FALSE('Gz.decode_verified(%s, n)' % AZ), m=matchn(MFN, fp_chain, 2))).replace(
    'Wc.GCFX', 'GCF(Crc32.fast(Wc.Fo(%s), 0, k, 0), k, crc, isize, %s)' % (FXN, hk3)))


# ---------------------------------------------------------------------------
# Stray bytes: dm fails at them
e0 = EO('BL.len(out)')
HFo = 'Lk.rev_onto(out, [])'
AHf = A(e0, HFo)
Q1 = 'Gz.walk(1n+U32.to_nat(n), Gz.Wgo{%s, %s, 0, 0}, n, False{})' % (AZ, A(e0, '[]'))
PW = lambda s: P('Ga.dE(Ga.WE(%s), n)' % s)
WAT = lambda b: 'Gz.wk_at(%s, %s, %s, wt, att, n, False{})' % (b, AZ, AHf)
WMG = lambda r: 'Gz.wk_magic(%s, %s, wt, att, n, False{})' % (r, AHf)
SP = '%s, +out: %s, +ok: {BL.large(out) == True{} : Bool}, +t: %s, +k: G.Members<z, out, t>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +h0t: %s, bd: BDT(d, z, n, out, t)' % (BP, L, L, lt('0n', 'Pk.lenn(t)'))
SPA = '%s, out, ok, t, k, isb, h0t, bd' % BPA
MWP = '+Wt: %s, +wt: U32, +att: U32, +hz: {z == BL.app(Wt, t) : %s}, +hwt: {U32.to_nat(wt) == Pk.lenn(Wt) : Nat}, +hatt: {U32.to_nat(att) == Pk.lenn(%s) : Nat}' % (L, L, HFo)
MWA = 'Wt, wt, att, hz, hwt, hatt'
sd_chain = chain('Bool', PW(Q1), [
    (PW('Gz.walk(1n+g, Gz.Wgo{%s, %s, wt, att}, n, False{})' % (AZ, AHf)), cong('Gz.Wk', 'Bool', 's => %s' % PW('s'), Q1, 'Gz.walk(1n+g, Gz.Wgo{%s, %s, wt, att}, n, False{})' % (AZ, AHf), 'eqW')),
    (PW('Gz.walk(g, %s, n, False{})' % WAT('False{}')), cong('Bool', 'Bool', 'b => %s' % PW('Gz.walk(g, %s, n, False{})' % WAT('b')), 'U32.is_eq(wt, n)', 'False{}', 'W9.HNE(Wt, t, z, wt, n, hwt, hn, hz, h0t)')),
    (PW('Gz.walk(g, Gz.WbadData{}, n, False{})'), cong('Gz.Wk', 'Bool', 's => %s' % PW('Gz.walk(g, s, n, False{})'), WAT('False{}'), 'Gz.WbadData{}', 'bd(Wt, wt, att, hz, hwt)')),
    ('False{}', cong('Gz.Wk', 'Bool', 's => %s' % PW('s'), 'Gz.walk(g, Gz.WbadData{}, n, False{})', 'Gz.WbadData{}', 'Wj.WBD(g, n, False{})'))])
MWn = ['+Wt', '+wt', '+att', '+f2', '+hz', '+hwt', '+hatt', '+hf2', '+eqW']
w('''# Stray bytes
# -----------

def SD.s(f2: Nat, %(SP)s, %(MWP)s, +hf2: {Nat.is_lt(Pk.lenn(t), f2) == True{} : Bool}, +eqW: {%(Q1)s == Gz.walk(f2, Gz.Wgo{%(AZ)s, %(AHf)s, wt, att}, n, False{}) : Gz.Wk}) -> {%(PW1)s == False{} : Bool}:
  match f2:
    case 0n:
      Nt.lt0.no({%(PW1)s == False{} : Bool}, Pk.lenn(t), hf2)
    case 1n+(+g):
      %(sd)s

def SD.w(%(SP)s, r: We.MW(d, z, %(e0)s, [], %(HFo)s, t, 0, 0, n, False{}, 1n+U32.to_nat(n))) -> {%(PW1)s == False{} : Bool}:
%(m)s

# dm fails at bytes after the members where the walk fails (bd)
def SDG(%(SP)s) -> %(GD)s:
  +he = Lk.OUT.e(out, ok)
  +h2e = Lk.OUT.e2(out, ok)
  +hO = Nt.le.refl(Pk.lenn(out))
  Equal.trans(Bool, %(PDM)s, %(PW1)s, False{}, Equal.cong(Gz.Gv, Bool, g => Gz.passed(g), Gz.dm(%(AZ)s, n), Ga.dE(Ga.WE(%(Q1)s), n), Ga.DM(d, z, n, %(e0)s)), SD.w(%(SPA)s, We.MWG(d, hd, h2, z, hL, n, hn, %(e0)s, he, h2e, 4294966271, {==}, S.p2(15n), {==}, [], 0, {==}, [], 0, {==}, %(HFo)s, RB(out, out, ok, hO), R30(out, out, ok, hO), False{}, out, {==}, t, z, {==}, k, 1n+U32.to_nat(n), Wj.HF(z, n, hn))))
''' % dict(SP=SP, MWP=MWP, Q1=Q1, AZ=AZ, AHf=AHf, PW1=PW(Q1), sd=sd_chain, e0=e0, HFo=HFo, GD=FALSE('Gz.dm(%s, n)' % AZ), PDM=P('Gz.dm(%s, n)' % AZ), SPA=SPA,
           m=matchn(MWn, 'SD.s(f2, %s, %s, hf2, eqW)' % (SPA, MWA), 2)))
SPH = SP.replace('bd: BDT(d, z, n, out, t)', '+hid: {Wf.hd_ok(t) == False{} : Bool}')
WMGt = 'Gz.wk_magic(Gzh.magic_at(%s, wt), %s, wt, att, n, False{})' % (AZ, AHf)
w('''# no member at t: the walk there fails (gzwf MAGF)
def SD.b(%(BP)s, +out: %(L)s, +t: %(L)s, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hid: {Wf.hd_ok(t) == False{} : Bool}, +Wt: %(L)s, +wt: U32, +att: U32, +hz: {z == BL.app(Wt, t) : %(L)s}, +hwt: {U32.to_nat(wt) == Pk.lenn(Wt) : Nat}) -> {%(WMGt)s == Gz.WbadData{} : Gz.Wk}:
  Equal.cong(Array<U32> & Bool, Gz.Wk, r => %(WMGr)s, Gzh.magic_at(%(AZ)s, wt), (%(AZ)s, False{}), Wf.MAGF(d, hd, h2, z, hL, Wt, wt, hwt, t, hz, Wf.IBR(z, Wt, t, hz, isb), hid))

# Exported: dm fails at bytes after the members that cannot begin one
def SD(%(SPH)s) -> %(GD)s:
  SDG(%(SPA)s)
''' % dict(SPH=SPH, GD=FALSE('Gz.dm(%s, n)' % AZ), BP=BP, L=L, WMGt=WMGt, WMGr=WMG('r'), AZ=AZ, SPA=SPA.replace(', bd', ', Wt => wt => att => hz => hwt => SD.b(%s, out, t, isb, hid, Wt, wt, att, hz, hwt)' % BPA)))
w('''# a BadHcrc member at t: the walk there fails (ghb HBW.m)
def SD.h(%(BP)s, +out: %(L)s, +t: %(L)s, +isb: {Sp.is_bytes(z) == True{} : Bool}, %(HBF)s, +Wt: %(L)s, +wt: U32, +att: U32, +hz: {z == BL.app(Wt, t) : %(L)s}, +hwt: {U32.to_nat(wt) == Pk.lenn(Wt) : Nat}) -> {%(WMGt)s == Gz.WbadData{} : Gz.Wk}:
  Hb.HBW.m(%(BPA)s, t, Wf.IBR(z, Wt, t, hz, isb), %(HBFA)s, Wt, wt, hwt, hz, %(AHf)s, att, False{})
''' % dict(BP=BP, L=L, HBF=HBF, WMGt=WMGt, BPA=BPA, HBFA=HBFA, AHf=AHf))

# ---------------------------------------------------------------------------
# decode_verified
GDV = FALSE('Gz.decode_verified(%s, n)' % AZ)
PDV = P('Gz.decode_verified(%s, n)' % AZ)
PDM = P('Gz.dm(%s, n)' % AZ)
OKP = '+out: %s, +ok: {BL.large(out) == True{} : Bool}' % L
viaUT = lambda e, o, rest, h0r, cv, sv, r: trans('Bool', PDV, PDM, 'False{}', cong('Gz.Gv', 'Bool', 'g => Gz.passed(g)', 'Gz.decode_verified(%s, n)' % AZ, 'Gz.dm(%s, n)' % AZ,
    'Wc.UT.m(d, hd, h2, z, hL, n, hn, %s, Gz.dm(%s, n), {==}, %s, %s, %s, %s, %s, %s)' % (e, AZ, o, rest, h0r, cv, sv, r)), 'hdmF')
GY = lambda tl: APP('body', APP('G.le32(%s)' % CRo, APP('G.le32(%s)' % SZ2, tl)))
BY = lambda tl: APP('body', APP('G.le32(crc)', APP('G.le32(isize)', tl)))
BNP = '%s, %s, %s, +crc: U32, +isize: U32, +o2: %s, +body: %s, +good: G.Member<%s, o2, tail>, +hz: {z == %s : %s}, +bad: %s, +he1: %s, +h2e1: %s, +hbo: %s, +hvd: {U32.to_nat(BL.len(o2)) == Pk.lenn(o2) : Nat}, +hbe1: {Nat.is_lt(Pk.lenn(%s), Lk.Bd(%s)) == True{} : Bool}, +h301: {Nat.is_lt(Pk.lenn(%s), 1n+%s) == True{} : Bool}' % (
    BP, HDMF, OKP, L, L, GY('tail'), BY('tail'), L, BAD, lt(E1, '32n'), lt('2n+%s' % E1, '32n'), lt('Pk.lenn(o2)', 'Lk.Bd(%s)' % E1), HO, E1, HO, P30)
BNA = '%s, hdmF, out, ok, crc, isize, o2, body, good, hz, bad, he1, h2e1, hbo, hvd, hbe1, h301' % BPA
bmf = lambda tl: 'Wi.BMF(d, hd, h2, z, hL, n, hn, %s, he1, h2e1, [], 0, {==}, [], 0, {==}, z, {==}, crc, isize, o2, %s, body, good, hz, hbe1, h301, False{})' % (E1, tl)
w('''# decode_verified
# ---------------

# Exported: no member at 0
def M0(%(BP)s, +t: %(L)s, +hz: {z == t : %(L)s}, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hid: {Wf.hd_ok(t) == False{} : Bool}) -> %(GDV)s:
  Equal.cong(Array<U32> & Bool, Bool, r => Gz.passed(Gz.dv_magic(r, n)), Gzh.magic_at(%(AZ)s, 0), (%(AZ)s, False{}), Wf.MAGF(d, hd, h2, z, hL, [], 0, {==}, t, hz, Wf.IBR(z, [], t, hz, isb), hid))

# Exported: a first member at 0, no longer than out, with bytes after it
def FM(%(BP)s, %(HDMF)s, %(OKP)s, +o1: %(L)s, +rest: %(L)s, +m: G.Member<z, o1, rest>, +hb1: {Nat.is_lt(Pk.lenn(o1), 1n+Pk.lenn(out)) == True{} : Bool}, +h0r: %(H0R)s) -> %(GDV)s:
  +he = Lk.OUT.e(out, ok)
  +h2e = Lk.OUT.e2(out, ok)
  %(fm)s

# the bad member first: alone (FP), or with bytes after it
def BN.t(tail: %(L)s, %(BNP)s) -> %(GDV)s:
  match tail:
    case Nil{}:
      FP.r(%(BPA)s, hdmF, crc, isize, o2, bad, he1, h2e1, hbo, hvd, %(bmf0)s)
    case Con{+x, +r}:
      %(bnc)s

def BN(%(BP)s, %(HDMF)s, %(OKP)s, +crc: U32, +isize: U32, +o2: %(L)s, +body: %(L)s, +tail: %(L)s, +good: G.Member<%(GYt)s, o2, tail>, +hz: {z == %(BYt)s : %(L)s}, +bad: %(BAD)s, +hb2: {Nat.is_lt(Pk.lenn(o2), 1n+Pk.lenn(out)) == True{} : Bool}) -> %(GDV)s:
  +hvd = Lk.len.vd(o2, %(e0)s, Lk.OUT.e2(out, ok), Wj.XB(Pk.lenn(o2), Pk.lenn(out), Lk.Bd(%(e0)s), hb2, Lk.OUT.room(out, ok)))
  +h30o2 = Nt.le.trans(Pk.lenn(o2), Pk.lenn(out), %(P30)s, hb2, Lk.large.bd(29n, {==}, {==}, {==}, out, ok))
  +hN = Wj.EOB(BL.len(o2), Nt.le.rw(U32.to_nat(BL.len(o2)), Pk.lenn(o2), %(P30)s, hvd, h30o2))
  +he1 = Lk.OB.e(BL.len(o2), U32.to_nat(BL.len(o2)), {==}, 29n, {==}, hN)
  +h2e1 = Lk.OB.e2(BL.len(o2), U32.to_nat(BL.len(o2)), {==}, 29n, {==}, hN)
  +hbo = Wj.XB(Pk.lenn(o2), U32.to_nat(BL.len(o2)), Lk.Bd(%(E1)s), Nt.le.rw(Pk.lenn(o2), U32.to_nat(BL.len(o2)), U32.to_nat(BL.len(o2)), Equal.sym(Nat, U32.to_nat(BL.len(o2)), Pk.lenn(o2), hvd), Nt.le.refl(U32.to_nat(BL.len(o2)))), Lk.OB.O1(BL.len(o2), U32.to_nat(BL.len(o2)), {==}, 29n, {==}, hN))
  +hbe1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(%(HO)s), Lk.Bd(%(E1)s)), Nat.is_lt(Pk.lenn(o2), Lk.Bd(%(E1)s)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Lk.Bd(%(E1)s)), Pk.lenn(%(HO)s), Pk.lenn(o2), Lk.ro.len0(o2)), hbo)
  +h301 = Nt.le.rw(Pk.lenn(%(HO)s), Pk.lenn(o2), %(P30)s, Lk.ro.len0(o2), h30o2)
  BN.t(tail, %(BNA)s)
''' % dict(BP=BP, L=L, GDV=GDV, AZ=AZ, HDMF=HDMF, OKP=OKP, H0R=lt('0n', 'Pk.lenn(rest)'),
           fm=viaUT(e0, 'o1', 'rest', 'h0r', 'G.crc32(o1)', 'U32.from_nat(List.length(&2, U32, o1))',
                    'W8.MF(d, hd, h2, z, hL, n, hn, %s, he, h2e, 4294966271, {==}, S.p2(15n), {==}, [], 0, {==}, [], 0, {==}, o1, rest, RB(o1, out, ok, hb1), R30(o1, out, ok, hb1), False{}, z, {==}, m)' % e0),
           BNP=BNP, BPA=BPA, bmf0=bmf('[]'), bnc=viaUT(E1, 'o2', 'Con{x, r}', '{==}', 'crc', 'isize', bmf('Con{x, r}')),
           GYt=GY('tail'), BYt=BY('tail'), BAD=BAD, e0=e0, P30=P30, E1=E1, HO=HO, BNA=BNA))

KP2 = '+o1: %s, +rest: %s, +body: %s, +o2: %s, +tail: %s, +good: G.Member<%s, o2, tail>, +crc: U32, +isize: U32, +hr: {rest == %s : %s}, +bad: %s, +ho: {out == %s : %s}' % (L, L, L, L, L, GY('tail'), BY('tail'), L, BAD, APP('o1', 'o2'), L)
KA2 = 'o1, rest, body, o2, tail, good, crc, isize, hr, bad, ho'
w('''def BC.k(%(BP)s, %(HDMF)s, %(OKP)s, %(KP2)s, k: G.Members<z, o1, rest>) -> %(GDV)s:
  match k:
    case G.Nomore{+hb, +ho1}:
      BN(%(BPA)s, hdmF, out, ok, crc, isize, o2, body, tail, good, Equal.trans(%(L)s, z, rest, %(BYt)s, hb, hr), bad, LB2(o1, o2, out, ho))
    case G.More{+o1a, +rest1, +m, +o2a, +k2, +hoa}:
      FM(%(BPA)s, hdmF, out, ok, o1a, rest1, m, Nt.le.trans(Pk.lenn(o1a), Pk.lenn(o1), Pk.lenn(out), LB(o1a, o2a, o1, hoa), LB(o1, o2, out, ho)), Nt.lt.le2(0n, Pk.lenn(rest), Pk.lenn(rest1), Wj.H0R(rest, crc, isize, tail, body, hr), Wj.MLEN(rest1, o2a, rest, k2)))

def ST.k(%(BP)s, %(HDMF)s, %(OKP)s, +t: %(L)s, +isb: {Sp.is_bytes(z) == True{} : Bool}, +h0t: %(H0T)s, +hid: {Wf.hd_ok(t) == False{} : Bool}, k: G.Members<z, out, t>) -> %(GDV)s:
  match k:
    case G.Nomore{+hb, +ho}:
      M0(%(BPA)s, t, hb, isb, hid)
    case G.More{+o1, +rest, +m, +o2, +k2, +ho}:
      FM(%(BPA)s, hdmF, out, ok, o1, rest, m, LB(o1, o2, out, ho), Nt.lt.le2(0n, Pk.lenn(t), Pk.lenn(rest), h0t, Wj.MLEN(rest, o2, t, k2)))

def HK.k(%(BP)s, %(HDMF)s, %(OKP)s, +t: %(L)s, +isb: {Sp.is_bytes(z) == True{} : Bool}, +h0t: %(H0T)s, %(HBF)s, k: G.Members<z, out, t>) -> %(GDV)s:
  match k:
    case G.Nomore{+hb, +ho}:
      Hb.HBV.m(%(BPA)s, hdmF, t, hb, Equal.trans(Bool, Sp.is_bytes(t), Sp.is_bytes(z), True{}, Equal.cong(%(L)s, Bool, l => Sp.is_bytes(l), t, z, Equal.sym(%(L)s, z, t, hb)), isb), %(HBFA)s)
    case G.More{+o1, +rest1, +m, +o2, +k2, +ho}:
      FM(%(BPA)s, hdmF, out, ok, o1, rest1, m, LB(o1, o2, out, ho), Nt.lt.le2(0n, Pk.lenn(t), Pk.lenn(rest1), h0t, Wj.MLEN(rest1, o2, t, k2)))

def RJ.v(%(BP)s, %(OKP)s, +isb: {Sp.is_bytes(z) == True{} : Bool}, v: G.Damaged<z, out>) -> %(GDV)s:
  match v:
    case G.NoBytes{+hb, +ho}:
      M0(%(BPA)s, z, {==}, isb, Equal.cong(%(L)s, Bool, l => Wf.hd_ok(l), z, [], hb))
    case G.Stray{+t, +k, +hne, +hid}:
      +h0t = NE(t, hne)
      +hok = Wf.IDH(t, hid)
      ST.k(%(BPA)s, SD(%(BPA)s, out, ok, t, k, isb, h0t, hok), out, ok, t, isb, h0t, hok, k)
    case G.BadCheck{+o1, +rest, +k, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho}:
      BC.k(%(BPA)s, Wj.DMB(%(BPA)s, out, ok, o1, rest, k, crc, isize, o2, tail, body, good, hr, bad, ho), out, ok, %(KA2)s, k)
    case G.BadHeader{+t, +k, +cm, +flg, +rest, +ht, +bad}:
      +h0t = NE4(t, cm, flg, rest, ht)
      +hok = Wf.BHH(t, cm, flg, rest, ht, bad)
      ST.k(%(BPA)s, SD(%(BPA)s, out, ok, t, k, isb, h0t, hok), out, ok, t, isb, h0t, hok, k)
    case G.BadHcrc{+t, +k, +flg, +hf, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:
      +h0t = Hb.NEH(t, flg, hf, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, rest, ht)
      HK.k(%(BPA)s, SDG(%(BPA)s, out, ok, t, k, isb, h0t, Wt => wt => att => hz => hwt => SD.h(%(BPA)s, out, t, isb, %(HBFA)s, Wt, wt, att, hz, hwt)), out, ok, t, isb, h0t, %(HBFA)s, k)

# Exported: LAWS.bend's rejected
def RJ(+z: %(L)s, +out: %(L)s, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Gz.passed(Gz.decode_verified(%(AZ)s, BL.len(z))) == False{} : Bool}:
  RJ.v(d, Nt.lt.addr(2n, d, 32n, h2), h2, z, hL, BL.len(z), Lk.len.vd(z, d, h2, Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL)), out, ok, isb, v)
''' % dict(BP=BP, HDMF=HDMF, OKP=OKP, KP2=KP2, GDV=GDV, BPA=BPA, L=L, BYt=BY('tail'), H0T=lt('0n', 'Pk.lenn(t)'), KA2=KA2, AZ=AZ, HBF=HBF, HBFA=HBFA, AHf=AHf))

sys.stdout.write('\n'.join(out))
