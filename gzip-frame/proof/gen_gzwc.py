# Generates gzwc.bend: python3 gen_gzwc.py > gzwc.bend (run from this
# directory). decode_verified on a whole Gzip: the fast path or dm.
import sys
L = 'List<&2, U32>'
PR = 'Array<U32> & U32'
AZ = 'H2.AZ(d, z)'
RS = 'Lk.rev_onto(z, [])'
EO = 'Words.depth_for(((BL.len(out) >> 2n) + 3 : U32))'
HF = 'Lk.rev_onto(out, [])'
A0 = 'Arr.AR.toArr(Pk.packr(%s, []))' % EO
AF = 'Arr.AR.toArr(Pk.packr(%s, %s))' % (EO, HF)
GOK = 'Gz.GzOk{%s, BL.len(out)}' % AF
B30 = '1n+Arr.AR.P2(30n)'
N4 = '(n - 4 : U32)'
N8 = '(n - 8 : U32)'
NEW = lambda s: 'Array.new(U32, Words.depth_for(((%s >> 2n) + 3 : U32)), 0)' % s


def chain(T, start, steps):
    if len(steps) == 1:
        return steps[0][1]
    nxt, p = steps[0]
    return 'Equal.trans(%s, %s, %s, %s, %s, %s)' % (T, start, nxt, steps[-1][0], p, chain(T, nxt, steps[1:]))


def cong(A, B, f, x, y, p):
    return 'Equal.cong(%s, %s, %s, %s, %s, %s)' % (A, B, f, x, y, p)


def sym(T, x, y, p):
    return 'Equal.sym(%s, %s, %s, %s)' % (T, x, y, p)


def cons(xs, tl):
    r = tl
    for x in reversed(xs):
        r = 'Con{%s, %s}' % (x, r)
    return r


def trl(o, tl):
    CR = 'G.crc32(%s)' % o
    SZ = 'U32.from_nat(List.length(&2, U32, %s))' % o
    t = ['U32.and(%s, 255)' % CR, 'U32.and(U32.shrn(%s, 8n), 255)' % CR, 'U32.and(U32.shrn(%s, 16n), 255)' % CR, 'U32.shrn(%s, 24n)' % CR]
    s = ['U32.and(%s, 255)' % SZ, 'U32.and(U32.shrn(%s, 8n), 255)' % SZ, 'U32.and(U32.shrn(%s, 16n), 255)' % SZ, 'U32.shrn(%s, 24n)' % SZ]
    B4 = lambda xs: 'By.b4(By.byte0(U32.and(%s, 255)), By.byte0(U32.and(%s, 255)), By.byte0(U32.and(%s, 255)), By.byte0(U32.and(%s, 255)))' % tuple(xs)
    return dict(CR=CR, SZ=SZ, R8=cons(t + s, tl), C4='[%s]' % ', '.join(t), S4=cons(s, tl), B4T=B4(t), B4S=B4(s))


HP = ('+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: %(L)s, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, '
      '+n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +cap: U32, +hcl: {4294966271 == cap : U32}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, '
      '+out: %(L)s, +he: {Nat.is_lt(%(EO)s, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+%(EO)s, 32n) == True{} : Bool}, '
      '+hbe: {Nat.is_lt(Pk.lenn(%(HF)s), Lk.Bd(%(EO)s)) == True{} : Bool}, +h30: {Nat.is_lt(Pk.lenn(%(HF)s), %(B30)s) == True{} : Bool}, '
      '+hlo: {U32.to_nat(BL.len(out)) == Pk.lenn(%(HF)s) : Nat}') % dict(L=L, EO=EO, HF=HF, B30=B30)
HA = 'd, hd, h2, z, hL, n, hn, cap, hcl, Q, hQ, out, he, h2e, hbe, h30, hlo'
HDM = '+hdm: {Gz.dm(%s, n) == %s : Gz.Gv}' % (AZ, GOK)


def mf(o, tl, hb, h3, m):
    return ('W8.MF(d, hd, h2, z, hL, n, hn, %s, he, h2e, cap, hcl, Q, hQ, [], 0, {==}, [], 0, {==}, %s, %s, %s, %s, False{}, z, {==}, %s)'
            % (EO, o, tl, hb, h3, m))


def mfr(o, tl):
    x = trl(o, tl)
    return 'W8.MFR(d, z, %s, [], %s, %s, 0, 0, n, %s, %s)' % (EO, o, tl, x['CR'], x['SZ'])


MFP = '+hob: {Sp.is_bytes(%(o)s) == True{} : Bool}, +q: U32, +hm: {Gzh.magic_at(%(AZ)s, 0) == (%(AZ)s, True{}) : Array<U32> & Bool}, +hq: {Gzh.gz_body_at(%(AZ)s, 0, n) == (%(AZ)s, q) : %(PR)s}, +hh: {Gzh.hcrc_at(%(AZ)s, 0, q) == (%(AZ)s, True{}) : Array<U32> & Bool}, +PRE: %(L)s, +en: U32, +hen: {U32.to_nat(en) == Pk.lenn(PRE) : Nat}, +hzP: {z == BL.app(PRE, %(R8)s) : %(L)s}, +k: U32, +hk: {U32.to_nat(k) == Pk.lenn(Lk.rev_onto(%(o)s, [])) : Nat}, +hfin: {Gz.fin(Gz.gz_inf(%(AZ)s, q, n, %(A0)s, 0)) == Gz.Fin{%(AZ)s, Arr.AR.toArr(Pk.packr(%(EO)s, Lk.rev_onto(%(o)s, []))), k, en} : Gz.Fin}'
MFA = 'hob, q, hm, hq, hh, PRE, en, hen, hzP, k, hk, hfin'
MATCH = '''  match r:
    case (+hob, r0):
      match r0:
        case (+q, r1):
          match r1:
            case (+hm, r2):
              match r2:
                case (+hq, r3h):
                  match r3h:
                    case (+hh, r3):
                      match r3:
                        case (+PRE, r4):
                          match r4:
                            case (+en, r5):
                              match r5:
                                case (+hen, r6):
                                  match r6:
                                    case (+hzP, r7):
                                      match r7:
                                        case (+k, r8):
                                          match r8:
                                            case (+hk, +hfin):
                                              %s'''

out = []
w = out.append
w('''# Multi-member gzip, part 12: decode_verified on a whole Gzip (PROOF-PLAN.md
# in gralha-deflate, "Multi-member gzip"). Its fast path inflates the first
# member into an array sized by the file's last ISIZE; it answers only if
# that ISIZE is at most 2^30 and the member ends 8 bytes before the file
# does, else it is dm (gzwb DMG). For one member that is its trailer's
# check (gzw8's facts: the magic, the header's end q, the inflate's Fin,
# the trailer's bytes). For several, the first member's end (the same
# whatever the array, gzwa FEN) has the rest's bytes after it, so the
# fast path never answers. Generated by gen_gzwc.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../head.bend as Gzh
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/outword.bend as Ow
import ../../deflate/proof/dfsc.bend as Fs
import ../../deflate/proof/cs12.bend as C12
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gcf1.bend as Gc1
import ./gzu.bend as U
import ./gzw8.bend as W8
import ./gzw9.bend as W9
import ./gzwa.bend as Ga
import ./gzwb.bend as Wb
import ../../crc32/crc32.bend as Crc32
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/bytes.bend as By
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# Arithmetic
# ----------

def ADDK(k: Nat, +a: Nat, +b: Nat) -> {Nat.add(a, Nat.add(k, b)) == Nat.add(k, Nat.add(a, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Equal.trans(Nat, Nat.add(a, 1n+Nat.add(j, b)), 1n+Nat.add(a, Nat.add(j, b)), 1n+Nat.add(j, Nat.add(a, b)), Arr.C4.Nat.add_succ(a, Nat.add(j, b)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, Nat.add(j, b)), Nat.add(j, Nat.add(a, b)), ADDK(j, a, b)))

# a + (k + b) == (a + b) + k
def ADDR(+k: Nat, +a: Nat, +b: Nat) -> {Nat.add(a, Nat.add(k, b)) == Nat.add(Nat.add(a, b), k) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(k, b)), Nat.add(k, Nat.add(a, b)), Nat.add(Nat.add(a, b), k), ADDK(k, a, b), Equal.sym(Nat, Nat.add(Nat.add(a, b), k), Nat.add(k, Nat.add(a, b)), Arr.C4.Nat.add_comm(Nat.add(a, b), k)))

# a Gzip has bytes
def GZP(+Y: %(L)s, +o: %(L)s, v: G.Gzip<Y, o>) -> {Nat.is_lt(0n, Pk.lenn(Y)) == True{} : Bool}:
  match v:
    case G.One{+m}:
      W9.MSZ(Y, o, [], m)
    case G.Many{+o1, +rest, +m, +o2, k, +ho}:
      Nt.le.lt(0n, Pk.lenn(rest), Pk.lenn(Y), {==}, W9.MSZ(Y, o1, rest, m))

# x == x + r with r > 0 is impossible
def NOGROW(-A: Type, +x: Nat, +r: Nat, +h0: {Nat.is_lt(0n, r) == True{} : Bool}, +e: {x == Nat.add(x, r) : Nat}) -> A:
  +h1 = Equal.trans(Bool, Nat.is_lt(x, x), Nat.is_lt(Nat.add(x, 0n), Nat.add(x, r)), True{},
    Equal.trans(Bool, Nat.is_lt(x, x), Nat.is_lt(Nat.add(x, 0n), x), Nat.is_lt(Nat.add(x, 0n), Nat.add(x, r)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(y, x), x, Nat.add(x, 0n), Equal.sym(Nat, Nat.add(x, 0n), x, Arr.C4.Nat.add_zero(x))),
      Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(x, 0n), y), x, Nat.add(x, r), e)),
    Nt.lt.addl(x, 0n, r, h0))
  Nt.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(x, 1n+x), True{}, Equal.sym(Bool, Nat.is_lt(x, 1n+x), False{}, Nt.lt.nsucc(x, x, h1)), Nt.lt.self(x)))

# The fast path's Fin, read through its erasure
# ---------------------------------------------

def Fo(f: Gz.Fin) -> Array<U32>:
  match f:
    case Gz.Fin{a, out, k, e}:
      out

def DV2(fe: Ga.FinE, out: Array<U32>, +n: U32, +s: U32) -> Gz.Gv:
  match fe:
    case Ga.FinE{a, +m, +e}:
      Gz.dv_one(U32.is_eq(e, %(N8)s), a, out, m, n, s)

def DF(f: Gz.Fin, +n: U32, +s: U32) -> {Gz.dv_fin(f, n, s) == DV2(Ga.Ef(f), Fo(f), n, s) : Gz.Gv}:
  match f:
    case Gz.Fin{a, out, k, e}:
      {==}
''' % dict(L=L, N8=N8))

# ------------------------------------------------------------------ One
x1 = trl('out', '[]')
PC4 = 'BL.app(PRE, %s)' % x1['C4']
hzI = chain(L, 'z', [('BL.app(PRE, %s)' % x1['R8'], 'hzP'), ('BL.app(%s, %s)' % (PC4, x1['S4']), sym(L, 'BL.app(%s, %s)' % (PC4, x1['S4']), 'BL.app(PRE, %s)' % x1['R8'], 'Lk.app.assoc(PRE, %s, %s)' % (x1['C4'], x1['S4'])))])
hx4 = chain('Nat', 'U32.to_nat(n)', [('Pk.lenn(z)', 'hn'), ('Pk.lenn(BL.app(%s, %s))' % (PC4, x1['S4']), cong(L, 'Nat', 'l => Pk.lenn(l)', 'z', 'BL.app(%s, %s)' % (PC4, x1['S4']), hzI)), ('Nat.add(Pk.lenn(%s), U32.to_nat(4))' % PC4, 'Lk.lenn.app(%s, %s)' % (PC4, x1['S4']))])
hI4 = chain(PR, 'Words.le32_at(%s, %s)' % (AZ, N4), [
    ('(%s, %s)' % (AZ, x1['B4S']), 'H2.LE(d, hd, h2, z, hL, %s, %s, %s, %s, Fs.SUBB(n, 4, Pk.lenn(%s), %s))' % (PC4, x1['S4'], hzI, N4, PC4, hx4)),
    ('(%s, %s)' % (AZ, x1['SZ']), cong('U32', PR, 'u => (%s, u)' % AZ, x1['B4S'], x1['SZ'], 'W8.LE4(%s)' % x1['SZ']))])
hx8 = chain('Nat', 'U32.to_nat(n)', [('Pk.lenn(z)', 'hn'), ('Pk.lenn(BL.app(PRE, %s))' % x1['R8'], cong(L, 'Nat', 'l => Pk.lenn(l)', 'z', 'BL.app(PRE, %s)' % x1['R8'], 'hzP')), ('Nat.add(Pk.lenn(PRE), U32.to_nat(8))', 'Lk.lenn.app(PRE, %s)' % x1['R8'])])
hc8 = chain(PR, 'Words.le32_at(%s, %s)' % (AZ, N8), [
    ('(%s, %s)' % (AZ, x1['B4T']), 'H2.LE(d, hd, h2, z, hL, PRE, %s, hzP, %s, Fs.SUBB(n, 8, Pk.lenn(PRE), %s))' % (x1['R8'], N8, hx8)),
    ('(%s, %s)' % (AZ, x1['CR']), cong('U32', PR, 'u => (%s, u)' % AZ, x1['B4T'], x1['CR'], 'W8.LE4(%s)' % x1['CR']))])
eLO = 'Lk.ro.len0(out)'  # lenn(rev_onto(out, [])) == lenn out
hbo = chain('Bool', 'Nat.is_lt(Pk.lenn(out), Lk.Bd(%s))' % EO, [('Nat.is_lt(Pk.lenn(%s), Lk.Bd(%s))' % (HF, EO), cong('Nat', 'Bool', 'x => Nat.is_lt(x, Lk.Bd(%s))' % EO, 'Pk.lenn(out)', 'Pk.lenn(%s)' % HF, sym('Nat', 'Pk.lenn(%s)' % HF, 'Pk.lenn(out)', eLO))), ('True{}', 'hbe')])
hkn = chain('Nat', 'U32.to_nat(k)', [('Pk.lenn(%s)' % HF, 'hk'), ('Pk.lenn(out)', eLO)])
eCR = chain('U32', 'Crc32.list(0, out)', [
    ('G.crc32(BL.bytes(out))', sym('U32', 'G.crc32(BL.bytes(out))', 'Crc32.list(0, out)', 'Gc1.CRC(out)')),
    (x1['CR'], cong(L, 'U32', 'l => G.crc32(l)', 'BL.bytes(out)', 'out', 'C12.bytes.id(out, hob)'))])
hx0 = chain(PR, 'Crc32.fast(%s, 0, k, 0)' % AF, [
    ('(%s, Crc32.list(0, out))' % AF, 'U.USEG(%s, he, h2e, [], out, %s, 0, {==}, k, %s, 0)' % (EO, hbo, hkn)),
    ('(%s, %s)' % (AF, x1['CR']), cong('U32', PR, 'u => (%s, u)' % AF, 'Crc32.list(0, out)', x1['CR'], eCR))])
ek = 'Nt.uinj(k, BL.len(out), Equal.trans(Nat, U32.to_nat(k), Pk.lenn(%s), U32.to_nat(BL.len(out)), hk, %s))' % (HF, sym('Nat', 'U32.to_nat(BL.len(out))', 'Pk.lenn(%s)' % HF, 'hlo'))
eSZ = 'Nt.hfl(BL.len(out), List.length(&2, U32, out), %s)' % chain('Nat', 'U32.to_nat(BL.len(out))', [('Pk.lenn(%s)' % HF, 'hlo'), ('Pk.lenn(out)', eLO), ('List.length(&2, U32, out)', sym('Nat', 'List.length(&2, U32, out)', 'Pk.lenn(out)', 'H2.lenL(out)'))])
SZ = x1['SZ']
CR = x1['CR']
OP = '%s, %s, %s' % (HP, HDM, MFP % dict(o='out', AZ=AZ, PR=PR, L=L, R8=x1['R8'], A0=A0, EO=EO))
OA = '%s, hdm, %s' % (HA, MFA)
FX = 'Gz.fin(Gz.gz_inf(%s, q, n, %s, 0))'
eNEW = chain('Array<U32>', NEW(SZ), [(NEW('BL.len(out)'), cong('U32', 'Array<U32>', 'u => %s' % NEW('u'), SZ, 'BL.len(out)', eSZ)), (A0, 'Pk.Zt.new(%s)' % EO)])
doo_true = chain('Gz.Gv', 'Gz.dv_check(Words.le32_at(%s, %s), %s, k, %s)' % (AZ, N8, AF, SZ), [
    ('Gz.dv_check((%s, %s), %s, k, %s)' % (AZ, CR, AF, SZ), cong(PR, 'Gz.Gv', 'r => Gz.dv_check(r, %s, k, %s)' % (AF, SZ), 'Words.le32_at(%s, %s)' % (AZ, N8), '(%s, %s)' % (AZ, CR), hc8)),
    ('Gz.gv_crc((%s, %s), k, %s, %s)' % (AF, CR, CR, SZ), cong(PR, 'Gz.Gv', 'r => Gz.gv_crc(r, k, %s, %s)' % (CR, SZ), 'Crc32.fast(%s, 0, k, 0)' % AF, '(%s, %s)' % (AF, CR), hx0)),
    ('Gz.gv_ok(True{}, U32.is_eq(k, %s), %s, k)' % (SZ, AF), cong('Bool', 'Gz.Gv', 'b => Gz.gv_ok(b, U32.is_eq(k, %s), %s, k)' % (SZ, AF), 'U32.is_eq(%s, %s)' % (CR, CR), 'True{}', 'Nt.ueqr(%s)' % CR)),
    ('Gz.gv_ok(True{}, U32.is_eq(BL.len(out), %s), %s, k)' % (SZ, AF), cong('U32', 'Gz.Gv', 'u => Gz.gv_ok(True{}, U32.is_eq(u, %s), %s, k)' % (SZ, AF), 'k', 'BL.len(out)', ek)),
    ('Gz.gv_ok(True{}, U32.is_eq(BL.len(out), BL.len(out)), %s, k)' % AF, cong('U32', 'Gz.Gv', 'u => Gz.gv_ok(True{}, U32.is_eq(BL.len(out), u), %s, k)' % AF, SZ, 'BL.len(out)', eSZ)),
    ('Gz.gv_ok(True{}, True{}, %s, k)' % AF, cong('Bool', 'Gz.Gv', 'b => Gz.gv_ok(True{}, b, %s, k)' % AF, 'U32.is_eq(BL.len(out), BL.len(out))', 'True{}', 'Nt.ueqr(BL.len(out))')),
    (GOK, cong('U32', 'Gz.Gv', 'u => Gz.GzOk{%s, u}' % AF, 'k', 'BL.len(out)', ek))])
dso_true = chain('Gz.Gv', 'Gz.dv_hdr(Gzh.gz_body_at(%s, 0, n), n, %s)' % (AZ, SZ), [
    ('Gz.dv_hdr((%s, q), n, %s)' % (AZ, SZ), cong(PR, 'Gz.Gv', 'r => Gz.dv_hdr(r, n, %s)' % SZ, 'Gzh.gz_body_at(%s, 0, n)' % AZ, '(%s, q)' % AZ, 'hq')),
    ('Gz.dv_body((%s, q), n, %s)' % (AZ, SZ), cong('Array<U32> & Bool', 'Gz.Gv', 'r => Gz.dv_hcv(r, q, n, %s)' % SZ, 'Gzh.hcrc_at(%s, 0, q)' % AZ, '(%s, True{})' % AZ, 'hh')),
    ('Gz.dv_fin(%s, n, %s)' % (FX % (AZ, A0), SZ), cong('Array<U32>', 'Gz.Gv', 'x => Gz.dv_fin(%s, n, %s)' % (FX % (AZ, 'x'), SZ), NEW(SZ), A0, eNEW)),
    ('Gz.dv_fin(Gz.Fin{%s, %s, k, en}, n, %s)' % (AZ, AF, SZ), cong('Gz.Fin', 'Gz.Gv', 'f => Gz.dv_fin(f, n, %s)' % SZ, FX % (AZ, A0), 'Gz.Fin{%s, %s, k, en}' % (AZ, AF), 'hfin')),
    (GOK, 'UT.oo(U32.is_eq(en, %s), %s)' % (N8, OA))])
w('''# One member
# ----------

# after the fast path's inflate: the trailer's check, or dm
def UT.oo(b2: Bool, %(OP)s) -> {Gz.dv_one(b2, %(AZ)s, %(AF)s, k, n, %(SZ)s) == %(GOK)s : Gz.Gv}:
  match b2:
    case False{}:
      hdm
    case True{}:
      %(doo)s

# ISIZE at most 2^30 or not
def UT.os(b: Bool, %(OP)s) -> {Gz.dv_sized(b, %(AZ)s, n, %(SZ)s) == %(GOK)s : Gz.Gv}:
  match b:
    case False{}:
      hdm
    case True{}:
      %(dso)s

def UT.o(%(HP)s, %(HDM)s, r: %(MFR)s) -> {Gz.decode_verified(%(AZ)s, n) == %(GOK)s : Gz.Gv}:
%(match)s
''' % dict(OP=OP, AZ=AZ, AF=AF, SZ=SZ, GOK=GOK, doo=doo_true, dso=dso_true, HP=HP, HDM=HDM, MFR=mfr('out', '[]'),
           match=MATCH % chain('Gz.Gv', 'Gz.decode_verified(%s, n)' % AZ, [
               ('Gz.dv_magic((%s, True{}), n)' % AZ, cong('Array<U32> & Bool', 'Gz.Gv', 'r => Gz.dv_magic(r, n)', 'Gzh.magic_at(%s, 0)' % AZ, '(%s, True{})' % AZ, 'hm')),
               ('Gz.dv_size((%s, %s), n)' % (AZ, SZ), cong(PR, 'Gz.Gv', 'r => Gz.dv_size(r, n)', 'Words.le32_at(%s, %s)' % (AZ, N4), '(%s, %s)' % (AZ, SZ), hI4)),
               (GOK, 'UT.os(U32.is_le(%s, 1073741824), %s)' % (SZ, OA))])))

# ------------------------------------------------------------------ Many
# Generic in the array depth e, the answer g (dm's), the first member's
# trailer values cv, sv and what follows it (rest, with bytes): gzwe's
# rejected law uses it for damaged files.
def trlg(tl):
    t = ['U32.and(cv, 255)', 'U32.and(U32.shrn(cv, 8n), 255)', 'U32.and(U32.shrn(cv, 16n), 255)', 'U32.shrn(cv, 24n)']
    u = ['U32.and(sv, 255)', 'U32.and(U32.shrn(sv, 8n), 255)', 'U32.and(U32.shrn(sv, 16n), 255)', 'U32.shrn(sv, 24n)']
    return dict(R8=cons(t + u, tl))
x2 = trlg('rest')
AE = 'Arr.AR.toArr(Pk.packr(e, []))'
HPG = ('+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: %(L)s, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, '
       '+n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +e: Nat, -g: Gz.Gv, +hdm: {Gz.dm(%(AZ)s, n) == g : Gz.Gv}') % dict(L=L, AZ=AZ)
HAG = 'd, hd, h2, z, hL, n, hn, e, g, hdm'
MP = '%s, +o1: %s, +rest: %s, +h0r: {Nat.is_lt(0n, Pk.lenn(rest)) == True{} : Bool}, +cv: U32, +sv: U32, %s' % (HPG, L, L, MFP % dict(o='o1', AZ=AZ, PR=PR, L=L, R8=x2['R8'], A0=AE, EO='e'))
MA = '%s, o1, rest, h0r, cv, sv, %s' % (HAG, MFA)
MFRG = 'W8.MFR(d, z, e, [], o1, rest, 0, 0, n, cv, sv)'
J = 'Nat.add(Pk.lenn(PRE), Nat.add(4n, Pk.lenn(rest)))'
LZ = 'Nat.add(Pk.lenn(PRE), Nat.add(8n, Pk.lenn(rest)))'
eLZ = chain('Nat', 'Pk.lenn(z)', [('Pk.lenn(BL.app(PRE, %s))' % x2['R8'], cong(L, 'Nat', 'l => Pk.lenn(l)', 'z', 'BL.app(PRE, %s)' % x2['R8'], 'hzP')), (LZ, 'Lk.lenn.app(PRE, %s)' % x2['R8'])])
hx4m = chain('Nat', 'U32.to_nat(n)', [('Pk.lenn(z)', 'hn'), (LZ, eLZ), ('Nat.add(%s, U32.to_nat(4))' % J, 'ADDR(4n, Pk.lenn(PRE), Nat.add(4n, Pk.lenn(rest)))')])
hb4 = chain('Bool', 'Nat.is_lt(Nat.add(4n, %s), Lk.Bd(d))' % J, [
    ('Nat.is_lt(Pk.lenn(z), Lk.Bd(d))', cong('Nat', 'Bool', 'x => Nat.is_lt(x, Lk.Bd(d))', 'Nat.add(4n, %s)' % J, 'Pk.lenn(z)', chain('Nat', 'Nat.add(4n, %s)' % J, [
        ('Nat.add(%s, 4n)' % J, 'Arr.C4.Nat.add_comm(4n, %s)' % J),
        ('U32.to_nat(n)', sym('Nat', 'U32.to_nat(n)', 'Nat.add(%s, 4n)' % J, hx4m)),
        ('Pk.lenn(z)', 'hn')]))),
    ('True{}', 'Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL)')])
XS = 'By.b4(By.byte0(Pk.Sp(%s, %s)), By.byte0(Pk.Sp(%s, 1n+%s)), By.byte0(Pk.Sp(%s, 2n+%s)), By.byte0(Pk.Sp(%s, 3n+%s)))' % (RS, J, RS, J, RS, J, RS, J)
hG = 'Ow.le.ok(d, hd, h2, %s, %s, %s, Fs.SUBB(n, 4, %s, %s), H2.RL(d, z, hL), %s)' % (RS, N4, J, J, hx4m, hb4)
FXS = FX % (AZ, NEW(XS))
O1A = 'Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(o1, [])))'
eE = chain('Ga.FinE', 'Ga.Ef(%s)' % FXS, [
    ('Ga.Ef(%s)' % (FX % (AZ, AE)), 'Ga.FEN(d, z, q, n, %s, e, 0)' % XS),
    ('Ga.FinE{%s, k, en}' % AZ, cong('Gz.Fin', 'Ga.FinE', 'f => Ga.Ef(f)', FX % (AZ, AE), 'Gz.Fin{%s, %s, k, en}' % (AZ, O1A), 'hfin'))])
# en == n - 8 is impossible: rest has bytes
hx8m = chain('Nat', 'U32.to_nat(n)', [('Pk.lenn(z)', 'hn'), (LZ, eLZ), ('Nat.add(Nat.add(Pk.lenn(PRE), Pk.lenn(rest)), U32.to_nat(8))', 'ADDR(8n, Pk.lenn(PRE), Pk.lenn(rest))')])
eGrow = chain('Nat', 'Pk.lenn(PRE)', [
    ('U32.to_nat(en)', sym('Nat', 'U32.to_nat(en)', 'Pk.lenn(PRE)', 'hen')),
    ('U32.to_nat(%s)' % N8, cong('U32', 'Nat', 'u => U32.to_nat(u)', 'en', N8, 'Nt.ueq(en, %s, hb2)' % N8)),
    ('Nat.add(Pk.lenn(PRE), Pk.lenn(rest))', 'Fs.SUBB(n, 8, Nat.add(Pk.lenn(PRE), Pk.lenn(rest)), %s)' % hx8m)])
dsm_true = chain('Gz.Gv', 'Gz.dv_hdr(Gzh.gz_body_at(%s, 0, n), n, %s)' % (AZ, XS), [
    ('Gz.dv_hdr((%s, q), n, %s)' % (AZ, XS), cong(PR, 'Gz.Gv', 'r => Gz.dv_hdr(r, n, %s)' % XS, 'Gzh.gz_body_at(%s, 0, n)' % AZ, '(%s, q)' % AZ, 'hq')),
    ('Gz.dv_body((%s, q), n, %s)' % (AZ, XS), cong('Array<U32> & Bool', 'Gz.Gv', 'r => Gz.dv_hcv(r, q, n, %s)' % XS, 'Gzh.hcrc_at(%s, 0, q)' % AZ, '(%s, True{})' % AZ, 'hh')),
    ('DV2(Ga.Ef(%s), Fo(%s), n, %s)' % (FXS, FXS, XS), 'DF(%s, n, %s)' % (FXS, XS)),
    ('DV2(Ga.FinE{%s, k, en}, Fo(%s), n, %s)' % (AZ, FXS, XS), cong('Ga.FinE', 'Gz.Gv', 'f => DV2(f, Fo(%s), n, %s)' % (FXS, XS), 'Ga.Ef(%s)' % FXS, 'Ga.FinE{%s, k, en}' % AZ, eE)),
    ('g', 'UT.mo(U32.is_eq(en, %s), %s, {==})' % (N8, MA))])
w('''# Several members
# ----------------

# after the fast path's inflate: the first member ends before n - 8, so dm
def UT.mo(b2: Bool, %(MP)s, +hb2: {U32.is_eq(en, %(N8)s) == b2 : Bool}) -> {Gz.dv_one(b2, %(AZ)s, Fo(%(FXS)s), k, n, %(XS)s) == g : Gz.Gv}:
  match b2:
    case False{}:
      hdm
    case True{}:
      NOGROW({Gz.dv_one(True{}, %(AZ)s, Fo(%(FXS)s), k, n, %(XS)s) == g : Gz.Gv}, Pk.lenn(PRE), Pk.lenn(rest), h0r, %(eGrow)s)

def UT.ms(b: Bool, %(MP)s) -> {Gz.dv_sized(b, %(AZ)s, n, %(XS)s) == g : Gz.Gv}:
  match b:
    case False{}:
      hdm
    case True{}:
      %(dsm)s

# Exported: a first member at 0 (its facts r, for any array depth e and
# trailer values) with bytes after it: decode_verified is dm
def UT.m(%(HPG)s, +o1: %(L)s, +rest: %(L)s, +h0r: {Nat.is_lt(0n, Pk.lenn(rest)) == True{} : Bool}, +cv: U32, +sv: U32, r: %(MFR)s) -> {Gz.decode_verified(%(AZ)s, n) == g : Gz.Gv}:
%(match)s
''' % dict(N8=N8, MP=MP, AZ=AZ, FXS=FXS, XS=XS, eGrow=eGrow, dsm=dsm_true, HPG=HPG, L=L, MFR=MFRG,
           match=MATCH % chain('Gz.Gv', 'Gz.decode_verified(%s, n)' % AZ, [
               ('Gz.dv_magic((%s, True{}), n)' % AZ, cong('Array<U32> & Bool', 'Gz.Gv', 'r => Gz.dv_magic(r, n)', 'Gzh.magic_at(%s, 0)' % AZ, '(%s, True{})' % AZ, 'hm')),
               ('Gz.dv_size((%s, %s), n)' % (AZ, XS), cong(PR, 'Gz.Gv', 'r => Gz.dv_size(r, n)', 'Words.le32_at(%s, %s)' % (AZ, N4), '(%s, %s)' % (AZ, XS), hG)),
               ('g', 'UT.ms(U32.is_le(%s, 1073741824), %s)' % (XS, MA))])))


# bounds on o1 from out == o1 ++ o2 (gzw9's eH / bnd, Hf := rev_onto(out, []))
def eHc():
    return chain(L, 'Lk.rev_onto(o2, Lk.rev_onto(o1, []))', [
        ('Lk.rev_onto(BL.app(o1, o2), [])', sym(L, 'Lk.rev_onto(BL.app(o1, o2), [])', 'Lk.rev_onto(o2, Lk.rev_onto(o1, []))', 'Lk.ro.app(o1, o2, [])')),
        ('Lk.rev_onto(List.append(&2, U32, o1, o2), [])', cong(L, L, 'l => Lk.rev_onto(l, [])', 'BL.app(o1, o2)', 'List.append(&2, U32, o1, o2)', sym(L, 'List.append(&2, U32, o1, o2)', 'BL.app(o1, o2)', 'Gh4.LA(o1, o2)'))),
        (HF, cong(L, L, 'l => Lk.rev_onto(l, [])', 'List.append(&2, U32, o1, o2)', 'out', sym(L, 'out', 'List.append(&2, U32, o1, o2)', 'ho')))])


def bnd(B, hb):
    X = 'Lk.rev_onto(o1, [])'
    return 'Nt.lt.addr(Pk.lenn(o2), Pk.lenn(%s), %s, %s)' % (X, B, chain('Bool', 'Nat.is_lt(Nat.add(Pk.lenn(o2), Pk.lenn(%s)), %s)' % (X, B), [
        ('Nat.is_lt(Pk.lenn(%s), %s)' % (HF, B), cong('Nat', 'Bool', 'x => Nat.is_lt(x, %s)' % B, 'Nat.add(Pk.lenn(o2), Pk.lenn(%s))' % X, 'Pk.lenn(%s)' % HF, chain('Nat', 'Nat.add(Pk.lenn(o2), Pk.lenn(%s))' % X, [
            ('Pk.lenn(Lk.rev_onto(o2, %s))' % X, sym('Nat', 'Pk.lenn(Lk.rev_onto(o2, %s))' % X, 'Nat.add(Pk.lenn(o2), Pk.lenn(%s))' % X, 'Lk.ro.len(o2, %s)' % X)),
            ('Pk.lenn(%s)' % HF, cong(L, 'Nat', 'l => Pk.lenn(l)', 'Lk.rev_onto(o2, %s)' % X, HF, 'eH'))]))),
        ('True{}', hb)]))


w('''# Exported: decode_verified on a Gzip<z, out> (the hypotheses as gzwb's DMG)
def UT.s(%(HP)s, %(HDM)s, v: G.Gzip<z, out>) -> {Gz.decode_verified(%(AZ)s, n) == %(GOK)s : Gz.Gv}:
  match v:
    case G.One{+m}:
      UT.o(%(HA)s, hdm, %(mf1)s)
    case G.Many{+o1, +rest, +m, +o2, +k2, +ho}:
      +eH = %(eH)s
      UT.m(d, hd, h2, z, hL, n, hn, %(EO)s, %(GOK)s, hdm, o1, rest, GZP(rest, o2, k2), %(CR1)s, %(SZ1)s, %(mf2)s)

def UT(%(HP)s, +v: G.Gzip<z, out>) -> {Gz.decode_verified(%(AZ)s, n) == %(GOK)s : Gz.Gv}:
  UT.s(%(HA)s, Wb.DMG(%(HA)s, v), v)
''' % dict(HP=HP, HDM=HDM, AZ=AZ, GOK=GOK, HA=HA, mf1=mf('out', '[]', 'hbe', 'h30', 'm'), eH=eHc(),
           EO=EO, CR1=trl('o1', 'rest')['CR'], SZ1=trl('o1', 'rest')['SZ'], mf2=mf('o1', 'rest', bnd('Lk.Bd(%s)' % EO, 'hbe'), bnd(B30, 'h30'), 'm')))
sys.stdout.write('\n'.join(out))
