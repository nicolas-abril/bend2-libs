# Generates ghb.bend: python3 gen_ghb.py > ghb.bend (run from this
# directory). SPEC.bend's BadHcrc member (FHCRC set, a CRC16 that is not
# the header's): the walk fails at it (HBW.m, for dm), and decode_verified
# fails when it is the first member (HBV.m).
import sys

L = 'List<&2, U32>'
PR = 'Array<U32> & U32'
PB = 'Array<U32> & Bool'
AZ = 'H2.AZ(d, z)'
P0 = '[31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]'
HDR4 = 'G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)'
HDRM = 'G.header(flg, mtime, xfl, osb, ex, nm, cm)'
C2R = 'Con{c0, Con{c1, rest}}'
RZ = 'BL.app(%s, BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))' % P0
ZS = 'BL.app([m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))'
X5 = 'BL.app(BL.app(BL.app(BL.app(W, %s), ex), nm), cm)' % P0
D1 = 'U32.is_ne(U32.and(flg, 2), 0)'

BP = ('+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: %s, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, '
      '+n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}') % L
BPA = 'd, hd, h2, z, hL, n, hn'


def bad(hdr, mt):
    # the BadHcrc fields after flg, mtime: as SPEC.bend's constructor, for a header hdr
    return ('+flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, %s, +xfl: U32, +osb: U32, +ex: %s, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: %s, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, '
            '+cm: %s, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(%s) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32') % (mt, L, L, L, hdr)


HBP = ('%s, +W: %s, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, %s, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, '
       '+hbad: {G.hcrc_ok(flg, %s, [c0, c1]) == False{} : Bool}, +rest: %s, +hzR: {z == BL.app(W, %s) : %s}') % (
    BP, L, bad(HDR4, '+m0: U32, +m1: U32, +m2: U32, +m3: U32'), HDR4, L, RZ, L)
HBA = '%s, W, w, hw, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR' % BPA


def at0(s):
    return s.replace('+W: %s, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, ' % L, '').replace('BL.app(W, ', 'BL.app([], ')


HBP0 = at0(HBP)
HBA0 = HBA.replace('W, w, hw, ', '')
HBA0c = HBA.replace('W, w, hw, ', '[], 0, {==}, ')

RSG = 'H2.RS(%s, Gzh.gz_body_from(Words.byte_at(%s, (w + 3 : U32)), w, n), Pk.lenn(BL.app(%s, [c0, c1])))' % (AZ, AZ, X5)

out = []
w = out.append
w('''# SPEC.bend's BadHcrc (law rejected, gzwk): a member's header as Member
# has it, FHCRC set, its CRC16 c0 c1 not the header's. Its magic passes
# (gzw7 MAG), its header walk ends at q (gch5 GBc, by the CRC16's shape
# alone), and hcrc_at fails there (ghm HMB). So the walk at it is WbadData
# (HBW.m, dm's pass), and decode_verified with it first is GzBadData or dm
# (HBV.m). MTIME, of length 4, is matched to four bytes first. Generated
# by gen_ghb.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gch5.bend as H5
import ./ghm.bend as Hm
import ./gzw7.bend as W7
import ./gzwg.bend as Wg
import ./gzwh.bend as Wh
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
''')

X = 'List.append(&2, U32, ex, List.append(&2, U32, nm, cm))'
w('''# The header
# ----------

# the header's walk ends at q, after the CRC16 (two bytes: GBc by its shape)
def HB.gb(%(HBP)s) -> %(RSG)s:
  +X = %(X)s
  +hX = Gh4.IAR(%(P0)s, X, hby)
  +hNC = Gh4.IAR(ex, List.append(&2, U32, nm, cm), hX)
  +h2c = Equal.trans(Bool, H2.C2([c0, c1], %(D1)s), H2.C2([c0, c1], True{}), True{}, Equal.cong(Bool, Bool, b => H2.C2([c0, c1], b), %(D1)s, True{}, Equal.trans(Bool, %(D1)s, G.flag(flg, 1n), True{}, H1.FL1(flg), hs)), {==})
  H5.GBc(w, d, hd, h2, z, hL, n, hn, W, hw, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1], rest, hzR, W7.LT256(flg, hf), Gh4.IAL(ex, List.append(&2, U32, nm, cm), hX), Gh4.IAL(nm, cm, hNC), Gh4.IAR(nm, cm, hNC), hx, hnm, hcm, h2c)

# its CRC16 fails at q
def HB.hh(%(HBP)s, +q: U32, +tq: {U32.to_nat(q) == Pk.lenn(BL.app(%(X5)s, [c0, c1])) : Nat}) -> {Gzh.hcrc_at(%(AZ)s, w, q) == (%(AZ)s, False{}) : %(PB)s}:
  Hm.HMB(d, hd, h2, z, hL, W, w, hw, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, rest, hzR, q, tq, W7.LT256(flg, hf), hs, hby, hb0, hb1, hbad)
''' % dict(HBP=HBP, RSG=RSG, X=X, P0=P0, D1=D1, X5=X5, AZ=AZ, PB=PB))

# the walk
WG = '{Gz.wk_hdr(Gzh.gz_body_at(%s, w, n), out, w, at, n, chk) == Gz.WbadData{} : Gz.Wk}' % AZ
WM = '{Gz.wk_magic(Gzh.magic_at(%s, w), out, w, at, n, chk) == Gz.WbadData{} : Gz.Wk}' % AZ
w('''# The walk (dm's pass)
# --------------------

def HBW.g(%(HBP)s, -out: Array<U32>, +at: U32, +chk: Bool, g: %(RSG)s) -> %(WG)s:
  match g:
    case (+q, r1):
      match r1:
        case (+eB, +tq):
          Equal.trans(Gz.Wk, Gz.wk_hdr(Gzh.gz_body_at(%(AZ)s, w, n), out, w, at, n, chk), Gz.wk_hdr((%(AZ)s, q), out, w, at, n, chk), Gz.WbadData{},
            Equal.cong(%(PR)s, Gz.Wk, r => Gz.wk_hdr(r, out, w, at, n, chk), Gzh.gz_body_at(%(AZ)s, w, n), (%(AZ)s, q), eB),
            Equal.cong(%(PB)s, Gz.Wk, r => Gz.wk_hcv(r, out, q, at, n, chk), Gzh.hcrc_at(%(AZ)s, w, q), (%(AZ)s, False{}), HB.hh(%(HBA)s, q, tq)))

# the walk at the bad member: its magic passes, then its CRC16 fails
def HBW(%(HBP)s, -out: Array<U32>, +at: U32, +chk: Bool) -> %(WM)s:
  Equal.trans(Gz.Wk, Gz.wk_magic(Gzh.magic_at(%(AZ)s, w), out, w, at, n, chk), Gz.wk_magic((%(AZ)s, True{}), out, w, at, n, chk), Gz.WbadData{},
    Equal.cong(%(PB)s, Gz.Wk, r => Gz.wk_magic(r, out, w, at, n, chk), Gzh.magic_at(%(AZ)s, w), (%(AZ)s, True{}), W7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, %(ZS)s, hzR, {==}, hf)),
    HBW.g(%(HBA)s, out, at, chk, HB.gb(%(HBA)s)))
''' % dict(HBP=HBP, HBA=HBA, RSG=RSG, WG=WG, WM=WM, AZ=AZ, PR=PR, PB=PB, ZS=ZS))

# decode_verified
VG = '{Gz.dv_hdr(Gzh.gz_body_at(%s, 0, n), n, isize) == Gz.GzBadData{} : Gz.Gv}' % AZ
HDMF = '+hdmF: {Gz.passed(Gz.dm(%s, n)) == False{} : Bool}' % AZ
RSG0 = at0(RSG).replace('(w + 3 : U32)), w, n)', '(0 + 3 : U32)), 0, n)').replace(X5, X5.replace('BL.app(W, ', 'BL.app([], '))
X50 = X5.replace('BL.app(W, ', 'BL.app([], ')
w('''# decode_verified, the bad member first
# -------------------------------------

def HBV.g(%(HBP0)s, +isize: U32, g: %(RSG0)s) -> %(VG)s:
  match g:
    case (+q, r1):
      match r1:
        case (+eB, +tq):
          Equal.trans(Gz.Gv, Gz.dv_hdr(Gzh.gz_body_at(%(AZ)s, 0, n), n, isize), Gz.dv_hdr((%(AZ)s, q), n, isize), Gz.GzBadData{},
            Equal.cong(%(PR)s, Gz.Gv, r => Gz.dv_hdr(r, n, isize), Gzh.gz_body_at(%(AZ)s, 0, n), (%(AZ)s, q), eB),
            Equal.cong(%(PB)s, Gz.Gv, r => Gz.dv_hcv(r, q, n, isize), Gzh.hcrc_at(%(AZ)s, 0, q), (%(AZ)s, False{}), HB.hh(%(HBA0c)s, q, tq)))

# ISIZE at most 2^30: the header's CRC16 fails; else dm
def HBV.s(b: Bool, %(HBP0)s, %(HDMF)s, +isize: U32) -> {Gz.passed(Gz.dv_sized(b, %(AZ)s, n, isize)) == False{} : Bool}:
  match b:
    case False{}:
      hdmF
    case True{}:
      Equal.cong(Gz.Gv, Bool, g => Gz.passed(g), Gz.dv_sized(True{}, %(AZ)s, n, isize), Gz.GzBadData{}, HBV.g(%(HBA0)s, isize, HB.gb(%(HBA0c)s)))

def HBV.r(r: %(PR)s, %(HBP0)s, %(HDMF)s, +he: {Wg.rA(r) == %(AZ)s : Array<U32>}) -> {Gz.passed(Gz.dv_size(r, n)) == False{} : Bool}:
  match r:
    case (a, +isize):
      Equal.trans(Bool, Gz.passed(Gz.dv_sized(U32.is_le(isize, 1073741824), a, n, isize)), Gz.passed(Gz.dv_sized(U32.is_le(isize, 1073741824), %(AZ)s, n, isize)), False{},
        Equal.cong(Array<U32>, Bool, x => Gz.passed(Gz.dv_sized(U32.is_le(isize, 1073741824), x, n, isize)), a, %(AZ)s, he),
        HBV.s(U32.is_le(isize, 1073741824), %(HBA0)s, hdmF, isize))

# decode_verified with the bad member at 0: its magic passes, ISIZE read
# (the array handed back: gzwg), then HBV.s
def HBV(%(HBP0)s, %(HDMF)s) -> {Gz.passed(Gz.decode_verified(%(AZ)s, n)) == False{} : Bool}:
  Equal.trans(Bool, Gz.passed(Gz.decode_verified(%(AZ)s, n)), Gz.passed(Gz.dv_magic((%(AZ)s, True{}), n)), False{},
    Equal.cong(%(PB)s, Bool, r => Gz.passed(Gz.dv_magic(r, n)), Gzh.magic_at(%(AZ)s, 0), (%(AZ)s, True{}), W7.MAG(d, hd, h2, z, hL, [], 0, {==}, 8, flg, %(ZS)s, hzR, {==}, hf)),
    Wh.QG(%(PR)s, Wg.rA, Words.le32_at(%(AZ)s, (n - 4 : U32)), %(AZ)s, r => Gz.passed(Gz.dv_size(r, n)), Wg.Q.le32(%(AZ)s, (n - 4 : U32)), v => hv => HBV.r(v, %(HBA0)s, hdmF, hv)))
''' % dict(HBP0=HBP0, HBA0=HBA0, HBA0c=HBA0c, RSG0=RSG0, VG=VG, HDMF=HDMF, AZ=AZ, PR=PR, PB=PB, ZS=ZS))

# MTIME matched; the bytes c0 c1 from t's
MBP = bad(HDRM, '+mtime: %s, +hm: {List.length(&2, U32, mtime) == 4n : Nat}' % L)
TAIL = '+hbad: {G.hcrc_ok(flg, %s, [c0, c1]) == False{} : Bool}, +rest: %s, +ht: {t == List.append(&2, U32, %s, %s) : %s}' % (HDRM, L, HDRM, C2R, L)


def mmatch(goal, call):
    def clash(lst):
        return 'Nt.clash.ft(%s, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, %s), 4n, hm))' % (goal, lst)
    return '''  match mtime:
    case Nil{}:
      %s
    case Con{+m0, +t1}:
      match t1:
        case Nil{}:
          %s
        case Con{+m1, +t2}:
          match t2:
            case Nil{}:
              %s
            case Con{+m2, +t3}:
              match t3:
                case Nil{}:
                  %s
                case Con{+m3, +t4}:
                  match t4:
                    case Nil{}:
                      %s
                    case Con{+x4, +t5}:
                      %s
''' % (clash('[]'), clash('[m0]'), clash('[m0, m1]'), clash('[m0, m1, m2]'), call, clash('Con{m0, Con{m1, Con{m2, Con{m3, Con{x4, t5}}}}}'))


AH = 'List.append(&2, U32, %s, %s)' % (HDR4, C2R)
HB01 = '''+hT = Equal.trans(Bool, Sp.is_bytes(%(AH)s), Sp.is_bytes(t), True{}, Equal.cong(%(L)s, Bool, l => Sp.is_bytes(l), %(AH)s, t, Equal.sym(%(L)s, t, %(AH)s, ht)), hbt)
  +hC = Gh4.IAR(%(HDR)s, %(C2R)s, hT)
  +hb0 = Arr.BP.and.l(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC)
  +hb1 = Arr.BP.and.l(U32.is_lt(c1, 256), Sp.is_bytes(rest), Arr.BP.and.r(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC))
  +eT = Equal.trans(%(L)s, t, %(AH)s, %(RZ)s, ht, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1], rest))''' % dict(AH=AH, L=L, HDR=HDR4, C2R=C2R, RZ=RZ)
HBAm = HBA.replace('hb0, hb1, hbad, rest, hzR', 'hb0, hb1, hbad, rest, Equal.trans(%s, z, BL.app(W, t), BL.app(W, %s), hz, Equal.cong(%s, %s, l => BL.app(W, l), t, %s, eT))' % (L, RZ, L, L, RZ))
WMt = WM.replace('magic_at(%s, w), out, w,' % AZ, 'magic_at(%s, wt), out, wt,' % AZ)
w('''# The bad member as SPEC.bend has it
# ----------------------------------

def HBW.i(%(BP)s, +t: %(L)s, +hbt: {Sp.is_bytes(t) == True{} : Bool}, %(B4)s, +hbad: {G.hcrc_ok(flg, %(HDR4)s, [c0, c1]) == False{} : Bool}, +rest: %(L)s, +ht: {t == List.append(&2, U32, %(HDR4)s, %(C2R)s) : %(L)s}, +W: %(L)s, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +hz: {z == BL.app(W, t) : %(L)s}, -out: Array<U32>, +at: U32, +chk: Bool) -> %(WM)s:
  %(HB01)s
  HBW(%(HBAm)s, out, at, chk)

# Exported: the walk at a BadHcrc member (t, after Wt) is WbadData
def HBW.m(%(BP)s, +t: %(L)s, +hbt: {Sp.is_bytes(t) == True{} : Bool}, %(MBP)s, %(TAIL)s, +Wt: %(L)s, +wt: U32, +hwt: {U32.to_nat(wt) == Pk.lenn(Wt) : Nat}, +hz: {z == BL.app(Wt, t) : %(L)s}, -out: Array<U32>, +at: U32, +chk: Bool) -> %(WMt)s:
%(m)s''' % dict(BP=BP, L=L, B4=bad(HDR4, '+m0: U32, +m1: U32, +m2: U32, +m3: U32'), HDR4=HDR4, C2R=C2R, WM=WM, HB01=HB01, HBAm=HBAm, MBP=MBP, TAIL=TAIL, WMt=WMt,
                 m=mmatch(WMt, 'HBW.i(%s, t, hbt, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, Wt, wt, hwt, hz, out, at, chk)' % BPA)))

HBAm0 = HBA0.replace('hb0, hb1, hbad, rest, hzR', 'hb0, hb1, hbad, rest, Equal.trans(%s, z, t, %s, hb, eT)' % (L, RZ))
GV = '{Gz.passed(Gz.decode_verified(%s, n)) == False{} : Bool}' % AZ
w('''def HBV.i(%(BP)s, %(HDMF)s, +t: %(L)s, +hb: {z == t : %(L)s}, +hbt: {Sp.is_bytes(t) == True{} : Bool}, %(B4)s, +hbad: {G.hcrc_ok(flg, %(HDR4)s, [c0, c1]) == False{} : Bool}, +rest: %(L)s, +ht: {t == List.append(&2, U32, %(HDR4)s, %(C2R)s) : %(L)s}) -> %(GV)s:
  %(HB01)s
  HBV(%(HBAm0)s, hdmF)

# Exported: decode_verified fails with a BadHcrc member at 0 (z == t), if
# dm fails
def HBV.m(%(BP)s, %(HDMF)s, +t: %(L)s, +hb: {z == t : %(L)s}, +hbt: {Sp.is_bytes(t) == True{} : Bool}, %(MBP)s, %(TAIL)s) -> %(GV)s:
%(m)s''' % dict(BP=BP, HDMF=HDMF, L=L, B4=bad(HDR4, '+m0: U32, +m1: U32, +m2: U32, +m3: U32'), HDR4=HDR4, C2R=C2R, GV=GV, HB01=HB01, HBAm0=HBAm0, MBP=MBP, TAIL=TAIL,
                 m=mmatch(GV, 'HBV.i(%s, hdmF, t, hb, hbt, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht)' % BPA)))

w('''# Exported: a BadHcrc member has bytes
def NEH(+t: %(L)s, %(MBP)s, +rest: %(L)s, +ht: {t == List.append(&2, U32, %(HDRM)s, %(C2R)s) : %(L)s}) -> {Nat.is_lt(0n, Pk.lenn(t)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(t)), Nat.is_lt(0n, Pk.lenn(List.append(&2, U32, %(HDRM)s, %(C2R)s))), True{}, Equal.cong(%(L)s, Bool, l => Nat.is_lt(0n, Pk.lenn(l)), t, List.append(&2, U32, %(HDRM)s, %(C2R)s), ht), {==})
''' % dict(L=L, MBP=MBP.replace(', +c0: U32, +c1: U32', ', +c0: U32, +c1: U32'), HDRM=HDRM, C2R=C2R))

sys.stdout.write('\n'.join(out))
