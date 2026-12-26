# python3 gen_ffm.py > ffm.bend
# Liveness (S6, source_ends; xgs 21): ffz's loop (FZW) with progress, from
# ffp's FZP: the bytes put out (pos's value less B0, the loop's first pos)
# are at most 766 per bit taken, and pos stays below 2^32 with 766 more
# per symbol to go.
SUB = {
  "@CY@": "Fc.cy(d, rs, E)",
  "@A@": "Arr.AR.toArr(Pk.packr(d, rs))",
  "@F1@": "Fs.FA(Lt1, l1, nU1, False{})",
  "@F2@": "Fs.FA(Lt2, l2, nU2, True{})",
  "@G@": "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32",
  "@GA@": "d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb",
  "@LB@": "List<&2, Bool>",
  "@U@": "Arr.C4.Nat.up(32n, 1n)",
}
def R(s):
    for k, v in SUB.items():
        s = s.replace(k, v)
    return s
def WF(ip, lo, hi, bc, V): return R(f"Fv.WF(@CY@, E, {ip}, {lo}, {hi}, {bc}, {V})")
def FZ(ip, lo, hi, bc, out, pos, s, ln): return R(f"F.Fz{{@A@, {ip}, {lo}, {hi}, {bc}, @F1@, @F2@, {out}, {pos}, {s}, {ln}}}")
def isT(x): return "{" + x + " == True{} : Bool}"
def isF(x): return "{" + x + " == False{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"
def BL(x): return f"S.blen({x})"
o = []
P = lambda s: o.append(R(s))

def PROG(pos, KK, c, LL):
    return (f"+KK: Nat, +hp: {eq(f'U32.to_nat({pos})', f'Nat.add(B0, {KK})', 'Nat')}, +hK: {isT(f'Nat.is_lt({KK}, 1n+W7({c}))')}, +hW: {isT(f'Nat.is_lt(Nat.add(U32.to_nat({pos}), W7({LL})), @U@)')}")
WP_ = "-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: @LB@, -F1: Array<U32>, -F2: Array<U32>, -K: Nat, -S: Nat, -B0: Nat"
LLs = {"W0": "0n", "W1": "left", "W2": "1n+left", "W3": "1n+left"}
# the 48-bit budget still owed: a stop 2 owes its whole symbol, a stop 3 its distance (<= 28)
SB = {"W0": lambda lv: f"N48({lv})", "W1": lambda lv: f"N48({lv})", "W2": lambda lv: f"N48(1n+{lv})", "W3": lambda lv: f"Nat.add(28n, N48({lv}))"}
def WC(name, s, left):
    lf = "+left: Nat, " if left else ""
    lv = "left" if left else "0n"
    hln = (", +hln: " + isT("Nat.is_lt(U32.to_nat(len), 767n)")) if name == "W3" else ""
    return (f"  {name}{{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, {lf}+V2: @LB@, +c: Nat, +hc: {isT(f'Nat.is_lt(Nat.add(c, Fz.N52({lv})), 1n+K)')}, +hs: {isT(f'Nat.is_lt(Nat.add(c, {SB[name](lv)}), 1n+S)')}, +hL: {eq(f'Nat.add(c, {BL('V2')})', BL('V'), 'Nat')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V2')}, {PROG('pos', 'KK', 'c', LLs[name])}{hln}, "
            f"he: {eq('x', 'F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, ' + s + ', len}, ' + lv + '}', 'F.Fe')}}}\n")
P('''# Liveness (S6, source_ends; xgs 21): ffz's loop (FZW) with progress, by
# ffp's FZP. From pos B0 on, the loop puts out KK bytes, KK <= 766 c for
# the c bits it takes; pos stays below 2^32 with room for 766 bytes per
# symbol still to come (left, and one more after a stop 2 or 3: the slow
# step's). S: the 48-bit budget (xgs 22, lvx): c plus 48 per symbol still
# owed (a stop 2 its whole symbol, a stop 3 its distance's 28) stays <= S.
# python3 gen_ffm.py > ffm.bend
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./ffs.bend as Ffs
import ./ffz.bend as Fz
import ./ffp.bend as Fp
import ./sv6.bend as V6
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F

# Numbers
# -------
# 766 a step
def W7(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(766n, W7(j))

def W7A(a: Nat, +b: Nat) -> ''' + eq("W7(Nat.add(a, b))", "Nat.add(W7(a), W7(b))", "Nat") + ''':
  match a:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, Nat.add(766n, W7(Nat.add(j, b))), Nat.add(766n, Nat.add(W7(j), W7(b))), Nat.add(Nat.add(766n, W7(j)), W7(b)), Equal.cong(Nat, Nat, z => Nat.add(766n, z), W7(Nat.add(j, b)), Nat.add(W7(j), W7(b)), W7A(j, b)), Equal.sym(Nat, Nat.add(Nat.add(766n, W7(j)), W7(b)), Nat.add(766n, Nat.add(W7(j), W7(b))), Fv.aas(766n, W7(j), W7(b))))

# more bits: the bound only grows
def MONO(+KK: Nat, +ca: Nat, +c1: Nat, +h: ''' + isT("Nat.is_lt(KK, 1n+W7(ca))") + ''') -> ''' + isT("Nat.is_lt(KK, 1n+W7(Nat.add(ca, c1)))") + ''':
  Nt.le.trans(KK, W7(ca), W7(Nat.add(ca, c1)), h, Nt.le.rwb(W7(ca), Nat.add(W7(ca), W7(c1)), W7(Nat.add(ca, c1)), Equal.sym(Nat, W7(Nat.add(ca, c1)), Nat.add(W7(ca), W7(c1)), W7A(ca, c1)), Nt.le.addr(W7(ca), W7(c1))))

# a symbol of k <= 766 bytes and c1 >= 1 bits
def STEP(+KK: Nat, +k: Nat, +ca: Nat, c1: Nat, +hK: ''' + isT("Nat.is_lt(KK, 1n+W7(ca))") + ''', +hk: ''' + isT("Nat.is_lt(k, 767n)") + ''', +h1: ''' + isT("Nat.is_lt(0n, c1)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(KK, k), 1n+W7(Nat.add(ca, c1)))") + ''':
  match c1:
    case 0n:
      Nt.clash.ft(''' + isT("Nat.is_lt(Nat.add(KK, k), 1n+W7(Nat.add(ca, 0n)))") + ''', h1)
    case 1n+(+j):
      +h2 : ''' + isT("Nat.is_lt(Nat.add(KK, k), 1n+Nat.add(W7(ca), 766n))") + ''' = Nt.add.le(KK, k, W7(ca), 766n, hK, hk)
      +h3 : ''' + isT("Nat.is_lt(Nat.add(W7(ca), 766n), 1n+Nat.add(W7(ca), Nat.add(766n, W7(j))))") + ''' = Nt.add.le.r(W7(ca), 766n, Nat.add(766n, W7(j)), Nt.le.addr(766n, W7(j)))
      Nt.le.rwb(Nat.add(KK, k), Nat.add(W7(ca), Nat.add(766n, W7(j))), W7(Nat.add(ca, 1n+j)), Equal.sym(Nat, W7(Nat.add(ca, 1n+j)), Nat.add(W7(ca), W7(1n+j)), W7A(ca, 1n+j)), Nt.le.trans(Nat.add(KK, k), Nat.add(W7(ca), 766n), Nat.add(W7(ca), Nat.add(766n, W7(j))), h2, h3))

# room for one symbol less
def DOWN(+x: Nat, +p: Nat, +h: ''' + isT("Nat.is_lt(Nat.add(x, W7(1n+p)), @U@)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(x, W7(p)), @U@)") + ''':
  +h1 : ''' + isT("Nat.is_lt(Nat.add(x, W7(p)), 1n+Nat.add(x, W7(1n+p)))") + ''' = Nt.add.le.r(x, W7(p), Nat.add(766n, W7(p)), Nt.le.addl(766n, W7(p)))
  Nt.le.lt(Nat.add(x, W7(p)), Nat.add(x, W7(1n+p)), @U@, h1, h)

# a symbol's k bytes fit: pos + k does not wrap, and leaves room for the rest
def NWb(+x: Nat, +k: Nat, +p: Nat, +hk: ''' + isT("Nat.is_lt(k, 767n)") + ''', +h: ''' + isT("Nat.is_lt(Nat.add(x, W7(1n+p)), @U@)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(Nat.add(x, k), W7(p)), @U@)") + ''':
  +h1 : ''' + isT("Nat.is_lt(Nat.add(k, W7(p)), 1n+Nat.add(766n, W7(p)))") + ''' = Nt.add.le(k, W7(p), 766n, W7(p), hk, Nt.le.refl(W7(p)))
  +h2 : ''' + isT("Nat.is_lt(Nat.add(x, Nat.add(k, W7(p))), 1n+Nat.add(x, Nat.add(766n, W7(p))))") + ''' = Nt.add.le.r(x, Nat.add(k, W7(p)), Nat.add(766n, W7(p)), h1)
  +h3 : ''' + isT("Nat.is_lt(Nat.add(Nat.add(x, k), W7(p)), 1n+Nat.add(x, W7(1n+p)))") + ''' = Nt.le.rw(Nat.add(Nat.add(x, k), W7(p)), Nat.add(x, Nat.add(k, W7(p))), Nat.add(x, Nat.add(766n, W7(p))), Fv.aas(x, k, W7(p)), h2)
  Nt.le.lt(Nat.add(Nat.add(x, k), W7(p)), Nat.add(x, W7(1n+p)), @U@, h3, h)

def NWa(+pos: U32, +k: U32, +p: Nat, +hk: ''' + isT("Nat.is_lt(U32.to_nat(k), 767n)") + ''', +h: ''' + isT("Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), @U@)") + ''') -> ''' + eq("U32.to_nat((pos + k : U32))", "Nat.add(U32.to_nat(pos), U32.to_nat(k))", "Nat") + ''':
  +x = U32.to_nat(pos)
  +h1 = NWb(x, U32.to_nat(k), p, hk, h)
  Arr.BP.U.add(pos, k, Nt.le.lt(Nat.add(x, U32.to_nat(k)), Nat.add(Nat.add(x, U32.to_nat(k)), W7(p)), @U@, Nt.le.addr(Nat.add(x, U32.to_nat(k)), W7(p)), h1))

# the step's new pos: its value B0 + KK + k
def NPOS(+pos: U32, +k: U32, +pos2: U32, +B0: Nat, +KK: Nat, +p: Nat, +hp2: ''' + eq("pos2", "(pos + k : U32)", "U32") + ''', +hp: ''' + eq("U32.to_nat(pos)", "Nat.add(B0, KK)", "Nat") + ''', +hk: ''' + isT("Nat.is_lt(U32.to_nat(k), 767n)") + ''', +h: ''' + isT("Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), @U@)") + ''') -> ''' + eq("U32.to_nat(pos2)", "Nat.add(B0, Nat.add(KK, U32.to_nat(k)))", "Nat") + ''':
  +tk = U32.to_nat(k)
  Equal.trans(Nat, U32.to_nat(pos2), U32.to_nat((pos + k : U32)), Nat.add(B0, Nat.add(KK, tk)), Equal.cong(U32, Nat, z => U32.to_nat(z), pos2, (pos + k : U32), hp2),
    Equal.trans(Nat, U32.to_nat((pos + k : U32)), Nat.add(U32.to_nat(pos), tk), Nat.add(B0, Nat.add(KK, tk)), NWa(pos, k, p, hk, h),
      Equal.trans(Nat, Nat.add(U32.to_nat(pos), tk), Nat.add(Nat.add(B0, KK), tk), Nat.add(B0, Nat.add(KK, tk)), Equal.cong(Nat, Nat, z => Nat.add(z, tk), U32.to_nat(pos), Nat.add(B0, KK), hp), Fv.aas(B0, KK, tk))))

# the step's new pos leaves room for the rest
def NROOM(+pos: U32, +k: U32, +pos2: U32, +p: Nat, +hp2: ''' + eq("pos2", "(pos + k : U32)", "U32") + ''', +hk: ''' + isT("Nat.is_lt(U32.to_nat(k), 767n)") + ''', +h: ''' + isT("Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), @U@)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(U32.to_nat(pos2), W7(p)), @U@)") + ''':
  +e : ''' + eq("U32.to_nat(pos2)", "Nat.add(U32.to_nat(pos), U32.to_nat(k))", "Nat") + ''' = Equal.trans(Nat, U32.to_nat(pos2), U32.to_nat((pos + k : U32)), Nat.add(U32.to_nat(pos), U32.to_nat(k)), Equal.cong(U32, Nat, z => U32.to_nat(z), pos2, (pos + k : U32), hp2), NWa(pos, k, p, hk, h))
  Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(pos2), W7(p)), @U@), Nat.is_lt(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(k)), W7(p)), @U@), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, W7(p)), @U@), U32.to_nat(pos2), Nat.add(U32.to_nat(pos), U32.to_nat(k)), e), NWb(U32.to_nat(pos), U32.to_nat(k), p, hk, h))

# 48 a symbol (lvx: a code, its extra bits, a distance code and its extra bits)
def N48(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(48n, N48(j))

# a symbol of c1 <= 48 bits paid from its budget
def AD48(+ca: Nat, +c1: Nat, +X: Nat, +S: Nat, +hc1: ''' + isT("Nat.is_lt(c1, 49n)") + ''', +hS: ''' + isT("Nat.is_lt(Nat.add(ca, Nat.add(48n, N48(X))), 1n+S)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(Nat.add(ca, c1), N48(X)), 1n+S)") + ''':
  +h1 : ''' + isT("Nat.is_lt(Nat.add(ca, Nat.add(c1, N48(X))), 1n+Nat.add(ca, Nat.add(48n, N48(X))))") + ''' = Nt.add.le(ca, Nat.add(c1, N48(X)), ca, Nat.add(48n, N48(X)), Nt.le.refl(ca), Nt.add.le(c1, N48(X), 48n, N48(X), hc1, Nt.le.refl(N48(X))))
  Nt.le.rw(Nat.add(Nat.add(ca, c1), N48(X)), Nat.add(ca, Nat.add(c1, N48(X))), S, Fv.aas(ca, c1, N48(X)), Nt.le.trans(Nat.add(ca, Nat.add(c1, N48(X))), Nat.add(ca, Nat.add(48n, N48(X))), S, h1, hS))

# a stop 2: no bits yet, the symbol still owed
def AD0(+ca: Nat, c1: Nat, +Y: Nat, +S: Nat, +hc1: ''' + isT("Nat.is_lt(c1, 1n)") + ''', +hS: ''' + isT("Nat.is_lt(Nat.add(ca, Y), 1n+S)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(Nat.add(ca, c1), Y), 1n+S)") + ''':
  match c1:
    case 0n:
      Nt.le.rw(Nat.add(Nat.add(ca, 0n), Y), Nat.add(ca, Y), S, Fv.aas(ca, 0n, Y), hS)
    case 1n+(+j):
      match j:
        case 0n:
          Nt.clash.ft(''' + isT("Nat.is_lt(Nat.add(Nat.add(ca, 1n+0n), Y), 1n+S)") + ''', hc1)
        case 1n+(+i):
          Nt.clash.ft(''' + isT("Nat.is_lt(Nat.add(Nat.add(ca, 2n+i), Y), 1n+S)") + ''', hc1)

# a stop 3: a length's <= 20 bits taken, its distance's <= 28 still owed
def AD3(+ca: Nat, +c1: Nat, +Y: Nat, +S: Nat, +hc1: ''' + isT("Nat.is_lt(c1, 21n)") + ''', +hS: ''' + isT("Nat.is_lt(Nat.add(ca, Nat.add(48n, Y)), 1n+S)") + ''') -> ''' + isT("Nat.is_lt(Nat.add(Nat.add(ca, c1), Nat.add(28n, Y)), 1n+S)") + ''':
  +h0 : ''' + isT("Nat.is_lt(Nat.add(c1, Nat.add(28n, Y)), 1n+Nat.add(48n, Y))") + ''' = Nt.add.le(c1, Nat.add(28n, Y), 20n, Nat.add(28n, Y), hc1, Nt.le.refl(Nat.add(28n, Y)))
  +h1 : ''' + isT("Nat.is_lt(Nat.add(ca, Nat.add(c1, Nat.add(28n, Y))), 1n+Nat.add(ca, Nat.add(48n, Y)))") + ''' = Nt.add.le(ca, Nat.add(c1, Nat.add(28n, Y)), ca, Nat.add(48n, Y), Nt.le.refl(ca), h0)
  Nt.le.rw(Nat.add(Nat.add(ca, c1), Nat.add(28n, Y)), Nat.add(ca, Nat.add(c1, Nat.add(28n, Y))), S, Fv.aas(ca, c1, Nat.add(28n, Y)), Nt.le.trans(Nat.add(ca, Nat.add(c1, Nat.add(28n, Y))), Nat.add(ca, Nat.add(48n, Y)), S, h1, hS))

# The loop's result
# -----------------
# ffz's ZW with progress from pos B0
type ZWP<''' + WP_ + ''', -x: F.Fe> is Type:
''' + WC("W0", "0", False) + WC("W1", "1", True) + WC("W2", "2", True) + WC("W3", "3", True) + '''
def ZWP.tr(''' + WP_ + ''', -x: F.Fe, -y: F.Fe, +q: ''' + eq('x', 'y', 'F.Fe') + ''', h: ZWP<d, rs, E, V, F1, F2, K, S, B0, y>) -> ZWP<d, rs, E, V, F1, F2, K, S, B0, x>:
  match h:
''')
for name, s, left in (("W0", "0", False), ("W1", "1", True), ("W2", "2", True), ("W3", "3", True)):
    lf = "+left, " if left else ""
    la = "left, " if left else ""
    lv = "left" if left else "0n"
    hb = ", +hln" if name == "W3" else ""
    ha = ", hln" if name == "W3" else ""
    tgt = "F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, " + s + ", len}, " + lv + "}"
    P(f"    case {name}{{+ip, +lo, +hi, +bc, out, +pos, +len, {lf}+V2, +c, +hc, +hs, +hL, +hw, +KK, +hp, +hK, +hW{hb}, he}}:\n      {name}{{ip, lo, hi, bc, out, pos, len, {la}V2, c, hc, hs, hL, hw, KK, hp, hK, hW{ha}, Equal.trans(F.Fe, x, y, {tgt}, q, he)}}\n")

ZT = "Fp.ZP<d, rs, E, V, @F1@, @F2@, pos, y>"
INV = f"+B0: Nat, +pos: U32, +KK: Nat, +hp: {eq('U32.to_nat(pos)', 'Nat.add(B0, KK)', 'Nat')}, +hKK: {isT('Nat.is_lt(KK, 1n+W7(ca))')}, +hW: {isT('Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), @U@)')}"
P(f"""
# the loop from a step's result z (ca bits taken, KK bytes put out before
# it, from pos), p fuel left
def FZRP(+p: Nat, @G@, +K: Nat, +V0: @LB@, +hR0: {isF('Nat.is_lt(S.blen(V0), Nat.add(K, 180n))')}, +ca: Nat, +V: @LB@, +hA: {eq('Nat.add(ca, S.blen(V))', 'S.blen(V0)', 'Nat')}, +hK: {isT('Nat.is_lt(Nat.add(ca, Nat.add(52n, Fz.N52(p))), 1n+K)')}, +S: Nat, +hS: {isT('Nat.is_lt(Nat.add(ca, Nat.add(48n, N48(p))), 1n+S)')}, {INV}, -y: F.Fz, z: {ZT}) -> ZWP<d, rs, E, V0, @F1@, @F2@, K, S, B0, F.fz_loop(p, y, mb)>:
  match p z:
    case 0n Fp.P0{{+ip, +lo, +hi, +bc, out, +pos2, +V2, +c1, +hc1, +hL1, +hw1, +h1, +k, +hk, +hpk, he}}:
      ZWP.tr(d, rs, E, V0, @F1@, @F2@, K, S, B0, F.fz_loop(0n, y, mb), F.fz_loop(0n, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos2', '0', '0')}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos2', '0', '0')}, he), W0{{ip, lo, hi, bc, out, pos2, 0, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 49n, 53n, hc1, {{==}}), hK), AD48(ca, c1, 0n, S, hc1, hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, Nat.add(KK, U32.to_nat(k)), NPOS(pos, k, pos2, B0, KK, 0n, hpk, hp, hk, hW), STEP(KK, U32.to_nat(k), ca, c1, hKK, hk, h1), NROOM(pos, k, pos2, 0n, hpk, hk, hW), {{==}}}})
    case 1n+(+q) Fp.P0{{+ip, +lo, +hi, +bc, out, +pos2, +V2, +c1, +hc1, +hL1, +hw1, +h1, +k, +hk, +hpk, he}}:
      +hB = Fz.ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 49n, 53n, hc1, {{==}}), hK)
      +hS2 = AD48(ca, c1, 1n+q, S, hc1, hS)
      +hL2 = Fz.ADL(ca, c1, V, V2, V0, hA, hL1)
      +hR2 = Ffs.GEs(Nat.add(ca, c1), S.blen(V2), S.blen(V0), K, 180n, hL2, hR0, Nt.le.trans(Nat.add(ca, c1), Nat.add(Nat.add(ca, c1), Fz.N52(1n+q)), K, Nt.le.addr(Nat.add(ca, c1), Fz.N52(1n+q)), hB))
      ZWP.tr(d, rs, E, V0, @F1@, @F2@, K, S, B0, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos2', '0', '0')}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos2', '0', '0')}, he), FZRP(q, @GA@, K, V0, hR0, Nat.add(ca, c1), V2, hL2, hB, S, hS2, B0, pos2, Nat.add(KK, U32.to_nat(k)), NPOS(pos, k, pos2, B0, KK, 1n+q, hpk, hp, hk, hW), STEP(KK, U32.to_nat(k), ca, c1, hKK, hk, h1), NROOM(pos, k, pos2, 1n+q, hpk, hk, hW), F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos2, mb), Fp.FZP(@GA@, ip, lo, hi, bc, out, pos2, V2, hR2, hw1)))
""")
for name, s, ln, W, cb in (("P1", "1", "0", "W1", "16n"), ("P2", "2", "0", "W2", "1n"), ("P3", "3", "len", "W3", "21n")):
    lnf = "+len, " if ln == "len" else ""
    extra = {"P1": "+h1, ", "P2": "", "P3": "+h1, +hln, "}[name]
    for pc, pv in (("0n", "0n"), ("1n+(+q)", "1n+q")):
        st = FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', s, ln)
        hw = "DOWN(U32.to_nat(pos), " + pv + ", hW)" if name == "P1" else "hW"
        hl = ", hln" if name == "P3" else ""
        hs = {"P1": f"AD48(ca, c1, {pv}, S, Nt.lt.le2(c1, 16n, 49n, hc1, {{{{==}}}}), hS)", "P2": f"AD0(ca, c1, N48(1n+{pv}), S, hc1, hS)", "P3": f"AD3(ca, c1, N48({pv}), S, hc1, hS)"}[name]
        P(f"""    case {pc} Fp.{name}{{{{+ip, +lo, +hi, +bc, out, {lnf}+V2, +c1, +hc1, +hL1, +hw1, {extra}he}}}}:
      ZWP.tr(d, rs, E, V0, @F1@, @F2@, K, S, B0, F.fz_loop({pv}, y, mb), F.fz_loop({pv}, {st}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop({pv}, w, mb), y, {st}, he), {W}{{{{ip, lo, hi, bc, out, pos, {ln}, {pv}, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, {pv}, K, Nt.lt.le2(c1, {cb}, 53n, hc1, {{{{==}}}}), hK), {hs}, Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), {hw}{hl}, {{{{==}}}}}}}})
""".replace("{{", "{").replace("}}", "}"))
P(f"""
# no bytes yet
def HP0(+pos: U32) -> {eq('U32.to_nat(pos)', 'Nat.add(U32.to_nat(pos), 0n)', 'Nat')}:
  Equal.sym(Nat, Nat.add(U32.to_nat(pos), 0n), U32.to_nat(pos), Arr.C4.Nat.add_zero(U32.to_nat(pos)))

# Exported: ffz's FZW with progress: the loop with p fuel from a stop-0
# state at pos (no wrap: pos + 766 p < 2^32), |V| >= 52 p + 180
def FZWP(+p: Nat, @G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), Nat.add(Fz.N52(p), 180n))')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, +hW: {isT('Nat.is_lt(Nat.add(U32.to_nat(pos), W7(p)), @U@)')}) -> ZWP<d, rs, E, V, @F1@, @F2@, Fz.N52(p), N48(p), U32.to_nat(pos), F.fz_loop(p, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', '0', 'len')}, mb)>:
  match p:
    case 0n:
      W0{{ip, lo, hi, bc, out, pos, len, V, 0n, {{==}}, {{==}}, {{==}}, hw, 0n, HP0(pos), {{==}}, hW, {{==}}}}
    case 1n+(+q):
      +h180 = V6.GE.tr(S.blen(V), Nat.add(Fz.N52(1n+q), 180n), 180n, hR, Nt.le.nlt(180n, Nat.add(Fz.N52(1n+q), 180n), Nt.le.addl(Fz.N52(1n+q), 180n)))
      FZRP(q, @GA@, Fz.N52(1n+q), V, hR, 0n, V, {{==}}, Nt.le.refl(Fz.N52(1n+q)), N48(1n+q), Nt.le.refl(N48(1n+q)), U32.to_nat(pos), pos, 0n, HP0(pos), {{==}}, hW, F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb), Fp.FZP(@GA@, ip, lo, hi, bc, out, pos, V, h180, hw))
""")
out_ = "".join(o).rstrip("\n")
print(out_)
