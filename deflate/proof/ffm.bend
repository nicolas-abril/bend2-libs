# Liveness (S6, source_ends; xgs 21): ffz's loop (FZW) with progress, by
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

def W7A(a: Nat, +b: Nat) -> {W7(Nat.add(a, b)) == Nat.add(W7(a), W7(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, Nat.add(766n, W7(Nat.add(j, b))), Nat.add(766n, Nat.add(W7(j), W7(b))), Nat.add(Nat.add(766n, W7(j)), W7(b)), Equal.cong(Nat, Nat, z => Nat.add(766n, z), W7(Nat.add(j, b)), Nat.add(W7(j), W7(b)), W7A(j, b)), Equal.sym(Nat, Nat.add(Nat.add(766n, W7(j)), W7(b)), Nat.add(766n, Nat.add(W7(j), W7(b))), Fv.aas(766n, W7(j), W7(b))))

# more bits: the bound only grows
def MONO(+KK: Nat, +ca: Nat, +c1: Nat, +h: {Nat.is_lt(KK, 1n+W7(ca)) == True{} : Bool}) -> {Nat.is_lt(KK, 1n+W7(Nat.add(ca, c1))) == True{} : Bool}:
  Nt.le.trans(KK, W7(ca), W7(Nat.add(ca, c1)), h, Nt.le.rwb(W7(ca), Nat.add(W7(ca), W7(c1)), W7(Nat.add(ca, c1)), Equal.sym(Nat, W7(Nat.add(ca, c1)), Nat.add(W7(ca), W7(c1)), W7A(ca, c1)), Nt.le.addr(W7(ca), W7(c1))))

# a symbol of k <= 766 bytes and c1 >= 1 bits
def STEP(+KK: Nat, +k: Nat, +ca: Nat, c1: Nat, +hK: {Nat.is_lt(KK, 1n+W7(ca)) == True{} : Bool}, +hk: {Nat.is_lt(k, 767n) == True{} : Bool}, +h1: {Nat.is_lt(0n, c1) == True{} : Bool}) -> {Nat.is_lt(Nat.add(KK, k), 1n+W7(Nat.add(ca, c1))) == True{} : Bool}:
  match c1:
    case 0n:
      Nt.clash.ft({Nat.is_lt(Nat.add(KK, k), 1n+W7(Nat.add(ca, 0n))) == True{} : Bool}, h1)
    case 1n+(+j):
      +h2 : {Nat.is_lt(Nat.add(KK, k), 1n+Nat.add(W7(ca), 766n)) == True{} : Bool} = Nt.add.le(KK, k, W7(ca), 766n, hK, hk)
      +h3 : {Nat.is_lt(Nat.add(W7(ca), 766n), 1n+Nat.add(W7(ca), Nat.add(766n, W7(j)))) == True{} : Bool} = Nt.add.le.r(W7(ca), 766n, Nat.add(766n, W7(j)), Nt.le.addr(766n, W7(j)))
      Nt.le.rwb(Nat.add(KK, k), Nat.add(W7(ca), Nat.add(766n, W7(j))), W7(Nat.add(ca, 1n+j)), Equal.sym(Nat, W7(Nat.add(ca, 1n+j)), Nat.add(W7(ca), W7(1n+j)), W7A(ca, 1n+j)), Nt.le.trans(Nat.add(KK, k), Nat.add(W7(ca), 766n), Nat.add(W7(ca), Nat.add(766n, W7(j))), h2, h3))

# room for one symbol less
def DOWN(+x: Nat, +p: Nat, +h: {Nat.is_lt(Nat.add(x, W7(1n+p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(x, W7(p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 : {Nat.is_lt(Nat.add(x, W7(p)), 1n+Nat.add(x, W7(1n+p))) == True{} : Bool} = Nt.add.le.r(x, W7(p), Nat.add(766n, W7(p)), Nt.le.addl(766n, W7(p)))
  Nt.le.lt(Nat.add(x, W7(p)), Nat.add(x, W7(1n+p)), Arr.C4.Nat.up(32n, 1n), h1, h)

# a symbol's k bytes fit: pos + k does not wrap, and leaves room for the rest
def NWb(+x: Nat, +k: Nat, +p: Nat, +hk: {Nat.is_lt(k, 767n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(x, W7(1n+p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(x, k), W7(p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 : {Nat.is_lt(Nat.add(k, W7(p)), 1n+Nat.add(766n, W7(p))) == True{} : Bool} = Nt.add.le(k, W7(p), 766n, W7(p), hk, Nt.le.refl(W7(p)))
  +h2 : {Nat.is_lt(Nat.add(x, Nat.add(k, W7(p))), 1n+Nat.add(x, Nat.add(766n, W7(p)))) == True{} : Bool} = Nt.add.le.r(x, Nat.add(k, W7(p)), Nat.add(766n, W7(p)), h1)
  +h3 : {Nat.is_lt(Nat.add(Nat.add(x, k), W7(p)), 1n+Nat.add(x, W7(1n+p))) == True{} : Bool} = Nt.le.rw(Nat.add(Nat.add(x, k), W7(p)), Nat.add(x, Nat.add(k, W7(p))), Nat.add(x, Nat.add(766n, W7(p))), Fv.aas(x, k, W7(p)), h2)
  Nt.le.lt(Nat.add(Nat.add(x, k), W7(p)), Nat.add(x, W7(1n+p)), Arr.C4.Nat.up(32n, 1n), h3, h)

def NWa(+pos: U32, +k: U32, +p: Nat, +hk: {Nat.is_lt(U32.to_nat(k), 767n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((pos + k : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(k)) : Nat}:
  +x = U32.to_nat(pos)
  +h1 = NWb(x, U32.to_nat(k), p, hk, h)
  Arr.BP.U.add(pos, k, Nt.le.lt(Nat.add(x, U32.to_nat(k)), Nat.add(Nat.add(x, U32.to_nat(k)), W7(p)), Arr.C4.Nat.up(32n, 1n), Nt.le.addr(Nat.add(x, U32.to_nat(k)), W7(p)), h1))

# the step's new pos: its value B0 + KK + k
def NPOS(+pos: U32, +k: U32, +pos2: U32, +B0: Nat, +KK: Nat, +p: Nat, +hp2: {pos2 == (pos + k : U32) : U32}, +hp: {U32.to_nat(pos) == Nat.add(B0, KK) : Nat}, +hk: {Nat.is_lt(U32.to_nat(k), 767n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(pos2) == Nat.add(B0, Nat.add(KK, U32.to_nat(k))) : Nat}:
  +tk = U32.to_nat(k)
  Equal.trans(Nat, U32.to_nat(pos2), U32.to_nat((pos + k : U32)), Nat.add(B0, Nat.add(KK, tk)), Equal.cong(U32, Nat, z => U32.to_nat(z), pos2, (pos + k : U32), hp2),
    Equal.trans(Nat, U32.to_nat((pos + k : U32)), Nat.add(U32.to_nat(pos), tk), Nat.add(B0, Nat.add(KK, tk)), NWa(pos, k, p, hk, h),
      Equal.trans(Nat, Nat.add(U32.to_nat(pos), tk), Nat.add(Nat.add(B0, KK), tk), Nat.add(B0, Nat.add(KK, tk)), Equal.cong(Nat, Nat, z => Nat.add(z, tk), U32.to_nat(pos), Nat.add(B0, KK), hp), Fv.aas(B0, KK, tk))))

# the step's new pos leaves room for the rest
def NROOM(+pos: U32, +k: U32, +pos2: U32, +p: Nat, +hp2: {pos2 == (pos + k : U32) : U32}, +hk: {Nat.is_lt(U32.to_nat(k), 767n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(pos2), W7(p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +e : {U32.to_nat(pos2) == Nat.add(U32.to_nat(pos), U32.to_nat(k)) : Nat} = Equal.trans(Nat, U32.to_nat(pos2), U32.to_nat((pos + k : U32)), Nat.add(U32.to_nat(pos), U32.to_nat(k)), Equal.cong(U32, Nat, z => U32.to_nat(z), pos2, (pos + k : U32), hp2), NWa(pos, k, p, hk, h))
  Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(pos2), W7(p)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(Nat.add(U32.to_nat(pos), U32.to_nat(k)), W7(p)), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, W7(p)), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(pos2), Nat.add(U32.to_nat(pos), U32.to_nat(k)), e), NWb(U32.to_nat(pos), U32.to_nat(k), p, hk, h))

# 48 a symbol (lvx: a code, its extra bits, a distance code and its extra bits)
def N48(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(48n, N48(j))

# a symbol of c1 <= 48 bits paid from its budget
def AD48(+ca: Nat, +c1: Nat, +X: Nat, +S: Nat, +hc1: {Nat.is_lt(c1, 49n) == True{} : Bool}, +hS: {Nat.is_lt(Nat.add(ca, Nat.add(48n, N48(X))), 1n+S) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(ca, c1), N48(X)), 1n+S) == True{} : Bool}:
  +h1 : {Nat.is_lt(Nat.add(ca, Nat.add(c1, N48(X))), 1n+Nat.add(ca, Nat.add(48n, N48(X)))) == True{} : Bool} = Nt.add.le(ca, Nat.add(c1, N48(X)), ca, Nat.add(48n, N48(X)), Nt.le.refl(ca), Nt.add.le(c1, N48(X), 48n, N48(X), hc1, Nt.le.refl(N48(X))))
  Nt.le.rw(Nat.add(Nat.add(ca, c1), N48(X)), Nat.add(ca, Nat.add(c1, N48(X))), S, Fv.aas(ca, c1, N48(X)), Nt.le.trans(Nat.add(ca, Nat.add(c1, N48(X))), Nat.add(ca, Nat.add(48n, N48(X))), S, h1, hS))

# a stop 2: no bits yet, the symbol still owed
def AD0(+ca: Nat, c1: Nat, +Y: Nat, +S: Nat, +hc1: {Nat.is_lt(c1, 1n) == True{} : Bool}, +hS: {Nat.is_lt(Nat.add(ca, Y), 1n+S) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(ca, c1), Y), 1n+S) == True{} : Bool}:
  match c1:
    case 0n:
      Nt.le.rw(Nat.add(Nat.add(ca, 0n), Y), Nat.add(ca, Y), S, Fv.aas(ca, 0n, Y), hS)
    case 1n+(+j):
      match j:
        case 0n:
          Nt.clash.ft({Nat.is_lt(Nat.add(Nat.add(ca, 1n+0n), Y), 1n+S) == True{} : Bool}, hc1)
        case 1n+(+i):
          Nt.clash.ft({Nat.is_lt(Nat.add(Nat.add(ca, 2n+i), Y), 1n+S) == True{} : Bool}, hc1)

# a stop 3: a length's <= 20 bits taken, its distance's <= 28 still owed
def AD3(+ca: Nat, +c1: Nat, +Y: Nat, +S: Nat, +hc1: {Nat.is_lt(c1, 21n) == True{} : Bool}, +hS: {Nat.is_lt(Nat.add(ca, Nat.add(48n, Y)), 1n+S) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(ca, c1), Nat.add(28n, Y)), 1n+S) == True{} : Bool}:
  +h0 : {Nat.is_lt(Nat.add(c1, Nat.add(28n, Y)), 1n+Nat.add(48n, Y)) == True{} : Bool} = Nt.add.le(c1, Nat.add(28n, Y), 20n, Nat.add(28n, Y), hc1, Nt.le.refl(Nat.add(28n, Y)))
  +h1 : {Nat.is_lt(Nat.add(ca, Nat.add(c1, Nat.add(28n, Y))), 1n+Nat.add(ca, Nat.add(48n, Y))) == True{} : Bool} = Nt.add.le(ca, Nat.add(c1, Nat.add(28n, Y)), ca, Nat.add(48n, Y), Nt.le.refl(ca), h0)
  Nt.le.rw(Nat.add(Nat.add(ca, c1), Nat.add(28n, Y)), Nat.add(ca, Nat.add(c1, Nat.add(28n, Y))), S, Fv.aas(ca, c1, Nat.add(28n, Y)), Nt.le.trans(Nat.add(ca, Nat.add(c1, Nat.add(28n, Y))), Nat.add(ca, Nat.add(48n, Y)), S, h1, hS))

# The loop's result
# -----------------
# ffz's ZW with progress from pos B0
type ZWP<-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -K: Nat, -S: Nat, -B0: Nat, -x: F.Fe> is Type:
  W0{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, Fz.N52(0n)), 1n+K) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(c, N48(0n)), 1n+S) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +KK: Nat, +hp: {U32.to_nat(pos) == Nat.add(B0, KK) : Nat}, +hK: {Nat.is_lt(KK, 1n+W7(c)) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(0n)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, len}, 0n} : F.Fe}}
  W1{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, Fz.N52(left)), 1n+K) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(c, N48(left)), 1n+S) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +KK: Nat, +hp: {U32.to_nat(pos) == Nat.add(B0, KK) : Nat}, +hK: {Nat.is_lt(KK, 1n+W7(c)) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(left)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 1, len}, left} : F.Fe}}
  W2{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, Fz.N52(left)), 1n+K) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(c, N48(1n+left)), 1n+S) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +KK: Nat, +hp: {U32.to_nat(pos) == Nat.add(B0, KK) : Nat}, +hK: {Nat.is_lt(KK, 1n+W7(c)) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+left)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 2, len}, left} : F.Fe}}
  W3{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, Fz.N52(left)), 1n+K) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(c, Nat.add(28n, N48(left))), 1n+S) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +KK: Nat, +hp: {U32.to_nat(pos) == Nat.add(B0, KK) : Nat}, +hK: {Nat.is_lt(KK, 1n+W7(c)) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+left)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 3, len}, left} : F.Fe}}

def ZWP.tr(-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -K: Nat, -S: Nat, -B0: Nat, -x: F.Fe, -y: F.Fe, +q: {x == y : F.Fe}, h: ZWP<d, rs, E, V, F1, F2, K, S, B0, y>) -> ZWP<d, rs, E, V, F1, F2, K, S, B0, x>:
  match h:
    case W0{+ip, +lo, +hi, +bc, out, +pos, +len, +V2, +c, +hc, +hs, +hL, +hw, +KK, +hp, +hK, +hW, he}:
      W0{ip, lo, hi, bc, out, pos, len, V2, c, hc, hs, hL, hw, KK, hp, hK, hW, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, len}, 0n}, q, he)}
    case W1{+ip, +lo, +hi, +bc, out, +pos, +len, +left, +V2, +c, +hc, +hs, +hL, +hw, +KK, +hp, +hK, +hW, he}:
      W1{ip, lo, hi, bc, out, pos, len, left, V2, c, hc, hs, hL, hw, KK, hp, hK, hW, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 1, len}, left}, q, he)}
    case W2{+ip, +lo, +hi, +bc, out, +pos, +len, +left, +V2, +c, +hc, +hs, +hL, +hw, +KK, +hp, +hK, +hW, he}:
      W2{ip, lo, hi, bc, out, pos, len, left, V2, c, hc, hs, hL, hw, KK, hp, hK, hW, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 2, len}, left}, q, he)}
    case W3{+ip, +lo, +hi, +bc, out, +pos, +len, +left, +V2, +c, +hc, +hs, +hL, +hw, +KK, +hp, +hK, +hW, +hln, he}:
      W3{ip, lo, hi, bc, out, pos, len, left, V2, c, hc, hs, hL, hw, KK, hp, hK, hW, hln, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 3, len}, left}, q, he)}

# the loop from a step's result z (ca bits taken, KK bytes put out before
# it, from pos), p fuel left
def FZRP(+p: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +K: Nat, +V0: List<&2, Bool>, +hR0: {Nat.is_lt(S.blen(V0), Nat.add(K, 180n)) == False{} : Bool}, +ca: Nat, +V: List<&2, Bool>, +hA: {Nat.add(ca, S.blen(V)) == S.blen(V0) : Nat}, +hK: {Nat.is_lt(Nat.add(ca, Nat.add(52n, Fz.N52(p))), 1n+K) == True{} : Bool}, +S: Nat, +hS: {Nat.is_lt(Nat.add(ca, Nat.add(48n, N48(p))), 1n+S) == True{} : Bool}, +B0: Nat, +pos: U32, +KK: Nat, +hp: {U32.to_nat(pos) == Nat.add(B0, KK) : Nat}, +hKK: {Nat.is_lt(KK, 1n+W7(ca)) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(1n+p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -y: F.Fz, z: Fp.ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, y>) -> ZWP<d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(p, y, mb)>:
  match p z:
    case 0n Fp.P0{+ip, +lo, +hi, +bc, out, +pos2, +V2, +c1, +hc1, +hL1, +hw1, +h1, +k, +hk, +hpk, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos2, 0, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos2, 0, 0}, he), W0{ip, lo, hi, bc, out, pos2, 0, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 49n, 53n, hc1, {==}), hK), AD48(ca, c1, 0n, S, hc1, hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, Nat.add(KK, U32.to_nat(k)), NPOS(pos, k, pos2, B0, KK, 0n, hpk, hp, hk, hW), STEP(KK, U32.to_nat(k), ca, c1, hKK, hk, h1), NROOM(pos, k, pos2, 0n, hpk, hk, hW), {==}})
    case 1n+(+q) Fp.P0{+ip, +lo, +hi, +bc, out, +pos2, +V2, +c1, +hc1, +hL1, +hw1, +h1, +k, +hk, +hpk, he}:
      +hB = Fz.ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 49n, 53n, hc1, {==}), hK)
      +hS2 = AD48(ca, c1, 1n+q, S, hc1, hS)
      +hL2 = Fz.ADL(ca, c1, V, V2, V0, hA, hL1)
      +hR2 = Ffs.GEs(Nat.add(ca, c1), S.blen(V2), S.blen(V0), K, 180n, hL2, hR0, Nt.le.trans(Nat.add(ca, c1), Nat.add(Nat.add(ca, c1), Fz.N52(1n+q)), K, Nt.le.addr(Nat.add(ca, c1), Fz.N52(1n+q)), hB))
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos2, 0, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos2, 0, 0}, he), FZRP(q, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, K, V0, hR0, Nat.add(ca, c1), V2, hL2, hB, S, hS2, B0, pos2, Nat.add(KK, U32.to_nat(k)), NPOS(pos, k, pos2, B0, KK, 1n+q, hpk, hp, hk, hW), STEP(KK, U32.to_nat(k), ca, c1, hKK, hk, h1), NROOM(pos, k, pos2, 1n+q, hpk, hk, hW), F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos2, mb), Fp.FZP(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, out, pos2, V2, hR2, hw1)))
    case 0n Fp.P1{+ip, +lo, +hi, +bc, out, +V2, +c1, +hc1, +hL1, +hw1, +h1, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, he), W1{ip, lo, hi, bc, out, pos, 0, 0n, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 16n, 53n, hc1, {==}), hK), AD48(ca, c1, 0n, S, Nt.lt.le2(c1, 16n, 49n, hc1, {==}), hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), DOWN(U32.to_nat(pos), 0n, hW), {==}})
    case 1n+(+q) Fp.P1{+ip, +lo, +hi, +bc, out, +V2, +c1, +hc1, +hL1, +hw1, +h1, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, he), W1{ip, lo, hi, bc, out, pos, 0, 1n+q, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 16n, 53n, hc1, {==}), hK), AD48(ca, c1, 1n+q, S, Nt.lt.le2(c1, 16n, 49n, hc1, {==}), hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), DOWN(U32.to_nat(pos), 1n+q, hW), {==}})
    case 0n Fp.P2{+ip, +lo, +hi, +bc, out, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, he), W2{ip, lo, hi, bc, out, pos, 0, 0n, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 1n, 53n, hc1, {==}), hK), AD0(ca, c1, N48(1n+0n), S, hc1, hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), hW, {==}})
    case 1n+(+q) Fp.P2{+ip, +lo, +hi, +bc, out, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, he), W2{ip, lo, hi, bc, out, pos, 0, 1n+q, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 1n, 53n, hc1, {==}), hK), AD0(ca, c1, N48(1n+1n+q), S, hc1, hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), hW, {==}})
    case 0n Fp.P3{+ip, +lo, +hi, +bc, out, +len, +V2, +c1, +hc1, +hL1, +hw1, +h1, +hln, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, he), W3{ip, lo, hi, bc, out, pos, len, 0n, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 21n, 53n, hc1, {==}), hK), AD3(ca, c1, N48(0n), S, hc1, hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), hW, hln, {==}})
    case 1n+(+q) Fp.P3{+ip, +lo, +hi, +bc, out, +len, +V2, +c1, +hc1, +hL1, +hw1, +h1, +hln, he}:
      ZWP.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, S, B0, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, he), W3{ip, lo, hi, bc, out, pos, len, 1n+q, V2, Nat.add(ca, c1), Fz.ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 21n, 53n, hc1, {==}), hK), AD3(ca, c1, N48(1n+q), S, hc1, hS), Fz.ADL(ca, c1, V, V2, V0, hA, hL1), hw1, KK, hp, MONO(KK, ca, c1, hKK), hW, hln, {==}})

# no bytes yet
def HP0(+pos: U32) -> {U32.to_nat(pos) == Nat.add(U32.to_nat(pos), 0n) : Nat}:
  Equal.sym(Nat, Nat.add(U32.to_nat(pos), 0n), U32.to_nat(pos), Arr.C4.Nat.add_zero(U32.to_nat(pos)))

# Exported: ffz's FZW with progress: the loop with p fuel from a stop-0
# state at pos (no wrap: pos + 766 p < 2^32), |V| >= 52 p + 180
def FZWP(+p: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), Nat.add(Fz.N52(p), 180n)) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), +hW: {Nat.is_lt(Nat.add(U32.to_nat(pos), W7(p)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> ZWP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Fz.N52(p), N48(p), U32.to_nat(pos), F.fz_loop(p, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 0, len}, mb)>:
  match p:
    case 0n:
      W0{ip, lo, hi, bc, out, pos, len, V, 0n, {==}, {==}, {==}, hw, 0n, HP0(pos), {==}, hW, {==}}
    case 1n+(+q):
      +h180 = V6.GE.tr(S.blen(V), Nat.add(Fz.N52(1n+q), 180n), 180n, hR, Nt.le.nlt(180n, Nat.add(Fz.N52(1n+q), 180n), Nt.le.addl(Fz.N52(1n+q), 180n)))
      FZRP(q, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, Fz.N52(1n+q), V, hR, 0n, V, {==}, Nt.le.refl(Fz.N52(1n+q)), N48(1n+q), Nt.le.refl(N48(1n+q)), U32.to_nat(pos), pos, 0n, HP0(pos), {==}, hW, F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Fp.FZP(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, out, pos, V, h180, hw))
