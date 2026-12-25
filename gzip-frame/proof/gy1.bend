# CPY: Gz.copy (byte head, word middle, byte tail) is the byte-by-byte copy
# put_bytes(get_bytes ...), for any source and destination trees and any
# i, j, k. Both sides are brought to one tree function pbt(L(..)).
import Base
import ./gy0.bend as Y0
import ../gzip.bend as Gz
import ../drive.bend as Dr
import ../../byte-words/words.bend as Words
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/bits.bend as Bits

# Word arithmetic
# ---------------

def wad0(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +r}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, r, Word.zero(p), False{}, False{}), r, wad0(p, r))
    case 1n+(+p) WCon{True{}, +r}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{True{}, v}, Word.adc(p, r, Word.zero(p), False{}, False{}), r, wad0(p, r))

# a carry in is one increment
def wc1(n: Nat, a: Word(n), b: Word(n)) -> {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +at} WCon{False{}, +bt}:
      {==}
    case 1n+(+p) WCon{False{}, +at} WCon{True{}, +bt}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wc1(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{False{}, +bt}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wc1(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{True{}, +bt}:
      {==}

# a + inc(b) == inc(a + b), any carry in
def wci(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Word.adc(n, a, Word.inc(n, b), False{}, c) == Word.inc(n, Word.adc(n, a, b, False{}, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} cc:
      {==}
    case 1n+(+p) WCon{False{}, +at} WCon{False{}, +bt} False{}:
      {==}
    case 1n+(+p) WCon{False{}, +at} WCon{False{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wc1(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{False{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wc1(p, at, bt))
    case 1n+(+p) WCon{True{}, +at} WCon{False{}, +bt} True{}:
      {==}
    case 1n+(+p) WCon{False{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wci(p, at, bt, False{}))
    case 1n+(+p) WCon{False{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{True{}, v}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.adc(p, at, bt, False{}, True{}),
        Equal.trans(Word(p), Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), Word.adc(p, at, bt, False{}, True{}), wci(p, at, bt, False{}), Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wc1(p, at, bt))))
    case 1n+(+p) WCon{True{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{True{}, v}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.adc(p, at, bt, False{}, True{}),
        Equal.trans(Word(p), Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), Word.adc(p, at, bt, False{}, True{}), wci(p, at, bt, False{}), Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), wc1(p, at, bt))))
    case 1n+(+p) WCon{True{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, at, Word.inc(p, bt), False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, True{})), wci(p, at, bt, True{}))

# a - a == 0
def wsz(n: Nat, a: Word(n)) -> {Word.adc(n, a, a, True{}, True{}) == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +r}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, r, r, True{}, True{}), Word.zero(p), wsz(p, r))
    case 1n+(+p) WCon{True{}, +r}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.adc(p, r, r, True{}, True{}), Word.zero(p), wsz(p, r))

def uad0(a: U32) -> {(a + 0 : U32) == a : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, x, Word.zero(32n), False{}, False{}), x, wad0(32n, x))

def uinc1(a: U32) -> {(a + 1 : U32) == U32.inc(a) : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, x, Word.inc(32n, Word.zero(32n)), False{}, False{}), Word.inc(32n, x),
        Equal.trans(Word(32n), Word.adc(32n, x, Word.inc(32n, Word.zero(32n)), False{}, False{}), Word.inc(32n, Word.adc(32n, x, Word.zero(32n), False{}, False{})), Word.inc(32n, x),
          wci(32n, x, Word.zero(32n), False{}),
          Equal.cong(Word(32n), Word(32n), v => Word.inc(32n, v), Word.adc(32n, x, Word.zero(32n), False{}, False{}), x, wad0(32n, x))))

def uinc2(a: U32, b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, x, Word.inc(32n, y), False{}, False{}), Word.inc(32n, Word.adc(32n, x, y, False{}, False{})), wci(32n, x, y, False{}))

def usz(a: U32) -> {(a - a : U32) == 0 : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, x, x, True{}, True{}), Word.zero(32n), wsz(32n, x))

# n steps of + 1
def adv(n: Nat, +j: U32) -> U32:
  match n:
    case 0n:
      j
    case 1n+p:
      adv(p, (j + 1 : U32))

def ADS(n: Nat, +j: U32) -> {adv(n, (j + 1 : U32)) == (adv(n, j) + 1 : U32) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      ADS(p, (j + 1 : U32))

def ADV(n: Nat, +j: U32) -> {adv(n, j) == (j + U32.from_nat(n) : U32) : U32}:
  match n:
    case 0n:
      Equal.sym(U32, (j + 0 : U32), j, uad0(j))
    case 1n+(+p):
      +f = U32.from_nat(p)
      Equal.trans(U32, adv(p, (j + 1 : U32)), (adv(p, j) + 1 : U32), (j + U32.inc(f) : U32), ADS(p, j),
        Equal.trans(U32, (adv(p, j) + 1 : U32), ((j + f : U32) + 1 : U32), (j + U32.inc(f) : U32), Equal.cong(U32, U32, z => (z + 1 : U32), adv(p, j), (j + f : U32), ADV(p, j)),
          Equal.trans(U32, ((j + f : U32) + 1 : U32), U32.inc((j + f : U32)), (j + U32.inc(f) : U32), uinc1((j + f : U32)),
            Equal.sym(U32, U32.add(j, U32.inc(f)), U32.inc(U32.add(j, f)), uinc2(j, f)))))

# Trees
# -----

def swsize(t: Arr.D.BT, +n: U32, +i: U32, +v: U32, z: Bool) -> {Arr.D.bt.size(Gg.bt.sw(t, n, i, v, z)) == Arr.D.bt.size(t) : U32}:
  match t z:
    case Arr.BTL{+x} zz:
      {==}
    case Arr.BTN{+l, +r} True{}:
      +h = U32.shr(n)
      +z2 = U32.is_lt(i, U32.shr(h))
      Equal.cong(U32, U32, q => U32.shl(q), Arr.D.bt.size(Gg.bt.sw(l, h, i, v, z2)), Arr.D.bt.size(l), swsize(l, h, i, v, z2))
    case Arr.BTN{+l, +r} False{}:
      {==}

def swget(t: Arr.D.BT, +n: U32, +i: U32, +v: U32, z: Bool) -> {Arr.D.bt.get.go(Gg.bt.sw(t, n, i, v, z), n, i, z) == v : U32}:
  match t z:
    case Arr.BTL{+x} zz:
      {==}
    case Arr.BTN{+l, +r} True{}:
      +h = U32.shr(n)
      swget(l, h, i, v, U32.is_lt(i, U32.shr(h)))
    case Arr.BTN{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      swget(r, h, j, v, U32.is_lt(j, U32.shr(h)))

def swsw(t: Arr.D.BT, +n: U32, +i: U32, +a: U32, +b: U32, z: Bool) -> {Gg.bt.sw(Gg.bt.sw(t, n, i, a, z), n, i, b, z) == Gg.bt.sw(t, n, i, b, z) : Arr.D.BT}:
  match t z:
    case Arr.BTL{+x} zz:
      {==}
    case Arr.BTN{+l, +r} True{}:
      +h = U32.shr(n)
      +z2 = U32.is_lt(i, U32.shr(h))
      Equal.cong(Arr.D.BT, Arr.D.BT, q => Arr.BTN{q, r}, Gg.bt.sw(Gg.bt.sw(l, h, i, a, z2), h, i, b, z2), Gg.bt.sw(l, h, i, b, z2), swsw(l, h, i, a, b, z2))
    case Arr.BTN{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +z2 = U32.is_lt(j, U32.shr(h))
      Equal.cong(Arr.D.BT, Arr.D.BT, q => Arr.BTN{l, q}, Gg.bt.sw(Gg.bt.sw(r, h, j, a, z2), h, j, b, z2), Gg.bt.sw(r, h, j, b, z2), swsw(r, h, j, a, b, z2))

# reading back what was set
def GS(+t: Arr.D.BT, +i: U32, +v: U32) -> {Arr.D.bt.get(Gg.bset(t, i, v), i) == v : U32}:
  +n = Arr.D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  +z = U32.is_lt(j, U32.shr(n))
  +t2 = Gg.bt.sw(t, n, j, v, z)
  Equal.trans(U32, Arr.D.bt.get(t2, i), Arr.D.bt.get.go(t2, n, j, z), v,
    Equal.cong(U32, U32, m => Arr.D.bt.get.go(t2, m, U32.and(i, U32.sub(m, 1)), U32.is_lt(U32.and(i, U32.sub(m, 1)), U32.shr(m))), Arr.D.bt.size(t2), n, swsize(t, n, j, v, z)),
    swget(t, n, j, v, z))

# a second set at the same index replaces the first
def SS(+t: Arr.D.BT, +i: U32, +a: U32, +b: U32) -> {Gg.bset(Gg.bset(t, i, a), i, b) == Gg.bset(t, i, b) : Arr.D.BT}:
  +n = Arr.D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  +z = U32.is_lt(j, U32.shr(n))
  +t2 = Gg.bt.sw(t, n, j, a, z)
  Equal.trans(Arr.D.BT, Gg.bset(t2, i, b), Gg.bt.sw(t2, n, j, b, z), Gg.bt.sw(t, n, j, b, z),
    Equal.cong(U32, Arr.D.BT, m => Gg.bt.sw(t2, m, U32.and(i, U32.sub(m, 1)), b, U32.is_lt(U32.and(i, U32.sub(m, 1)), U32.shr(m))), Arr.D.bt.size(t2), n, swsize(t, n, j, a, z)),
    swsw(t, n, j, a, b, z))

# Byte loops on trees
# -------------------

# the byte at q of S
def bS(+S: Arr.D.BT, +q: U32) -> U32:
  (U32.shrn(Arr.D.bt.get(S, (q >> 2n : U32)), U32.to_nat(((q .&. 3) << 3n : U32))) .&. 255 : U32)

# the n bytes of S from i
def L(n: Nat, +S: Arr.D.BT, +i: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      bS(S, i) <> L(p, S, (i + 1 : U32))

# Dr.put_byte's new word
def pv(+w: U32, +sh: U32, +b: U32) -> U32:
  ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln((b .&. 255 : U32), U32.to_nat(sh)) : U32)

# byte b put at j of T
def pb1(+T: Arr.D.BT, +j: U32, +b: U32) -> Arr.D.BT:
  Gg.bset(T, (j >> 2n : U32), pv(Arr.D.bt.get(T, (j >> 2n : U32)), ((j .&. 3) << 3n : U32), b))

# the bytes xs put from j of T
def pbt(xs: List<&2, U32>, +T: Arr.D.BT, +j: U32) -> Arr.D.BT:
  match xs:
    case Nil{}:
      T
    case Con{h, t}:
      pbt(t, pb1(T, j, h), (j + 1 : U32))

def BA(+S: Arr.D.BT, +i: U32) -> {Words.byte_at(Arr.AR.toArr(S), i) == (Arr.AR.toArr(S), bS(S, i)) : Array<U32> & U32}:
  Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, ((i .&. 3) << 3n : U32)), Array.get(U32, Arr.AR.toArr(S), (i >> 2n : U32)), (Arr.AR.toArr(S), Arr.D.bt.get(S, (i >> 2n : U32))), Gg.gget(S, (i >> 2n : U32)))

def PB1(+T: Arr.D.BT, +j: U32, +b: U32) -> {Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), b) == Arr.AR.toArr(pb1(T, j, b)) : Array<U32>}:
  +q = (j >> 2n : U32)
  +sh = ((j .&. 3) << 3n : U32)
  +w = Arr.D.bt.get(T, q)
  Equal.trans(Array<U32>, Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), q), q, sh, b), Dr.put_byte((Arr.AR.toArr(T), w), q, sh, b), Arr.AR.toArr(pb1(T, j, b)),
    Equal.cong(Array<U32> & U32, Array<U32>, r => Dr.put_byte(r, q, sh, b), Array.get(U32, Arr.AR.toArr(T), q), (Arr.AR.toArr(T), w), Gg.gget(T, q)),
    Gg.gset(T, q, pv(w, sh, b)))

def PBT(+xs: List<&2, U32>, +T: Arr.D.BT, +j: U32) -> {Dr.put_bytes(xs, Arr.AR.toArr(T), j) == Arr.AR.toArr(pbt(xs, T, j)) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +q = (j >> 2n : U32)
      +sh = ((j .&. 3) << 3n : U32)
      Equal.trans(Array<U32>, Dr.put_bytes(t, Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), q), q, sh, h), (j + 1 : U32)), Dr.put_bytes(t, Arr.AR.toArr(pb1(T, j, h)), (j + 1 : U32)), Arr.AR.toArr(pbt(t, pb1(T, j, h), (j + 1 : U32))),
        Equal.cong(Array<U32>, Array<U32>, a => Dr.put_bytes(t, a, (j + 1 : U32)), Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), q), q, sh, h), Arr.AR.toArr(pb1(T, j, h)), PB1(T, j, h)),
        PBT(t, pb1(T, j, h), (j + 1 : U32)))

def GB(n: Nat, +S: Arr.D.BT, +acc: List<&2, U32>, +i: U32) -> {Dr.get_bytes(n, Dr.Gb{Arr.AR.toArr(S), acc}, i) == Dr.Gb{Arr.AR.toArr(S), List.reverse.go(&2, U32, L(n, S, i), acc)} : Dr.Gb}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Dr.Gb, Dr.get_bytes(p, Dr.gb_cons(Words.byte_at(Arr.AR.toArr(S), i), acc), (i + 1 : U32)), Dr.get_bytes(p, Dr.Gb{Arr.AR.toArr(S), bS(S, i) <> acc}, (i + 1 : U32)), Dr.Gb{Arr.AR.toArr(S), List.reverse.go(&2, U32, L(p, S, (i + 1 : U32)), bS(S, i) <> acc)},
        Equal.cong(Array<U32> & U32, Dr.Gb, r => Dr.get_bytes(p, Dr.gb_cons(r, acc), (i + 1 : U32)), Words.byte_at(Arr.AR.toArr(S), i), (Arr.AR.toArr(S), bS(S, i)), BA(S, i)),
        GB(p, S, bS(S, i) <> acc, (i + 1 : U32)))

def RR(+xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, List.reverse.go(&2, U32, xs, acc), []) == List.reverse.go(&2, U32, acc, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RR(t, h <> acc)

# the right side of CPY as a tree
def RH(+n: Nat, +S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32) -> {Dr.put_bytes(Y0.gbl(Dr.get_bytes(n, Dr.Gb{Arr.AR.toArr(S), []}, i)), Arr.AR.toArr(T), j) == Arr.AR.toArr(pbt(L(n, S, i), T, j)) : Array<U32>}:
  +l = L(n, S, i)
  +rl = List.reverse.go(&2, U32, l, [])
  Equal.trans(Array<U32>, Dr.put_bytes(Y0.gbl(Dr.get_bytes(n, Dr.Gb{Arr.AR.toArr(S), []}, i)), Arr.AR.toArr(T), j), Dr.put_bytes(Y0.gbl(Dr.Gb{Arr.AR.toArr(S), rl}), Arr.AR.toArr(T), j), Arr.AR.toArr(pbt(l, T, j)),
    Equal.cong(Dr.Gb, Array<U32>, g => Dr.put_bytes(Y0.gbl(g), Arr.AR.toArr(T), j), Dr.get_bytes(n, Dr.Gb{Arr.AR.toArr(S), []}, i), Dr.Gb{Arr.AR.toArr(S), rl}, GB(n, S, [], i)),
    Equal.trans(Array<U32>, Dr.put_bytes(List.reverse(&2, U32, rl), Arr.AR.toArr(T), j), Dr.put_bytes(l, Arr.AR.toArr(T), j), Arr.AR.toArr(pbt(l, T, j)),
      Equal.cong(List<&2, U32>, Array<U32>, x => Dr.put_bytes(x, Arr.AR.toArr(T), j), List.reverse(&2, U32, rl), l, RR(l, [])),
      PBT(l, T, j)))

# the byte loop of the program
def CB(n: Nat, +S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32) -> {Gz.cp_bytes(n, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(n, S, i), T, j))} : Gz.Cp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = bS(S, i)
      +q = (j >> 2n : U32)
      +sh = ((j .&. 3) << 3n : U32)
      +i1 = (i + 1 : U32)
      +j1 = (j + 1 : U32)
      Equal.trans(Gz.Cp, Gz.cp_bytes(p, Gz.cb_put(Words.byte_at(Arr.AR.toArr(S), i), Arr.AR.toArr(T), j), i1, j1), Gz.cp_bytes(p, Gz.Cp{Arr.AR.toArr(S), Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), q), q, sh, b)}, i1, j1), Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(p, S, i1), pb1(T, j, b), j1))},
        Equal.cong(Array<U32> & U32, Gz.Cp, r => Gz.cp_bytes(p, Gz.cb_put(r, Arr.AR.toArr(T), j), i1, j1), Words.byte_at(Arr.AR.toArr(S), i), (Arr.AR.toArr(S), b), BA(S, i)),
        Equal.trans(Gz.Cp, Gz.cp_bytes(p, Gz.Cp{Arr.AR.toArr(S), Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), q), q, sh, b)}, i1, j1), Gz.cp_bytes(p, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pb1(T, j, b))}, i1, j1), Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(p, S, i1), pb1(T, j, b), j1))},
          Equal.cong(Array<U32>, Gz.Cp, a => Gz.cp_bytes(p, Gz.Cp{Arr.AR.toArr(S), a}, i1, j1), Dr.put_byte(Array.get(U32, Arr.AR.toArr(T), q), q, sh, b), Arr.AR.toArr(pb1(T, j, b)), PB1(T, j, b)),
          CB(p, S, pb1(T, j, b), i1, j1)))

# splitting a byte run in two
def PL(a: Nat, +b: Nat, +S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32) -> {pbt(L(Nat.add(a, b), S, i), T, j) == pbt(L(b, S, adv(a, i)), pbt(L(a, S, i), T, j), adv(a, j)) : Arr.D.BT}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      PL(p, b, S, pb1(T, j, bS(S, i)), (i + 1 : U32), (j + 1 : U32))

# Positions in a word
# -------------------

def wd(+b0: Bool, +b1: Bool, +r: Word(30n)) -> U32:
  U32{WCon{b0, WCon{b1, r}}}

# word index and bit offset of a position with low bits b0 b1 above r
def qw(+r: Word(30n)) -> U32:
  U32{Word.shr.pad(31n, Word.shr.pad(30n, r))}

def shw(+b0: Bool, +b1: Bool) -> U32:
  U32.shln(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), Word.zero(30n)}}}, 3n)

def bsv(+S: Arr.D.BT, +r: Word(30n), +b0: Bool, +b1: Bool) -> U32:
  (U32.shrn(Arr.D.bt.get(S, qw(r)), U32.to_nat(shw(b0, b1))) .&. 255 : U32)

def BSW(+S: Arr.D.BT, +b0: Bool, +b1: Bool, +r: Word(30n)) -> {bS(S, U32{WCon{b0, WCon{b1, r}}}) == bsv(S, r, b0, b1) : U32}:
  Equal.cong(Word(30n), U32, v => (U32.shrn(Arr.D.bt.get(S, qw(r)), U32.to_nat(U32.shln(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), v}}}, 3n))) .&. 255 : U32), Word.and(30n, r, Word.zero(30n)), Word.zero(30n), Bits.and_zero(30n, r))

def PBW(+T: Arr.D.BT, +b0: Bool, +b1: Bool, +r: Word(30n), +v: U32) -> {pb1(T, U32{WCon{b0, WCon{b1, r}}}, v) == Gg.bset(T, qw(r), pv(Arr.D.bt.get(T, qw(r)), shw(b0, b1), v)) : Arr.D.BT}:
  Equal.cong(Word(30n), Arr.D.BT, u => Gg.bset(T, qw(r), pv(Arr.D.bt.get(T, qw(r)), U32.shln(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), u}}}, 3n), v)), Word.and(30n, r, Word.zero(30n)), Word.zero(30n), Bits.and_zero(30n, r))

# a byte put into a word already set
def STP(+T: Arr.D.BT, +b0: Bool, +b1: Bool, +r: Word(30n), +a: U32, +v: U32) -> {pb1(Gg.bset(T, qw(r), a), U32{WCon{b0, WCon{b1, r}}}, v) == Gg.bset(T, qw(r), pv(a, shw(b0, b1), v)) : Arr.D.BT}:
  +Q = qw(r)
  +T1 = Gg.bset(T, Q, a)
  +sh = shw(b0, b1)
  Equal.trans(Arr.D.BT, pb1(T1, U32{WCon{b0, WCon{b1, r}}}, v), Gg.bset(T1, Q, pv(Arr.D.bt.get(T1, Q), sh, v)), Gg.bset(T, Q, pv(a, sh, v)), PBW(T1, b0, b1, r, v),
    Equal.trans(Arr.D.BT, Gg.bset(T1, Q, pv(Arr.D.bt.get(T1, Q), sh, v)), Gg.bset(T1, Q, pv(a, sh, v)), Gg.bset(T, Q, pv(a, sh, v)),
      Equal.cong(U32, Arr.D.BT, u => Gg.bset(T1, Q, pv(u, sh, v)), Arr.D.bt.get(T1, Q), a, GS(T, Q, a)),
      SS(T, Q, a, pv(a, sh, v))))

def P1(+r: Word(30n)) -> {(U32{WCon{False{}, WCon{False{}, r}}} + 1 : U32) == U32{WCon{True{}, WCon{False{}, r}}} : U32}:
  Equal.cong(Word(30n), U32, v => U32{WCon{True{}, WCon{False{}, v}}}, Word.adc(30n, r, Word.zero(30n), False{}, False{}), r, wad0(30n, r))

def P2(+r: Word(30n)) -> {(U32{WCon{True{}, WCon{False{}, r}}} + 1 : U32) == U32{WCon{False{}, WCon{True{}, r}}} : U32}:
  Equal.cong(Word(30n), U32, v => U32{WCon{False{}, WCon{True{}, v}}}, Word.adc(30n, r, Word.zero(30n), False{}, False{}), r, wad0(30n, r))

def P3(+r: Word(30n)) -> {(U32{WCon{False{}, WCon{True{}, r}}} + 1 : U32) == U32{WCon{True{}, WCon{True{}, r}}} : U32}:
  Equal.cong(Word(30n), U32, v => U32{WCon{True{}, WCon{True{}, v}}}, Word.adc(30n, r, Word.zero(30n), False{}, False{}), r, wad0(30n, r))

# one byte of a word read
def LC(n: Nat, +S: Arr.D.BT, +b0: Bool, +b1: Bool, +r: Word(30n), +tl: List<&2, U32>, +et: {L(n, S, (U32{WCon{b0, WCon{b1, r}}} + 1 : U32)) == tl : List<&2, U32>}) -> {L(1n+n, S, U32{WCon{b0, WCon{b1, r}}}) == bsv(S, r, b0, b1) <> tl : List<&2, U32>}:
  +x = wd(b0, b1, r)
  Equal.trans(List<&2, U32>, bS(S, x) <> L(n, S, (x + 1 : U32)), bsv(S, r, b0, b1) <> L(n, S, (x + 1 : U32)), bsv(S, r, b0, b1) <> tl,
    Equal.cong(U32, List<&2, U32>, h => h <> L(n, S, (x + 1 : U32)), bS(S, x), bsv(S, r, b0, b1), BSW(S, b0, b1, r)),
    Equal.cong(List<&2, U32>, List<&2, U32>, t => bsv(S, r, b0, b1) <> t, L(n, S, (x + 1 : U32)), tl, et))

# the four bytes of an aligned word
def LL4(+S: Arr.D.BT, +r: Word(30n)) -> {L(4n, S, U32{WCon{False{}, WCon{False{}, r}}}) == [bsv(S, r, False{}, False{}), bsv(S, r, True{}, False{}), bsv(S, r, False{}, True{}), bsv(S, r, True{}, True{})] : List<&2, U32>}:
  +c1 = bsv(S, r, True{}, False{})
  +c2 = bsv(S, r, False{}, True{})
  +c3 = bsv(S, r, True{}, True{})
  +x0 = wd(False{}, False{}, r)
  +x1 = wd(True{}, False{}, r)
  +x2 = wd(False{}, True{}, r)
  +x3 = wd(True{}, True{}, r)
  +e3 = Equal.trans(List<&2, U32>, L(1n, S, (x2 + 1 : U32)), L(1n, S, x3), [c3], Equal.cong(U32, List<&2, U32>, q => L(1n, S, q), (x2 + 1 : U32), x3, P3(r)), LC(0n, S, True{}, True{}, r, [], {==}))
  +e2 = Equal.trans(List<&2, U32>, L(2n, S, (x1 + 1 : U32)), L(2n, S, x2), [c2, c3], Equal.cong(U32, List<&2, U32>, q => L(2n, S, q), (x1 + 1 : U32), x2, P2(r)), LC(1n, S, False{}, True{}, r, [c3], e3))
  +e1 = Equal.trans(List<&2, U32>, L(3n, S, (x0 + 1 : U32)), L(3n, S, x1), [c1, c2, c3], Equal.cong(U32, List<&2, U32>, q => L(3n, S, q), (x0 + 1 : U32), x1, P1(r)), LC(2n, S, True{}, False{}, r, [c2, c3], e2))
  LC(3n, S, False{}, False{}, r, [c1, c2, c3], e1)

# one byte put into an aligned word already set
def PC(+xs: List<&2, U32>, +T: Arr.D.BT, +b0: Bool, +b1: Bool, +r: Word(30n), +a: U32, +v: U32, +X: Arr.D.BT, +e: {pbt(xs, Gg.bset(T, qw(r), pv(a, shw(b0, b1), v)), (U32{WCon{b0, WCon{b1, r}}} + 1 : U32)) == X : Arr.D.BT}) -> {pbt(v <> xs, Gg.bset(T, qw(r), a), U32{WCon{b0, WCon{b1, r}}}) == X : Arr.D.BT}:
  +x = wd(b0, b1, r)
  Equal.trans(Arr.D.BT, pbt(xs, pb1(Gg.bset(T, qw(r), a), x, v), (x + 1 : U32)), pbt(xs, Gg.bset(T, qw(r), pv(a, shw(b0, b1), v)), (x + 1 : U32)), X,
    Equal.cong(Arr.D.BT, Arr.D.BT, u => pbt(xs, u, (x + 1 : U32)), pb1(Gg.bset(T, qw(r), a), x, v), Gg.bset(T, qw(r), pv(a, shw(b0, b1), v)), STP(T, b0, b1, r, a, v)),
    e)

# four bytes put into an aligned word
def PB4(+T: Arr.D.BT, +r: Word(30n), +a0: U32, +a1: U32, +a2: U32, +a3: U32) -> {pbt([a0, a1, a2, a3], T, U32{WCon{False{}, WCon{False{}, r}}}) == Gg.bset(T, qw(r), pv(pv(pv(pv(Arr.D.bt.get(T, qw(r)), shw(False{}, False{}), a0), shw(True{}, False{}), a1), shw(False{}, True{}), a2), shw(True{}, True{}), a3)) : Arr.D.BT}:
  +Q = qw(r)
  +v0 = pv(Arr.D.bt.get(T, Q), shw(False{}, False{}), a0)
  +v1 = pv(v0, shw(True{}, False{}), a1)
  +v2 = pv(v1, shw(False{}, True{}), a2)
  +v3 = pv(v2, shw(True{}, True{}), a3)
  +x0 = wd(False{}, False{}, r)
  +x1 = wd(True{}, False{}, r)
  +x2 = wd(False{}, True{}, r)
  +x3 = wd(True{}, True{}, r)
  +e3 = Equal.trans(Arr.D.BT, pbt([a3], Gg.bset(T, Q, v2), (x2 + 1 : U32)), pbt([a3], Gg.bset(T, Q, v2), x3), Gg.bset(T, Q, v3), Equal.cong(U32, Arr.D.BT, q => pbt([a3], Gg.bset(T, Q, v2), q), (x2 + 1 : U32), x3, P3(r)), PC([], T, True{}, True{}, r, v2, a3, Gg.bset(T, Q, v3), {==}))
  +e2 = Equal.trans(Arr.D.BT, pbt([a2, a3], Gg.bset(T, Q, v1), (x1 + 1 : U32)), pbt([a2, a3], Gg.bset(T, Q, v1), x2), Gg.bset(T, Q, v3), Equal.cong(U32, Arr.D.BT, q => pbt([a2, a3], Gg.bset(T, Q, v1), q), (x1 + 1 : U32), x2, P2(r)), PC([a3], T, False{}, True{}, r, v1, a2, Gg.bset(T, Q, v3), e3))
  +e1 = Equal.trans(Arr.D.BT, pbt([a1, a2, a3], Gg.bset(T, Q, v0), (x0 + 1 : U32)), pbt([a1, a2, a3], Gg.bset(T, Q, v0), x1), Gg.bset(T, Q, v3), Equal.cong(U32, Arr.D.BT, q => pbt([a1, a2, a3], Gg.bset(T, Q, v0), q), (x0 + 1 : U32), x1, P1(r)), PC([a2, a3], T, True{}, False{}, r, v0, a1, Gg.bset(T, Q, v3), e2))
  Equal.trans(Arr.D.BT, pbt([a1, a2, a3], pb1(T, x0, a0), (x0 + 1 : U32)), pbt([a1, a2, a3], Gg.bset(T, Q, v0), (x0 + 1 : U32)), Gg.bset(T, Q, v3),
    Equal.cong(Arr.D.BT, Arr.D.BT, u => pbt([a1, a2, a3], u, (x0 + 1 : U32)), pb1(T, x0, a0), Gg.bset(T, Q, v0), PBW(T, False{}, False{}, r, a0)),
    e1)

# a word of bytes is one word write
def W4(+S: Arr.D.BT, +T: Arr.D.BT, +ri: Word(30n), +rj: Word(30n)) -> {pbt(L(4n, S, U32{WCon{False{}, WCon{False{}, ri}}}), T, U32{WCon{False{}, WCon{False{}, rj}}}) == Gg.bset(T, qw(rj), Gz.cw_val(Arr.D.bt.get(T, qw(rj)), Arr.D.bt.get(S, qw(ri)))) : Arr.D.BT}:
  +j0 = wd(False{}, False{}, rj)
  +c0 = bsv(S, ri, False{}, False{})
  +c1 = bsv(S, ri, True{}, False{})
  +c2 = bsv(S, ri, False{}, True{})
  +c3 = bsv(S, ri, True{}, True{})
  Equal.trans(Arr.D.BT, pbt(L(4n, S, U32{WCon{False{}, WCon{False{}, ri}}}), T, j0), pbt([c0, c1, c2, c3], T, j0), Gg.bset(T, qw(rj), Gz.cw_val(Arr.D.bt.get(T, qw(rj)), Arr.D.bt.get(S, qw(ri)))),
    Equal.cong(List<&2, U32>, Arr.D.BT, xs => pbt(xs, T, j0), L(4n, S, U32{WCon{False{}, WCon{False{}, ri}}}), [c0, c1, c2, c3], LL4(S, ri)),
    PB4(T, rj, c0, c1, c2, c3))

# The word loop
# -------------

def cpt(+S: Arr.D.BT, +t: Arr.D.BT) -> Gz.Cp:
  Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(t)}

def CW(n: Nat, +S: Arr.D.BT, +T: Arr.D.BT, +ri: Word(30n), +rj: Word(30n)) -> {Gz.cp_words(n, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, wd(False{}, False{}, ri), wd(False{}, False{}, rj)) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(Nat.double(Nat.double(n)), S, wd(False{}, False{}, ri)), T, wd(False{}, False{}, rj)))} : Gz.Cp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +i0 = wd(False{}, False{}, ri)
      +j0 = wd(False{}, False{}, rj)
      +i4 = (i0 + 4 : U32)
      +j4 = (j0 + 4 : U32)
      +Q = qw(rj)
      +x = Arr.D.bt.get(S, qw(ri))
      +w = Arr.D.bt.get(T, Q)
      +T1 = Gg.bset(T, Q, Gz.cw_val(w, x))
      +D = Nat.double(Nat.double(p))
      -R = cpt(S, pbt(L(D, S, i4), T1, j4))
      +s1 = Equal.cong(Array<U32> & U32, Gz.Cp, r => Gz.cp_words(p, Gz.cw_got(r, Arr.AR.toArr(T), j0), i4, j4), Array.get(U32, Arr.AR.toArr(S), (i0 >> 2n : U32)), (Arr.AR.toArr(S), x), Gg.gget(S, (i0 >> 2n : U32)))
      +s2 = Equal.cong(Array<U32> & U32, Gz.Cp, r => Gz.cp_words(p, Gz.cw_put(r, Arr.AR.toArr(S), Q, x), i4, j4), Array.get(U32, Arr.AR.toArr(T), Q), (Arr.AR.toArr(T), w), Gg.gget(T, Q))
      +s3 = Equal.cong(Array<U32>, Gz.Cp, a => Gz.cp_words(p, Gz.Cp{Arr.AR.toArr(S), a}, i4, j4), Array.set(U32, Arr.AR.toArr(T), Q, Gz.cw_val(w, x)), Arr.AR.toArr(T1), Gg.gset(T, Q, Gz.cw_val(w, x)))
      +s4 = CW(p, S, T1, Word.adc(30n, ri, WCon{True{}, Word.zero(29n)}, False{}, False{}), Word.adc(30n, rj, WCon{True{}, Word.zero(29n)}, False{}, False{}))
      +l = Equal.trans(Gz.Cp, Gz.cp_words(p, Gz.cw_got(Array.get(U32, Arr.AR.toArr(S), (i0 >> 2n : U32)), Arr.AR.toArr(T), j0), i4, j4), Gz.cp_words(p, Gz.cw_got((Arr.AR.toArr(S), x), Arr.AR.toArr(T), j0), i4, j4), R, s1,
        Equal.trans(Gz.Cp, Gz.cp_words(p, Gz.cw_put(Array.get(U32, Arr.AR.toArr(T), Q), Arr.AR.toArr(S), Q, x), i4, j4), Gz.cp_words(p, Gz.cw_put((Arr.AR.toArr(T), w), Arr.AR.toArr(S), Q, x), i4, j4), R, s2,
          Equal.trans(Gz.Cp, Gz.cp_words(p, Gz.Cp{Arr.AR.toArr(S), Array.set(U32, Arr.AR.toArr(T), Q, Gz.cw_val(w, x))}, i4, j4), Gz.cp_words(p, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T1)}, i4, j4), R, s3, s4)))
      +B4 = pbt(L(4n, S, i0), T, j0)
      +r1 = PL(4n, D, S, T, i0, j0)
      +r2 = Equal.cong(U32, Arr.D.BT, u => pbt(L(D, S, u), B4, adv(4n, j0)), adv(4n, i0), i4, ADV(4n, i0))
      +r3 = Equal.cong(Arr.D.BT, Arr.D.BT, u => pbt(L(D, S, i4), u, adv(4n, j0)), B4, T1, W4(S, T, ri, rj))
      +r4 = Equal.cong(U32, Arr.D.BT, u => pbt(L(D, S, i4), T1, u), adv(4n, j0), j4, ADV(4n, j0))
      +rr = Equal.trans(Arr.D.BT, pbt(L(Nat.add(4n, D), S, i0), T, j0), pbt(L(D, S, adv(4n, i0)), B4, adv(4n, j0)), pbt(L(D, S, i4), T1, j4), r1,
        Equal.trans(Arr.D.BT, pbt(L(D, S, adv(4n, i0)), B4, adv(4n, j0)), pbt(L(D, S, i4), B4, adv(4n, j0)), pbt(L(D, S, i4), T1, j4), r2,
          Equal.trans(Arr.D.BT, pbt(L(D, S, i4), B4, adv(4n, j0)), pbt(L(D, S, i4), T1, adv(4n, j0)), pbt(L(D, S, i4), T1, j4), r3, r4)))
      Equal.trans(Gz.Cp, Gz.cp_words(p, Gz.cw_got(Array.get(U32, Arr.AR.toArr(S), (i0 >> 2n : U32)), Arr.AR.toArr(T), j0), i4, j4), R, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(Nat.add(4n, D), S, i0), T, j0))}, l,
        Equal.sym(Gz.Cp, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(Nat.add(4n, D), S, i0), T, j0))}, R, Equal.cong(Arr.D.BT, Gz.Cp, t => Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(t)}, pbt(L(Nat.add(4n, D), S, i0), T, j0), pbt(L(D, S, i4), T1, j4), rr)))

# Alignment
# ---------

def lob(b0: Bool, b1: Bool) -> Nat:
  match b0 b1:
    case False{} False{}:
      0n
    case True{} False{}:
      1n
    case False{} True{}:
      2n
    case True{} True{}:
      3n

# the low two bits of x
def lo(x: U32) -> Nat:
  match x:
    case U32{WCon{b0, WCon{b1, r}}}:
      lob(b0, b1)

def hi30(x: U32) -> Word(30n):
  match x:
    case U32{WCon{b0, WCon{b1, r}}}:
      r

def LOF(x: U32, +h: {lo(x) == 0n : Nat}) -> {x == wd(False{}, False{}, hi30(x)) : U32}:
  match x:
    case U32{WCon{False{}, WCon{False{}, +r}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +r}}}:
      Nt.clash0({wd(True{}, False{}, r) == wd(False{}, False{}, r) : U32}, 0n, Equal.sym(Nat, 1n, 0n, h))
    case U32{WCon{False{}, WCon{True{}, +r}}}:
      Nt.clash0({wd(False{}, True{}, r) == wd(False{}, False{}, r) : U32}, 1n, Equal.sym(Nat, 2n, 0n, h))
    case U32{WCon{True{}, WCon{True{}, +r}}}:
      Nt.clash0({wd(True{}, True{}, r) == wd(False{}, False{}, r) : U32}, 2n, Equal.sym(Nat, 3n, 0n, h))

# the word loop from any aligned positions
def CWG(+n: Nat, +S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32, +hi: {lo(i) == 0n : Nat}, +hj: {lo(j) == 0n : Nat}) -> {Gz.cp_words(n, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(Nat.double(Nat.double(n)), S, i), T, j))} : Gz.Cp}:
  +I = wd(False{}, False{}, hi30(i))
  +J = wd(False{}, False{}, hi30(j))
  -C = cpt(S, T)
  +D = Nat.double(Nat.double(n))
  +ei = LOF(i, hi)
  +ej = LOF(j, hj)
  Equal.trans(Gz.Cp, Gz.cp_words(n, C, i, j), Gz.cp_words(n, C, I, j), Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, i), T, j))},
    Equal.cong(U32, Gz.Cp, u => Gz.cp_words(n, C, u, j), i, I, ei),
    Equal.trans(Gz.Cp, Gz.cp_words(n, C, I, j), Gz.cp_words(n, C, I, J), Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, i), T, j))},
      Equal.cong(U32, Gz.Cp, u => Gz.cp_words(n, C, I, u), j, J, ej),
      Equal.trans(Gz.Cp, Gz.cp_words(n, C, I, J), Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, I), T, J))}, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, i), T, j))},
        CW(n, S, T, hi30(i), hi30(j)),
        Equal.trans(Gz.Cp, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, I), T, J))}, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, i), T, J))}, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, i), T, j))},
          Equal.cong(U32, Gz.Cp, u => Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, u), T, J))}, I, i, Equal.sym(U32, i, I, ei)),
          Equal.cong(U32, Gz.Cp, u => Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(D, S, i), T, u))}, J, j, Equal.sym(U32, j, J, ej))))))

# (a - b) mod 4 for a, b below 4
def tb(+a: Nat, +b: Nat) -> Nat:
  Pk.r4(Nat.add(a, Nat.sub(4n, b)))

def LG3(x: U32, y: U32) -> {lo((x + ((4 - (y .&. 3) : U32) .&. 3 : U32) : U32)) == tb(lo(x), lo(y)) : Nat}:
  match x y:
    case U32{WCon{False{}, WCon{False{}, +rx}}} U32{WCon{False{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, +rx}}} U32{WCon{True{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, +rx}}} U32{WCon{False{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, +rx}}} U32{WCon{True{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +rx}}} U32{WCon{False{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +rx}}} U32{WCon{True{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +rx}}} U32{WCon{False{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +rx}}} U32{WCon{True{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, +rx}}} U32{WCon{False{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, +rx}}} U32{WCon{True{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, +rx}}} U32{WCon{False{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, +rx}}} U32{WCon{True{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{True{}, +rx}}} U32{WCon{False{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{True{}, +rx}}} U32{WCon{True{}, WCon{False{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{True{}, +rx}}} U32{WCon{False{}, WCon{True{}, +ry}}}:
      {==}
    case U32{WCon{True{}, WCon{True{}, +rx}}} U32{WCon{True{}, WCon{True{}, +ry}}}:
      {==}

def TBD(y: U32) -> {tb(lo(y), lo(y)) == 0n : Nat}:
  match y:
    case U32{WCon{False{}, WCon{False{}, +r}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +r}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, +r}}}:
      {==}
    case U32{WCon{True{}, WCon{True{}, +r}}}:
      {==}

def LO3(x: U32) -> {lo((x .&. 3 : U32)) == lo(x) : Nat}:
  match x:
    case U32{WCon{False{}, WCon{False{}, +r}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, +r}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, +r}}}:
      {==}
    case U32{WCon{True{}, WCon{True{}, +r}}}:
      {==}

# the head the program copies first aligns i when i and j agree mod 4
def LG(+x: U32, +y: U32, +e: {(x .&. 3 : U32) == (y .&. 3 : U32) : U32}) -> {lo((x + ((4 - (y .&. 3) : U32) .&. 3 : U32) : U32)) == 0n : Nat}:
  +elo = Equal.trans(Nat, lo(x), lo((x .&. 3 : U32)), lo(y), Equal.sym(Nat, lo((x .&. 3 : U32)), lo(x), LO3(x)),
    Equal.trans(Nat, lo((x .&. 3 : U32)), lo((y .&. 3 : U32)), lo(y), Equal.cong(U32, Nat, u => lo(u), (x .&. 3 : U32), (y .&. 3 : U32), e), LO3(y)))
  Equal.trans(Nat, lo((x + ((4 - (y .&. 3) : U32) .&. 3 : U32) : U32)), tb(lo(x), lo(y)), 0n, LG3(x, y),
    Equal.trans(Nat, tb(lo(x), lo(y)), tb(lo(y), lo(y)), 0n, Equal.cong(Nat, Nat, z => tb(z, lo(y)), lo(x), lo(y), elo), TBD(y)))

# Shifts and counts
# -----------------

def SP(p: Nat, +c: Bool, t: Word(p)) -> {Word.shl.put(1n+p, c, Word.shr.pad(p, t)) == WCon{c, t} : Word(1n+p)}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +t2}:
      Equal.cong(Word(1n+q), Word(2n+q), v => WCon{c, v}, Word.shl.put(1n+q, b, Word.shr.pad(q, t2)), WCon{b, t2}, SP(q, b, t2))

def SH(p: Nat, t: Word(p)) -> {Word.shl(1n+p, Word.shr.pad(p, t)) == WCon{False{}, t} : Word(1n+p)}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +t2}:
      Equal.cong(Word(1n+q), Word(2n+q), v => WCon{False{}, v}, Word.shl.put(1n+q, b, Word.shr.pad(q, t2)), WCon{b, t2}, SP(q, b, t2))

# (x >> 2) << 2 is 4 (x >> 2)
def FW(x: U32) -> {U32.to_nat(((x >> 2n : U32) << 2n : U32)) == Nat.double(Nat.double(U32.to_nat((x >> 2n : U32)))) : Nat}:
  match x:
    case U32{WCon{+b0, WCon{+b1, +rest}}}:
      +z = Word.shr.pad(30n, rest)
      +R = Word.to_nat(30n, rest)
      +e1 = Equal.trans(Word(32n), Word.shl(32n, Word.shl(32n, Word.shr.pad(31n, z))), Word.shl(32n, WCon{False{}, z}), WCon{False{}, WCon{False{}, rest}},
        Equal.cong(Word(32n), Word(32n), v => Word.shl(32n, v), Word.shl(32n, Word.shr.pad(31n, z)), WCon{False{}, z}, SH(31n, z)),
        Equal.cong(Word(31n), Word(32n), v => WCon{False{}, v}, Word.shl.put(31n, False{}, z), WCon{False{}, rest}, SP(30n, False{}, rest)))
      +e2 = Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, z)), Word.to_nat(31n, z), R, Arr.AR.shr.pad.val(31n, z), Arr.AR.shr.pad.val(30n, rest))
      Equal.trans(Nat, Word.to_nat(32n, Word.shl(32n, Word.shl(32n, Word.shr.pad(31n, z)))), Nat.double(Nat.double(R)), Nat.double(Nat.double(Word.to_nat(32n, Word.shr.pad(31n, z)))),
        Equal.cong(Word(32n), Nat, v => Word.to_nat(32n, v), Word.shl(32n, Word.shl(32n, Word.shr.pad(31n, z))), WCon{False{}, WCon{False{}, rest}}, e1),
        Equal.sym(Nat, Nat.double(Nat.double(Word.to_nat(32n, Word.shr.pad(31n, z)))), Nat.double(Nat.double(R)), Equal.cong(Nat, Nat, m => Nat.double(Nat.double(m)), Word.to_nat(32n, Word.shr.pad(31n, z)), R, e2)))

def AH(+h: U32, +y: U32) -> {adv(U32.to_nat(h), y) == (y + h : U32) : U32}:
  Equal.trans(U32, adv(U32.to_nat(h), y), (y + U32.from_nat(U32.to_nat(h)) : U32), (y + h : U32), ADV(U32.to_nat(h), y),
    Equal.cong(U32, U32, u => (y + u : U32), U32.from_nat(U32.to_nat(h)), h, Nt.fn.tn(h)))

def AW(+x: U32, +y: U32) -> {adv(Nat.double(Nat.double(U32.to_nat((x >> 2n : U32)))), y) == (y + ((x >> 2n : U32) << 2n) : U32) : U32}:
  +D = Nat.double(Nat.double(U32.to_nat((x >> 2n : U32))))
  +w2 = ((x >> 2n : U32) << 2n : U32)
  Equal.trans(U32, adv(D, y), (y + U32.from_nat(D) : U32), (y + w2 : U32), ADV(D, y),
    Equal.cong(U32, U32, u => (y + u : U32), U32.from_nat(D), w2, Nt.hfl(w2, D, FW(x))))

def NSA(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.clash.ft({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, Equal.sym(Bool, Nat.is_lt(0n, 1n+p), False{}, h))
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, NSA(p, q, h))

def DQR(X: Nat) -> {X == Nat.add(Nat.double(Nat.double(Pk.q4(X))), Pk.r4(X)) : Nat}:
  match X:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+y):
      Equal.cong(Nat, Nat, z => 4n+z, y, Nat.add(Nat.double(Nat.double(Pk.q4(y))), Pk.r4(y)), DQR(y))

def TC(X: Nat) -> {U32.to_nat(Pk.c4(Pk.r4(X))) == Pk.r4(X) : Nat}:
  match X:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+y):
      TC(y)

# k is h bytes, 4 W bytes of words and R bytes
def KD(+k: U32, +h: U32, +hle: {U32.is_lt(k, h) == False{} : Bool}) -> {U32.to_nat(k) == Nat.add(U32.to_nat(h), Nat.add(Nat.double(Nat.double(U32.to_nat(((k - h : U32) >> 2n : U32)))), U32.to_nat(((k - h : U32) .&. 3 : U32)))) : Nat}:
  +x = (k - h : U32)
  +H = U32.to_nat(h)
  +X = U32.to_nat(x)
  +W = U32.to_nat((x >> 2n : U32))
  +R = U32.to_nat((x .&. 3 : U32))
  +hn = Nt.u.nlt(k, h, hle)
  +d1 = Equal.sym(Nat, Nat.add(H, Nat.sub(U32.to_nat(k), H)), U32.to_nat(k), NSA(H, U32.to_nat(k), hn))
  +d2 = Equal.cong(Nat, Nat, m => Nat.add(H, m), Nat.sub(U32.to_nat(k), H), X, Equal.sym(Nat, X, Nat.sub(U32.to_nat(k), H), Arr.BP.U.sub(k, h, hn)))
  +d3 = Equal.cong(Nat, Nat, m => Nat.add(H, m), X, Nat.add(Nat.double(Nat.double(Pk.q4(X))), Pk.r4(X)), DQR(X))
  +d4 = Equal.cong(Nat, Nat, m => Nat.add(H, Nat.add(Nat.double(Nat.double(m)), Pk.r4(X))), Pk.q4(X), W, Equal.sym(Nat, W, Pk.q4(X), Pk.idx.q(x)))
  +er = Equal.trans(Nat, R, U32.to_nat(Pk.c4(Pk.r4(X))), Pk.r4(X), Equal.cong(U32, Nat, u => U32.to_nat(u), (x .&. 3 : U32), Pk.c4(Pk.r4(X)), Pk.idx.r(x)), TC(X))
  +d5 = Equal.cong(Nat, Nat, m => Nat.add(H, Nat.add(Nat.double(Nat.double(W)), m)), Pk.r4(X), R, Equal.sym(Nat, R, Pk.r4(X), er))
  Equal.trans(Nat, U32.to_nat(k), Nat.add(H, Nat.sub(U32.to_nat(k), H)), Nat.add(H, Nat.add(Nat.double(Nat.double(W)), R)), d1,
    Equal.trans(Nat, Nat.add(H, Nat.sub(U32.to_nat(k), H)), Nat.add(H, X), Nat.add(H, Nat.add(Nat.double(Nat.double(W)), R)), d2,
      Equal.trans(Nat, Nat.add(H, X), Nat.add(H, Nat.add(Nat.double(Nat.double(Pk.q4(X))), Pk.r4(X))), Nat.add(H, Nat.add(Nat.double(Nat.double(W)), R)), d3,
        Equal.trans(Nat, Nat.add(H, Nat.add(Nat.double(Nat.double(Pk.q4(X))), Pk.r4(X))), Nat.add(H, Nat.add(Nat.double(Nat.double(W)), Pk.r4(X))), Nat.add(H, Nat.add(Nat.double(Nat.double(W)), R)), d4,
          d5))))

# Assembly
# --------

# a head of all k bytes: no words, no tail
def ALK(+S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32, +k: U32) -> {Gz.cp_al(Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j, k, k) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(U32.to_nat(k), S, i), T, j))} : Gz.Cp}:
  -C = cpt(S, T)
  -B = Gz.cp_bytes(U32.to_nat(k), C, i, j)
  Equal.trans(Gz.Cp, Gz.cp_al(C, i, j, k, k), B, cpt(S, pbt(L(U32.to_nat(k), S, i), T, j)),
    Equal.cong(U32, Gz.Cp, z => Gz.cp_bytes(U32.to_nat((z .&. 3 : U32)), Gz.cp_words(U32.to_nat((z >> 2n : U32)), B, (i + k : U32), (j + k : U32)), ((i + k : U32) + ((z >> 2n : U32) << 2n) : U32), ((j + k : U32) + ((z >> 2n : U32) << 2n) : U32)), (k - k : U32), 0, usz(k)),
    CB(U32.to_nat(k), S, T, i, j))

# a head of h bytes that aligns both sides, then words, then a tail
def ALG(+S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32, +k: U32, +h: U32, +hle: {U32.is_lt(k, h) == False{} : Bool}, +hi: {lo((i + h : U32)) == 0n : Nat}, +hj: {lo((j + h : U32)) == 0n : Nat}) -> {Gz.cp_al(Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j, k, h) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(U32.to_nat(k), S, i), T, j))} : Gz.Cp}:
  +x = (k - h : U32)
  +w = (x >> 2n : U32)
  +H = U32.to_nat(h)
  +W = U32.to_nat(w)
  +DW = Nat.double(Nat.double(W))
  +R = U32.to_nat((x .&. 3 : U32))
  +i2 = (i + h : U32)
  +j2 = (j + h : U32)
  +i3 = (i2 + (w << 2n) : U32)
  +j3 = (j2 + (w << 2n) : U32)
  +T1 = pbt(L(H, S, i), T, j)
  +T2 = pbt(L(DW, S, i2), T1, j2)
  +T3 = pbt(L(R, S, i3), T2, j3)
  -C = cpt(S, T)
  +l1 = Equal.cong(Gz.Cp, Gz.Cp, c => Gz.cp_bytes(R, Gz.cp_words(W, c, i2, j2), i3, j3), Gz.cp_bytes(H, C, i, j), cpt(S, T1), CB(H, S, T, i, j))
  +l2 = Equal.cong(Gz.Cp, Gz.Cp, c => Gz.cp_bytes(R, c, i3, j3), Gz.cp_words(W, cpt(S, T1), i2, j2), cpt(S, T2), CWG(W, S, T1, i2, j2, hi, hj))
  +l3 = CB(R, S, T2, i3, j3)
  +lhs = Equal.trans(Gz.Cp, Gz.cp_bytes(R, Gz.cp_words(W, Gz.cp_bytes(H, C, i, j), i2, j2), i3, j3), Gz.cp_bytes(R, Gz.cp_words(W, cpt(S, T1), i2, j2), i3, j3), cpt(S, T3), l1,
    Equal.trans(Gz.Cp, Gz.cp_bytes(R, Gz.cp_words(W, cpt(S, T1), i2, j2), i3, j3), Gz.cp_bytes(R, cpt(S, T2), i3, j3), cpt(S, T3), l2,
      l3))
  +NR = Nat.add(DW, R)
  +k1 = Equal.cong(Nat, Arr.D.BT, m => pbt(L(m, S, i), T, j), U32.to_nat(k), Nat.add(H, NR), KD(k, h, hle))
  +k2 = PL(H, NR, S, T, i, j)
  +k3 = Equal.cong(U32, Arr.D.BT, u => pbt(L(NR, S, u), T1, adv(H, j)), adv(H, i), i2, AH(h, i))
  +k4 = Equal.cong(U32, Arr.D.BT, u => pbt(L(NR, S, i2), T1, u), adv(H, j), j2, AH(h, j))
  +k5 = PL(DW, R, S, T1, i2, j2)
  +k6 = Equal.cong(U32, Arr.D.BT, u => pbt(L(R, S, u), T2, adv(DW, j2)), adv(DW, i2), i3, AW(x, i2))
  +k7 = Equal.cong(U32, Arr.D.BT, u => pbt(L(R, S, i3), T2, u), adv(DW, j2), j3, AW(x, j2))
  +rr = Equal.trans(Arr.D.BT, pbt(L(U32.to_nat(k), S, i), T, j), pbt(L(Nat.add(H, NR), S, i), T, j), T3, k1,
    Equal.trans(Arr.D.BT, pbt(L(Nat.add(H, NR), S, i), T, j), pbt(L(NR, S, adv(H, i)), T1, adv(H, j)), T3, k2,
      Equal.trans(Arr.D.BT, pbt(L(NR, S, adv(H, i)), T1, adv(H, j)), pbt(L(NR, S, i2), T1, adv(H, j)), T3, k3,
        Equal.trans(Arr.D.BT, pbt(L(NR, S, i2), T1, adv(H, j)), pbt(L(NR, S, i2), T1, j2), T3, k4,
          Equal.trans(Arr.D.BT, pbt(L(NR, S, i2), T1, j2), pbt(L(R, S, adv(DW, i2)), T2, adv(DW, j2)), T3, k5,
            Equal.trans(Arr.D.BT, pbt(L(R, S, adv(DW, i2)), T2, adv(DW, j2)), pbt(L(R, S, i3), T2, adv(DW, j2)), T3, k6,
              k7))))))
  Equal.trans(Gz.Cp, Gz.cp_bytes(R, Gz.cp_words(W, Gz.cp_bytes(H, C, i, j), i2, j2), i3, j3), cpt(S, T3), cpt(S, pbt(L(U32.to_nat(k), S, i), T, j)), lhs,
    Equal.sym(Gz.Cp, cpt(S, pbt(L(U32.to_nat(k), S, i), T, j)), cpt(S, T3), Equal.cong(Arr.D.BT, Gz.Cp, t => cpt(S, t), pbt(L(U32.to_nat(k), S, i), T, j), T3, rr)))

def CH(bl: Bool, +S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32, +k: U32, +hb: {U32.is_lt(k, ((4 - (j .&. 3) : U32) .&. 3 : U32)) == bl : Bool}, +e: {(i .&. 3 : U32) == (j .&. 3 : U32) : U32}) -> {Gz.cp_al(Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j, k, Gz.pick(bl, k, ((4 - (j .&. 3) : U32) .&. 3 : U32))) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(U32.to_nat(k), S, i), T, j))} : Gz.Cp}:
  match bl:
    case True{}:
      ALK(S, T, i, j, k)
    case False{}:
      ALG(S, T, i, j, k, ((4 - (j .&. 3) : U32) .&. 3 : U32), hb, LG(i, j, e), LG(j, j, {==}))

def CI(al: Bool, +S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32, +k: U32, +hal: {U32.is_eq((i .&. 3 : U32), (j .&. 3 : U32)) == al : Bool}) -> {Gz.copy_if(al, Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j, k) == Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(pbt(L(U32.to_nat(k), S, i), T, j))} : Gz.Cp}:
  match al:
    case True{}:
      CH(U32.is_lt(k, ((4 - (j .&. 3) : U32) .&. 3 : U32)), S, T, i, j, k, {==}, Nt.ueq((i .&. 3 : U32), (j .&. 3 : U32), hal))
    case False{}:
      CB(U32.to_nat(k), S, T, i, j)

# Gz.copy is the byte-by-byte copy
def CPY(+S: Arr.D.BT, +T: Arr.D.BT, +i: U32, +j: U32, +k: U32) -> {Gz.copy(Gz.Cp{Arr.AR.toArr(S), Arr.AR.toArr(T)}, i, j, k) == Gz.Cp{Arr.AR.toArr(S), Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(S), []}, i)), Arr.AR.toArr(T), j)} : Gz.Cp}:
  -pb = Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(S), []}, i)), Arr.AR.toArr(T), j)
  Equal.trans(Gz.Cp, Gz.copy(cpt(S, T), i, j, k), cpt(S, pbt(L(U32.to_nat(k), S, i), T, j)), Gz.Cp{Arr.AR.toArr(S), pb},
    CI(U32.is_eq((i .&. 3 : U32), (j .&. 3 : U32)), S, T, i, j, k, {==}),
    Equal.sym(Gz.Cp, Gz.Cp{Arr.AR.toArr(S), pb}, cpt(S, pbt(L(U32.to_nat(k), S, i), T, j)), Equal.cong(Array<U32>, Gz.Cp, a => Gz.Cp{Arr.AR.toArr(S), a}, pb, Arr.AR.toArr(pbt(L(U32.to_nat(k), S, i), T, j)), RH(U32.to_nat(k), S, T, i, j))))
