# The chain's window copies (par/chain.bend's lw_loop): the last 32 KiB of a
# window of any bytes (os, latest first) in a fresh packed array.
# CUT: at least 32 KiB of bytes: the array is packr of their last 32 KiB.
# WIN: at most 32 KiB: packr of them over as many other bytes as are missing
# (where the source wraps round: what the window of a file's first bytes
# holds before it; no history reaches there).
# The source is any array with the bytes (BA), so a resolved region's lanes
# are one. Written by gen_lcut.py.
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/lzb.bend as Lb
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../byte-words/words.bend as Words
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/bits.bend as Bits
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/gget.bend as Gg
import ../chain.bend as Cn
import ./lres.bend as Rs
import ./ltab.bend as Tb
import ./lnext.bend as Nx
import ./lcrc.bend as Cr
import ./lchk.bend as Ck

# Powers of two as U32s
# ---------------------
# (2^15 and 2^32 are never unfolded: their lemmas are for any exponent)

def hot(n: Nat, k: Nat) -> Word(n):
  match n k:
    case 0n k:
      WNil{}
    case 1n+(+p) 0n:
      WCon{True{}, Word.zero(p)}
    case 1n+(+p) 1n+k:
      WCon{False{}, hot(p, k)}

def HV(n: Nat, k: Nat, +h: {Nat.is_lt(k, n) == True{} : Bool}) -> {Word.to_nat(n, hot(n, k)) == Arr.AR.P2(k) : Nat}:
  match n k:
    case 0n k:
      Nt.nolt0({Word.to_nat(0n, hot(0n, k)) == Arr.AR.P2(k) : Nat}, k, h)
    case 1n+(+p) 0n:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(p, Word.zero(p)), 0n, Arr.V.Val.zero(p))
    case 1n+(+p) 1n+(+k):
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, hot(p, k)), Arr.AR.P2(k), HV(p, k, h))

def H32(+k: Nat, +v: U32, +e: {U32{hot(32n, k)} == v : U32}, +h: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.to_nat(v) == Arr.AR.P2(k) : Nat}:
  %e : {U32.to_nat(_) == Arr.AR.P2(k) : Nat}
  Equal.trans(Nat, U32.to_nat(U32{hot(32n, k)}), Word.to_nat(32n, hot(32n, k)), Arr.AR.P2(k), Equal.sym(Nat, Word.to_nat(32n, hot(32n, k)), U32.to_nat(U32{hot(32n, k)}), Arr.BP.U.word(hot(32n, k))), HV(32n, k, h))

# Exported: the history's length and its words
def HIST() -> {U32.to_nat(Cn.hist()) == Arr.AR.P2(15n) : Nat}:
  H32(15n, Cn.hist(), {==}, {==})

def DBL(+k: Nat, +a: Nat, +b: Nat, +h: {a == Arr.AR.P2(k) : Nat}, +e: {Nat.double(a) == b : Nat}) -> {b == Arr.AR.P2(1n+k) : Nat}:
  Equal.trans(Nat, b, Nat.double(a), Arr.AR.P2(1n+k), Equal.sym(Nat, Nat.double(a), b, e), Equal.cong(Nat, Nat, z => Nat.double(z), a, Arr.AR.P2(k), h))

def HISTW() -> {8192n == Arr.AR.P2(13n) : Nat}:
  DBL(12n, 4096n, 8192n, DBL(11n, 2048n, 4096n, DBL(10n, 1024n, 2048n, {==}, {==}), {==}), {==})

def P2dd(+k: Nat) -> {Arr.AR.P2(2n+k) == Ob.dd(Arr.AR.P2(k)) : Nat}:
  {==}

# Bytes of words
# --------------

def PB(+x: Word(8n)) -> U32:
  By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n))

def pk4(i: Nat, +a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> Word(8n):
  match i:
    case 0n:
      a
    case 1n:
      b
    case 2n:
      c
    case 3n:
      d
    case 4n+i:
      a

def B4(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), i: Nat) -> {Lb.WB(By.b4(a, b, c, d), i) == pk4(i, a, b, c, d) : Word(8n)}:
  match a b c d:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WNil{}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}} WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7, WNil{}}}}}}}}} WCon{+d0, WCon{+d1, WCon{+d2, WCon{+d3, WCon{+d4, WCon{+d5, WCon{+d6, WCon{+d7, WNil{}}}}}}}}}:
      match i:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n:
          {==}
        case 3n:
          {==}
        case 4n+i:
          {==}

def PB255(+x: Word(8n)) -> {U32.and(PB(x), 255) == PB(x) : U32}:
  Equal.trans(U32, U32.and(PB(x), 255), PB(By.byte0(PB(x))), PB(x), Pk.mask.b4(PB(x)), Equal.cong(Word(8n), U32, z => PB(z), By.byte0(PB(x)), x, B4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n), 0n)))

def or0l(+x: U32) -> {U32.or(0, x) == x : U32}:
  Equal.trans(U32, U32.or(0, x), U32.or(x, 0), x, By.or_comm(0, x), Rd.or0(x))

# The word read at any byte
# -------------------------

def w2(+v: U32, +u: U32, +sh: U32) -> U32:
  U32.or(U32.shrn(v, U32.to_nat(sh)), U32.shln(U32.shln(u, U32.to_nat(U32.sub(24, sh))), 8n))

def lw(+y: Arr.D.BT, +s: U32) -> U32:
  w2(Arr.D.bt.get(y, U32.shrn(s, 2n)), Arr.D.bt.get(y, (U32.shrn(s, 2n) + 1 : U32)), U32.shln(U32.and(s, 3), 3n))

def GLE(+y: Arr.D.BT, +s: U32) -> {Words.le32_at(Arr.AR.toArr(y), s) == (Arr.AR.toArr(y), lw(y, s)) : Array<U32> & U32}:
  +Q = U32.shrn(s, 2n)
  +SH = U32.shln(U32.and(s, 3), 3n)
  +v = Arr.D.bt.get(y, Q)
  Equal.trans(Array<U32> & U32, Words.w4_lo(Array.get(U32, Arr.AR.toArr(y), Q), Q, SH), Words.w4_lo((Arr.AR.toArr(y), v), Q, SH), (Arr.AR.toArr(y), lw(y, s)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_lo(r, Q, SH), Array.get(U32, Arr.AR.toArr(y), Q), (Arr.AR.toArr(y), v), Gg.gget(y, Q)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_hi(r, U32.shrn(v, U32.to_nat(SH)), SH), Array.get(U32, Arr.AR.toArr(y), (Q + 1 : U32)), (Arr.AR.toArr(y), Arr.D.bt.get(y, (Q + 1 : U32))), Gg.gget(y, (Q + 1 : U32))))

# byte t of two words
def by2(t: Nat, +v: U32, +u: U32) -> Word(8n):
  match t:
    case 4n+t:
      Lb.WB(u, t)
    case t:
      Lb.WB(v, t)

# byte i of the word read at offset r is byte r + i of the two
def W2(r: Nat, i: Nat, +v: U32, +u: U32, +hr: {Nat.is_lt(r, 4n) == True{} : Bool}, +hi: {Nat.is_lt(i, 4n) == True{} : Bool}) -> {Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), i) == by2(Nat.add(r, i), v, u) : Word(8n)}:
  match r i:
    case 0n 0n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(0n), 3n)), 0n), Lb.WB(By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), 0n), by2(0n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 0n), w2(v, u, U32.shln(Pk.c4(0n), 3n)), By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), Lb.LVb(1n, t, 0n)),
        B4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), 0n))
    case 0n 1n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(0n), 3n)), 1n), Lb.WB(By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), 1n), by2(1n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 1n), w2(v, u, U32.shln(Pk.c4(0n), 3n)), By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), Lb.LVb(1n, t, 0n)),
        B4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), 1n))
    case 0n 2n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(0n), 3n)), 2n), Lb.WB(By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), 2n), by2(2n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 2n), w2(v, u, U32.shln(Pk.c4(0n), 3n)), By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), Lb.LVb(1n, t, 0n)),
        B4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), 2n))
    case 0n 3n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(0n), 3n)), 3n), Lb.WB(By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), 3n), by2(3n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 3n), w2(v, u, U32.shln(Pk.c4(0n), 3n)), By.b4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n)), Lb.LVb(1n, t, 0n)),
        B4(Lb.Bt(1n, t, 0n), Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), 3n))
    case 1n 0n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(1n), 3n)), 0n), Lb.WB(By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), 0n), by2(1n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 0n), w2(v, u, U32.shln(Pk.c4(1n), 3n)), By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), Lb.LVb(1n, t, 1n)),
        B4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), 0n))
    case 1n 1n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(1n), 3n)), 1n), Lb.WB(By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), 1n), by2(2n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 1n), w2(v, u, U32.shln(Pk.c4(1n), 3n)), By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), Lb.LVb(1n, t, 1n)),
        B4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), 1n))
    case 1n 2n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(1n), 3n)), 2n), Lb.WB(By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), 2n), by2(3n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 2n), w2(v, u, U32.shln(Pk.c4(1n), 3n)), By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), Lb.LVb(1n, t, 1n)),
        B4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), 2n))
    case 1n 3n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(1n), 3n)), 3n), Lb.WB(By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), 3n), by2(4n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 3n), w2(v, u, U32.shln(Pk.c4(1n), 3n)), By.b4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n)), Lb.LVb(1n, t, 1n)),
        B4(Lb.Bt(1n, t, 1n), Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), 3n))
    case 2n 0n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(2n), 3n)), 0n), Lb.WB(By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), 0n), by2(2n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 0n), w2(v, u, U32.shln(Pk.c4(2n), 3n)), By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), Lb.LVb(1n, t, 2n)),
        B4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), 0n))
    case 2n 1n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(2n), 3n)), 1n), Lb.WB(By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), 1n), by2(3n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 1n), w2(v, u, U32.shln(Pk.c4(2n), 3n)), By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), Lb.LVb(1n, t, 2n)),
        B4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), 1n))
    case 2n 2n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(2n), 3n)), 2n), Lb.WB(By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), 2n), by2(4n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 2n), w2(v, u, U32.shln(Pk.c4(2n), 3n)), By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), Lb.LVb(1n, t, 2n)),
        B4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), 2n))
    case 2n 3n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(2n), 3n)), 3n), Lb.WB(By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), 3n), by2(5n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 3n), w2(v, u, U32.shln(Pk.c4(2n), 3n)), By.b4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n)), Lb.LVb(1n, t, 2n)),
        B4(Lb.Bt(1n, t, 2n), Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), 3n))
    case 3n 0n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(3n), 3n)), 0n), Lb.WB(By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), 0n), by2(3n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 0n), w2(v, u, U32.shln(Pk.c4(3n), 3n)), By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), Lb.LVb(1n, t, 3n)),
        B4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n), 0n))
    case 3n 1n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(3n), 3n)), 1n), Lb.WB(By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), 1n), by2(4n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 1n), w2(v, u, U32.shln(Pk.c4(3n), 3n)), By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), Lb.LVb(1n, t, 3n)),
        B4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n), 1n))
    case 3n 2n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(3n), 3n)), 2n), Lb.WB(By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), 2n), by2(5n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 2n), w2(v, u, U32.shln(Pk.c4(3n), 3n)), By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), Lb.LVb(1n, t, 3n)),
        B4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n), 2n))
    case 3n 3n:
      +t : Arr.D.BT = Arr.BTN{Arr.BTL{v}, Arr.BTL{u}}
      Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(3n), 3n)), 3n), Lb.WB(By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), 3n), by2(6n, v, u),
        Equal.cong(U32, Word(8n), z => Lb.WB(z, 3n), w2(v, u, U32.shln(Pk.c4(3n), 3n)), By.b4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n)), Lb.LVb(1n, t, 3n)),
        B4(Lb.Bt(1n, t, 3n), Lb.Bt(1n, t, 4n), Lb.Bt(1n, t, 5n), Lb.Bt(1n, t, 6n), 3n))
    case 4n+r i:
      Nt.nolt0({Lb.WB(w2(v, u, U32.shln(Pk.c4(4n+r), 3n)), i) == by2(Nat.add(4n+r, i), v, u) : Word(8n)}, r, hr)
    case r 4n+i:
      Nt.nolt0({Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), 4n+i) == by2(Nat.add(r, 4n+i), v, u) : Word(8n)}, i, hi)

# Bytes of the mirror tree
# ------------------------

def q4m(m: Nat, +R: Nat, +h: {Nat.is_lt(m, 4n) == True{} : Bool}) -> {Pk.q4(Nat.add(m, Ob.dd(R))) == R : Nat}:
  match m:
    case 0n:
      Pk.q4.c0(R)
    case 1n:
      Pk.q4.c1(R)
    case 2n:
      Pk.q4.c2(R)
    case 3n:
      Pk.q4.c3(R)
    case 4n+m:
      Nt.nolt0({Pk.q4(Nat.add(4n+m, Ob.dd(R))) == R : Nat}, m, h)

def r4m(m: Nat, +R: Nat, +h: {Nat.is_lt(m, 4n) == True{} : Bool}) -> {Pk.r4(Nat.add(m, Ob.dd(R))) == m : Nat}:
  match m:
    case 0n:
      Pk.r4.c0(R)
    case 1n:
      Pk.r4.c1(R)
    case 2n:
      Pk.r4.c2(R)
    case 3n:
      Pk.r4.c3(R)
    case 4n+m:
      Nt.nolt0({Pk.r4(Nat.add(4n+m, Ob.dd(R))) == 4n+m : Nat}, m, h)

# byte m of word R
def BQ(+e: Nat, +y: Arr.D.BT, +m: Nat, +R: Nat, +h: {Nat.is_lt(m, 4n) == True{} : Bool}, +K: Nat, +eK: {K == Nat.add(m, Ob.dd(R)) : Nat}) -> {Lb.Bt(e, y, K) == Lb.WB(Arr.AR.A.at(e, y, R), m) : Word(8n)}:
  Equal.trans(Word(8n), Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, R), Pk.r4(K)), Lb.WB(Arr.AR.A.at(e, y, R), m),
    Equal.cong(Nat, Word(8n), z => Lb.WB(Arr.AR.A.at(e, y, z), Pk.r4(K)), Pk.q4(K), R, Equal.trans(Nat, Pk.q4(K), Pk.q4(Nat.add(m, Ob.dd(R))), R, Equal.cong(Nat, Nat, z => Pk.q4(z), K, Nat.add(m, Ob.dd(R)), eK), q4m(m, R, h))),
    Equal.cong(Nat, Word(8n), z => Lb.WB(Arr.AR.A.at(e, y, R), z), Pk.r4(K), m, Equal.trans(Nat, Pk.r4(K), Pk.r4(Nat.add(m, Ob.dd(R))), m, Equal.cong(Nat, Nat, z => Pk.r4(z), K, Nat.add(m, Ob.dd(R)), eK), r4m(m, R, h))))

# its word is in the array
def BR.lt(+e: Nat, +m: Nat, +R: Nat, +h: {Nat.is_lt(m, 4n) == True{} : Bool}, +K: Nat, +eK: {K == Nat.add(m, Ob.dd(R)) : Nat}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}) -> {Nat.is_lt(R, Arr.AR.P2(e)) == True{} : Bool}:
  Nt.lt.rw(R, Pk.q4(K), Arr.AR.P2(e), Equal.trans(Nat, R, Pk.q4(Nat.add(m, Ob.dd(R))), Pk.q4(K), Equal.sym(Nat, Pk.q4(Nat.add(m, Ob.dd(R))), R, q4m(m, R, h)), Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(m, Ob.dd(R)), K, Equal.sym(Nat, K, Nat.add(m, Ob.dd(R)), eK))), Pk.q4.lt(K, Arr.AR.P2(e), hK))

def szv(r: Array<U32> & U32) -> U32:
  match r:
    case (a, v):
      v

def SZ(+e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}) -> {Arr.D.bt.size(y) == Arr.AR.A.pow(e) : U32}:
  Equal.trans(U32, Arr.D.bt.size(y), szv(Array.size(U32, Arr.AR.toArr(y))), Arr.AR.A.pow(e),
    Equal.sym(U32, szv(Array.size(U32, Arr.AR.toArr(y))), Arr.D.bt.size(y), Equal.cong(Array<U32> & U32, U32, r => szv(r), Array.size(U32, Arr.AR.toArr(y)), (Arr.AR.toArr(y), Arr.D.bt.size(y)), Gg.gsize(y))),
    Equal.cong(Array<U32> & U32, U32, r => szv(r), Array.size(U32, Arr.AR.toArr(y)), (Arr.AR.toArr(y), Arr.AR.A.pow(e)), Arr.AR.size.perfect(e, y, hy)))

# 2^30 is index 0 of any array of at most 2^29 words
def POW0(e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}) -> {U32.and(1073741824, U32.sub(Arr.AR.A.pow(e), 1)) == U32.and(0, U32.sub(Arr.AR.A.pow(e), 1)) : U32}:
  match e:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n+e:
      Nt.nolt0({U32.and(1073741824, U32.sub(Arr.AR.A.pow(30n+e), 1)) == U32.and(0, U32.sub(Arr.AR.A.pow(30n+e), 1)) : U32}, e, h2)

def gj(+y: Arr.D.BT, +n: U32, +j: U32) -> U32:
  Arr.D.bt.get.go(y, n, j, U32.is_lt(j, U32.shr(n)))

def WRAP0(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: U32, +hi: {U32.to_nat(i) == Arr.AR.P2(30n) : Nat}) -> {Arr.D.bt.get(y, i) == Arr.AR.A.at(e, y, 0n) : U32}:
  +ei = Nt.uinj(i, 1073741824, Equal.trans(Nat, U32.to_nat(i), Arr.AR.P2(30n), U32.to_nat(1073741824), hi, Equal.sym(Nat, U32.to_nat(1073741824), Arr.AR.P2(30n), H32(30n, 1073741824, {==}, {==}))))
  +n = Arr.D.bt.size(y)
  +esz = SZ(e, y, hy)
  +m0 : {U32.and(1073741824, U32.sub(n, 1)) == U32.and(0, U32.sub(n, 1)) : U32} = (%Equal.sym(U32, n, Arr.AR.A.pow(e), esz) : {U32.and(1073741824, U32.sub(_, 1)) == U32.and(0, U32.sub(_, 1)) : U32}; POW0(e, h2))
  Equal.trans(U32, Arr.D.bt.get(y, i), Arr.D.bt.get(y, 0), Arr.AR.A.at(e, y, 0n),
    Equal.trans(U32, Arr.D.bt.get(y, i), Arr.D.bt.get(y, 1073741824), Arr.D.bt.get(y, 0), Equal.cong(U32, U32, z => Arr.D.bt.get(y, z), i, 1073741824, ei),
      Equal.cong(U32, U32, j => gj(y, n, j), U32.and(1073741824, U32.sub(n, 1)), U32.and(0, U32.sub(n, 1)), m0)),
    Ck.GAT(e, Nt.lt.k(2n, e, 32n, h2), y, hy, 0, 0n, {==}, Arr.AR.p2.pos(e)))

# Where a read wraps round 2^32
# -----------------------------

def cm(c: Bool, +M: Nat) -> Nat:
  match c:
    case True{}:
      M
    case False{}:
      0n

# m + 4 R is below 4 V for R below V
def below(+m: Nat, +R: Nat, +V: Nat, +h: {Nat.is_lt(m, 4n) == True{} : Bool}, +hR: {Nat.is_lt(R, V) == True{} : Bool}) -> {Nat.is_lt(Nat.add(m, Ob.dd(R)), Ob.dd(V)) == True{} : Bool}:
  Nt.lt.le2(Nat.add(m, Ob.dd(R)), Nat.add(4n, Ob.dd(R)), Ob.dd(V), Rd.add.lt(m, Ob.dd(R), 4n, h), Nt.DM(Nat.double(1n+R), Nat.double(V), Nt.DM(1n+R, V, hR)))

# byte m of the word below the wrap
def LO(c: Bool, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +M: Nat, +V: Nat, +hM: {Ob.dd(V) == M : Nat}, +hQ: {Nat.is_lt(Q, V) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, 4n) == True{} : Bool}, +K: Nat, +hJ: {Nat.add(m, Ob.dd(Q)) == Nat.add(K, cm(c, M)) : Nat}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}) -> {Lb.WB(Arr.D.bt.get(y, q), m) == Lb.Bt(e, y, K) : Word(8n)}:
  match c:
    case True{}:
      +X = Nat.add(m, Ob.dd(Q))
      Arr.V.Wrap.no({Lb.WB(Arr.D.bt.get(y, q), m) == Lb.Bt(e, y, K) : Word(8n)}, K, M, X, Equal.sym(Nat, X, Nat.add(K, M), hJ), (%hM : {Nat.is_lt(X, _) == True{} : Bool}; below(m, Q, V, hm, hQ)))
    case False{}:
      +eK = Equal.trans(Nat, K, Nat.add(K, 0n), Nat.add(m, Ob.dd(Q)), Equal.sym(Nat, Nat.add(K, 0n), K, Rs.ad0(K)), Equal.sym(Nat, Nat.add(m, Ob.dd(Q)), Nat.add(K, 0n), hJ))
      +g = Ck.GAT(e, Nt.lt.k(2n, e, 32n, h2), y, hy, q, Q, hq, BR.lt(e, m, Q, hm, K, eK, hK))
      Equal.trans(Word(8n), Lb.WB(Arr.D.bt.get(y, q), m), Lb.WB(Arr.AR.A.at(e, y, Q), m), Lb.Bt(e, y, K), Equal.cong(U32, Word(8n), z => Lb.WB(z, m), Arr.D.bt.get(y, q), Arr.AR.A.at(e, y, Q), g), Equal.sym(Word(8n), Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, Q), m), BQ(e, y, m, Q, hm, K, eK)))

# byte m of the next word, wrapped: the array's first
def HI.w(g: Bool, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +hVU: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hM: {Ob.dd(V) == M : Nat}, +hQ: {Nat.is_lt(Q, V) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, 4n) == True{} : Bool}, +K: Nat, +hJ: {Nat.add(m, Ob.dd(1n+Q)) == Nat.add(K, M) : Nat}, +hg: {Nat.is_lt(1n+Q, V) == g : Bool}) -> {Lb.WB(Arr.D.bt.get(y, (q + 1 : U32)), m) == Lb.Bt(e, y, K) : Word(8n)}:
  match g:
    case True{}:
      +X = Nat.add(m, Ob.dd(1n+Q))
      Arr.V.Wrap.no({Lb.WB(Arr.D.bt.get(y, (q + 1 : U32)), m) == Lb.Bt(e, y, K) : Word(8n)}, K, M, X, Equal.sym(Nat, X, Nat.add(K, M), hJ), (%hM : {Nat.is_lt(X, _) == True{} : Bool}; below(m, 1n+Q, V, hm, hg)))
    case False{}:
      +eQ = Nt.antisym(1n+Q, V, hg, Nt.le.nlt(1n+Q, V, hQ))
      +mK : {m == K : Nat} = Arr.V.Cancel(M, m, K, Equal.trans(Nat, Nat.add(M, m), Nat.add(m, M), Nat.add(M, K), Nt.add.comm(M, m),
    Equal.trans(Nat, Nat.add(m, M), Nat.add(m, Ob.dd(V)), Nat.add(M, K), Equal.cong(Nat, Nat, z => Nat.add(m, z), M, Ob.dd(V), Equal.sym(Nat, Ob.dd(V), M, hM)),
    Equal.trans(Nat, Nat.add(m, Ob.dd(V)), Nat.add(m, Ob.dd(1n+Q)), Nat.add(M, K), Equal.cong(Nat, Nat, z => Nat.add(m, Ob.dd(z)), V, 1n+Q, Equal.sym(Nat, 1n+Q, V, eQ)),
    Equal.trans(Nat, Nat.add(m, Ob.dd(1n+Q)), Nat.add(K, M), Nat.add(M, K), hJ,
    Nt.add.comm(K, M))))))
      +hi = Equal.trans(Nat, U32.to_nat((q + 1 : U32)), 1n+Q, Arr.AR.P2(30n), Nt.succ.gen(q, Q, hq, Nt.lt.rw(1n+Q, V, Arr.C4.Nat.up(32n, 1n), eQ, hVU)), Equal.trans(Nat, 1n+Q, V, Arr.AR.P2(30n), eQ, Equal.sym(Nat, Arr.AR.P2(30n), V, eV)))
      Equal.trans(Word(8n), Lb.WB(Arr.D.bt.get(y, (q + 1 : U32)), m), Lb.WB(Arr.AR.A.at(e, y, 0n), m), Lb.Bt(e, y, K), Equal.cong(U32, Word(8n), z => Lb.WB(z, m), Arr.D.bt.get(y, (q + 1 : U32)), Arr.AR.A.at(e, y, 0n), WRAP0(e, h2, y, hy, (q + 1 : U32), hi)),
        Equal.sym(Word(8n), Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, 0n), m), BQ(e, y, m, 0n, hm, K, Equal.trans(Nat, K, m, Nat.add(m, 0n), Equal.sym(Nat, m, K, mK), Equal.sym(Nat, Nat.add(m, 0n), m, Rs.ad0(m))))))

def HI(c: Bool, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +hVU: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hM: {Ob.dd(V) == M : Nat}, +hQ: {Nat.is_lt(Q, V) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, 4n) == True{} : Bool}, +K: Nat, +hJ: {Nat.add(m, Ob.dd(1n+Q)) == Nat.add(K, cm(c, M)) : Nat}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}) -> {Lb.WB(Arr.D.bt.get(y, (q + 1 : U32)), m) == Lb.Bt(e, y, K) : Word(8n)}:
  match c:
    case True{}:
      HI.w(Nat.is_lt(1n+Q, V), e, h2, y, hy, q, Q, hq, M, V, eV, hVU, hM, hQ, m, hm, K, hJ, {==})
    case False{}:
      +eK = Equal.trans(Nat, K, Nat.add(K, 0n), Nat.add(m, Ob.dd(1n+Q)), Equal.sym(Nat, Nat.add(K, 0n), K, Rs.ad0(K)), Equal.sym(Nat, Nat.add(m, Ob.dd(1n+Q)), Nat.add(K, 0n), hJ))
      +l = BR.lt(e, m, 1n+Q, hm, K, eK, hK)
      +hs = Nt.succ.gen(q, Q, hq, Arr.BP.lt.trans(1n+Q, Arr.AR.P2(e), Arr.C4.Nat.up(32n, 1n), l, Nt.p2up(e, 32n, Nt.lt.k(2n, e, 32n, h2))))
      +g = Ck.GAT(e, Nt.lt.k(2n, e, 32n, h2), y, hy, (q + 1 : U32), 1n+Q, hs, l)
      Equal.trans(Word(8n), Lb.WB(Arr.D.bt.get(y, (q + 1 : U32)), m), Lb.WB(Arr.AR.A.at(e, y, 1n+Q), m), Lb.Bt(e, y, K), Equal.cong(U32, Word(8n), z => Lb.WB(z, m), Arr.D.bt.get(y, (q + 1 : U32)), Arr.AR.A.at(e, y, 1n+Q), g), Equal.sym(Word(8n), Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, 1n+Q), m), BQ(e, y, m, 1n+Q, hm, K, eK)))

# byte t of the two words from word Q on
def TWO(t: Nat, +ht: {Nat.is_lt(t, 8n) == True{} : Bool}, +c: Bool, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +hVU: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hM: {Ob.dd(V) == M : Nat}, +hQ: {Nat.is_lt(Q, V) == True{} : Bool}, +K: Nat, +hJ: {Nat.add(t, Ob.dd(Q)) == Nat.add(K, cm(c, M)) : Nat}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}) -> {by2(t, Arr.D.bt.get(y, q), Arr.D.bt.get(y, (q + 1 : U32))) == Lb.Bt(e, y, K) : Word(8n)}:
  match t:
    case 0n:
      LO(c, e, h2, y, hy, q, Q, hq, M, V, hM, hQ, 0n, {==}, K, hJ, hK)
    case 1n:
      LO(c, e, h2, y, hy, q, Q, hq, M, V, hM, hQ, 1n, {==}, K, hJ, hK)
    case 2n:
      LO(c, e, h2, y, hy, q, Q, hq, M, V, hM, hQ, 2n, {==}, K, hJ, hK)
    case 3n:
      LO(c, e, h2, y, hy, q, Q, hq, M, V, hM, hQ, 3n, {==}, K, hJ, hK)
    case 4n+(+m):
      HI(c, e, h2, y, hy, q, Q, hq, M, V, eV, hVU, hM, hQ, m, ht, K, Equal.trans(Nat, Nat.add(m, 4n+Ob.dd(Q)), 4n+Nat.add(m, Ob.dd(Q)), Nat.add(K, cm(c, M)), Lb.add4(m, Ob.dd(Q)), hJ), hK)

def UP2(+n: Nat) -> {Arr.C4.Nat.up(2n+n, 1n) == Ob.dd(Arr.AR.P2(n)) : Nat}:
  {==}

# (r + i) + d is i + (r + d)
def SW3(+r: Nat, +i: Nat, +d: Nat) -> {Nat.add(Nat.add(r, i), d) == Nat.add(i, Nat.add(r, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(r, i), d), Nat.add(Nat.add(i, r), d), Nat.add(i, Nat.add(r, d)), Equal.cong(Nat, Nat, z => Nat.add(z, d), Nat.add(r, i), Nat.add(i, r), Nt.add.comm(r, i)), Arr.C4.Nat.add_assoc(i, r, d))

# Exported: byte i of the word read at byte s is the array's byte K, K the
# sum s + i or that less 2^32
def WK(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +s: U32, +i: Nat, +hi: {Nat.is_lt(i, 4n) == True{} : Bool}, +K: Nat, +c: Bool, +hJ: {Nat.add(U32.to_nat(s), i) == Nat.add(K, cm(c, M)) : Nat}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}) -> {Lb.WB(lw(y, s), i) == Lb.Bt(e, y, K) : Word(8n)}:
  +S = U32.to_nat(s)
  +Q = Pk.q4(S)
  +r = Pk.r4(S)
  +q = U32.shrn(s, 2n)
  +hM = Equal.trans(Nat, Ob.dd(V), Arr.C4.Nat.up(32n, 1n), M, Equal.trans(Nat, Ob.dd(V), Ob.dd(Arr.AR.P2(30n)), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => Ob.dd(z), V, Arr.AR.P2(30n), Equal.sym(Nat, Arr.AR.P2(30n), V, eV)), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), Ob.dd(Arr.AR.P2(30n)), UP2(30n))), eM)
  +hS : {Nat.is_lt(S, Ob.dd(V)) == True{} : Bool} = (%Equal.sym(Nat, Ob.dd(V), M, hM) : {Nat.is_lt(S, _) == True{} : Bool}; (%eM : {Nat.is_lt(S, _) == True{} : Bool}; Nt.u.val(s)))
  +hQ = Pk.q4.lt(S, V, hS)
  +hVU : {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool} = (%eV : {Nat.is_lt(_, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}; Nt.p2up(30n, 32n, {==}))
  +hr = Pk.r4.lt(S)
  +eJ = Equal.trans(Nat, Nat.add(Nat.add(r, i), Ob.dd(Q)), Nat.add(i, Nat.add(r, Ob.dd(Q))), Nat.add(K, cm(c, M)), SW3(r, i, Ob.dd(Q)),
    Equal.trans(Nat, Nat.add(i, Nat.add(r, Ob.dd(Q))), Nat.add(i, S), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(i, z), Nat.add(r, Ob.dd(Q)), S, Equal.sym(Nat, S, Nat.add(r, Ob.dd(Q)), Lb.dec4(S))),
    Equal.trans(Nat, Nat.add(i, S), Nat.add(S, i), Nat.add(K, cm(c, M)), Nt.add.comm(i, S),
    hJ)))
  +v = Arr.D.bt.get(y, q)
  +u = Arr.D.bt.get(y, (q + 1 : U32))
  Equal.trans(Word(8n), Lb.WB(lw(y, s), i), Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), i), Lb.Bt(e, y, K), Equal.cong(U32, Word(8n), z => Lb.WB(w2(v, u, U32.shln(z, 3n)), i), U32.and(s, 3), Pk.c4(r), Pk.idx.r(s)),
    Equal.trans(Word(8n), Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), i), by2(Nat.add(r, i), v, u), Lb.Bt(e, y, K), W2(r, i, v, u, hr, hi),
      TWO(Nat.add(r, i), Nt.lt.add2(r, 4n, i, 4n, hr, Nt.lt.le1(i, 4n, hi)), c, e, h2, y, hy, q, Q, Pk.idx.q(s), M, V, eV, hVU, hM, hQ, K, eJ, hK)))

# The copy
# --------

# a word's four bytes, the last first
def T4(+v: U32) -> List<&2, U32>:
  Con{PB(By.byte3(v)), Con{PB(By.byte2(v)), Con{PB(By.byte1(v)), Con{PB(By.byte0(v)), []}}}}

# the bytes of n words read from byte s on, before acc
def EXT(n: Nat, +y: Arr.D.BT, +s: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n+p:
      EXT(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc))

def EXT.app(n: Nat, +y: Arr.D.BT, +s: U32, +acc: List<&2, U32>) -> {EXT(n, y, s, acc) == Lk.lapp(EXT(n, y, s, []), acc) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +t = T4(lw(y, s))
      +s2 = (s + 4 : U32)
      Equal.trans(List<&2, U32>, EXT(p, y, s2, Lk.lapp(t, acc)), Lk.lapp(EXT(p, y, s2, []), Lk.lapp(t, acc)), Lk.lapp(EXT(p, y, s2, t), acc), EXT.app(p, y, s2, Lk.lapp(t, acc)),
        Equal.trans(List<&2, U32>, Lk.lapp(EXT(p, y, s2, []), Lk.lapp(t, acc)), Lk.lapp(Lk.lapp(EXT(p, y, s2, []), t), acc), Lk.lapp(EXT(p, y, s2, t), acc), Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(EXT(p, y, s2, []), t), acc), Lk.lapp(EXT(p, y, s2, []), Lk.lapp(t, acc)), Lk.lapp.assoc(EXT(p, y, s2, []), t, acc)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(z, acc), Lk.lapp(EXT(p, y, s2, []), t), EXT(p, y, s2, t), Equal.sym(List<&2, U32>, EXT(p, y, s2, t), Lk.lapp(EXT(p, y, s2, []), t), EXT.app(p, y, s2, t)))))

def EXT.len(n: Nat, +y: Arr.D.BT, +s: U32, +acc: List<&2, U32>) -> {Pk.lenn(EXT(n, y, s, acc)) == Nat.add(Ob.dd(n), Pk.lenn(acc)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Pk.lenn(EXT(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc))), Nat.add(Ob.dd(p), 4n+Pk.lenn(acc)), 4n+Nat.add(Ob.dd(p), Pk.lenn(acc)), EXT.len(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc)), Lb.add4(Ob.dd(p), Pk.lenn(acc)))

# one word stored
def STW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +acc: List<&2, U32>, +q: Nat, +hn: {Pk.lenn(acc) == Ob.dd(q) : Nat}, +i: U32, +hi: {U32.to_nat(i) == q : Nat}, +hq: {Nat.is_lt(q, Arr.AR.P2(d)) == True{} : Bool}, +v: U32) -> {Array.set(U32, Arr.AR.toArr(Pk.packr(d, acc)), i, v) == Arr.AR.toArr(Pk.packr(d, Lk.lapp(T4(v), acc))) : Array<U32>}:
  +t = Pk.packr(d, acc)
  +b0 = By.byte0(v)
  +b1 = By.byte1(v)
  +b2 = By.byte2(v)
  +b3 = By.byte3(v)
  +ew = Equal.trans(U32, U32.or(Arr.AR.A.at(d, t, q), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))), U32.or(0, By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))), v, Equal.cong(U32, U32, z => U32.or(z, By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))), Arr.AR.A.at(d, t, q), 0, Fo.wz(d, acc, q, hq, Nt.le.rw(Pk.lenn(acc), Ob.dd(q), Ob.dd(q), hn, Nt.le.refl(Ob.dd(q))))),
    Equal.trans(U32, U32.or(0, By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))), v, or0l(By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))),
    Equal.trans(U32, By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))), By.b4(b0, By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))), v, Equal.cong(Word(8n), U32, z => By.b4(z, By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))), By.byte0(PB(b0)), b0, B4(b0, Word.zero(8n), Word.zero(8n), Word.zero(8n), 0n)),
    Equal.trans(U32, By.b4(b0, By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))), By.b4(b0, b1, By.byte0(PB(b2)), By.byte0(PB(b3))), v, Equal.cong(Word(8n), U32, z => By.b4(b0, z, By.byte0(PB(b2)), By.byte0(PB(b3))), By.byte0(PB(b1)), b1, B4(b1, Word.zero(8n), Word.zero(8n), Word.zero(8n), 0n)),
    Equal.trans(U32, By.b4(b0, b1, By.byte0(PB(b2)), By.byte0(PB(b3))), By.b4(b0, b1, b2, By.byte0(PB(b3))), v, Equal.cong(Word(8n), U32, z => By.b4(b0, b1, z, By.byte0(PB(b3))), By.byte0(PB(b2)), b2, B4(b2, Word.zero(8n), Word.zero(8n), Word.zero(8n), 0n)),
    Equal.trans(U32, By.b4(b0, b1, b2, By.byte0(PB(b3))), By.b4(b0, b1, b2, b3), v, Equal.cong(Word(8n), U32, z => By.b4(b0, b1, b2, z), By.byte0(PB(b3)), b3, B4(b3, Word.zero(8n), Word.zero(8n), Word.zero(8n), 0n)),
    Equal.sym(U32, v, By.b4(b0, b1, b2, b3), By.split(v))))))))
  +e1 = Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, Pk.packr.perf(d, acc), hd, i, v, Nt.lt.rw(U32.to_nat(i), q, Arr.AR.P2(d), hi, hq))
  +e2 = Fo.PW0(d, acc, q, hq, hn, PB(b0), PB(b1), PB(b2), PB(b3))
  +e3 = Equal.trans(Arr.D.BT, Arr.AR.A.put(d, t, U32.to_nat(i), v), Arr.AR.A.put(d, t, q, v), Pk.packr(d, Lk.lapp(T4(v), acc)), Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(d, t, z, v), U32.to_nat(i), q, hi),
    Equal.sym(Arr.D.BT, Pk.packr(d, Lk.lapp(T4(v), acc)), Arr.AR.A.put(d, t, q, v), Equal.trans(Arr.D.BT, Pk.packr(d, Lk.lapp(T4(v), acc)), Arr.AR.A.put(d, t, q, U32.or(Arr.AR.A.at(d, t, q), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))))), Arr.AR.A.put(d, t, q, v), e2,
      Equal.cong(U32, Arr.D.BT, z => Arr.AR.A.put(d, t, q, z), U32.or(Arr.AR.A.at(d, t, q), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))), v, ew))))
  Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, v), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(i), v)), Arr.AR.toArr(Pk.packr(d, Lk.lapp(T4(v), acc))), e1, Equal.cong(Arr.D.BT, Array<U32>, z => Arr.AR.toArr(z), Arr.AR.A.put(d, t, U32.to_nat(i), v), Pk.packr(d, Lk.lapp(T4(v), acc)), e3))

# Exported: the loop's result, whatever the source
def LOOP(n: Nat, +y: Arr.D.BT, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +s: U32, +i: U32, +acc: List<&2, U32>, +q: Nat, +hn: {Pk.lenn(acc) == Ob.dd(q) : Nat}, +hi: {U32.to_nat(i) == q : Nat}, +hq: {Nat.is_lt(Nat.add(n, q), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, acc))}, s, i) == W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, acc)))} : W.Cw}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +v = lw(y, s)
      +a2 = Lk.lapp(T4(v), acc)
      +hq1 : {Nat.is_lt(Nat.add(p, q), Arr.AR.P2(d)) == True{} : Bool} = hq
      +hqp = Nt.lt.k(p, q, Arr.AR.P2(d), hq1)
      +hq2 = Nt.le.rw(Nat.add(p, 1n+q), 1n+Nat.add(p, q), Arr.AR.P2(d), Arr.C4.Nat.add_succ(p, q), hq1)
      +hi2 = Nt.succ.gen(i, q, hi, Nt.lelt(1n+q, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hqp, Nt.p2up(d, 32n, hd)))
      Equal.trans(W.Cw, Cn.lw_loop(p, Cn.lw_put(Words.le32_at(Arr.AR.toArr(y), s), Arr.AR.toArr(Pk.packr(d, acc)), i), (s + 4 : U32), (i + 1 : U32)), Cn.lw_loop(p, W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, a2))}, (s + 4 : U32), (i + 1 : U32)), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(p, y, (s + 4 : U32), a2)))},
        Equal.cong(W.Cw, W.Cw, k => Cn.lw_loop(p, k, (s + 4 : U32), (i + 1 : U32)), Cn.lw_put(Words.le32_at(Arr.AR.toArr(y), s), Arr.AR.toArr(Pk.packr(d, acc)), i), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, a2))},
          Equal.trans(W.Cw, Cn.lw_put(Words.le32_at(Arr.AR.toArr(y), s), Arr.AR.toArr(Pk.packr(d, acc)), i), W.Cw{Arr.AR.toArr(y), Array.set(U32, Arr.AR.toArr(Pk.packr(d, acc)), i, v)}, W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, a2))},
            Equal.cong(Array<U32> & U32, W.Cw, r => Cn.lw_put(r, Arr.AR.toArr(Pk.packr(d, acc)), i), Words.le32_at(Arr.AR.toArr(y), s), (Arr.AR.toArr(y), v), GLE(y, s)),
            Equal.cong(Array<U32>, W.Cw, a => W.Cw{Arr.AR.toArr(y), a}, Array.set(U32, Arr.AR.toArr(Pk.packr(d, acc)), i, v), Arr.AR.toArr(Pk.packr(d, a2)), STW(d, hd, acc, q, hn, i, hi, hqp, v)))),
        LOOP(p, y, d, hd, (s + 4 : U32), (i + 1 : U32), a2, 1n+q, Equal.cong(Nat, Nat, z => 4n+z, Pk.lenn(acc), Ob.dd(q), hn), hi2, hq2))

# The copy's bytes
# ----------------

def UADD.w(+x: Word(32n), +y: Word(32n)) -> Sigma<&2, &2, Bool, k => {Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})) : Nat}>:
  +k = Arr.C4.Word.carry(32n, x, y, False{})
  (k, Equal.trans(Nat, Nat.add(U32.to_nat(U32{Word.add(32n, x, y)}), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))), Nat.add(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})), 0n), Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})),
    (%Arr.BP.U.word(Word.add(32n, x, y)) : {Nat.add(_, Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})), 0n) : Nat};
     %Arr.BP.U.word(x) : {Nat.add(Word.to_nat(32n, Word.add(32n, x, y)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(Nat.add(_, U32.to_nat(U32{y})), 0n) : Nat};
     %Arr.BP.U.word(y) : {Nat.add(Word.to_nat(32n, Word.add(32n, x, y)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(Nat.add(Word.to_nat(32n, x), _), 0n) : Nat};
     Arr.C4.Word.adc.val(32n, x, y, False{})),
    Rs.ad0(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})))))

def UADD(+a: U32, +b: U32) -> Sigma<&2, &2, Bool, k => {Nat.add(U32.to_nat(U32.add(a, b)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}>:
  match a b:
    case U32{+x} U32{+y}:
      UADD.w(x, y)

def upcm(k: Bool, +n: Nat, +M: Nat, +hM: {Arr.C4.Nat.up(n, 1n) == M : Nat}) -> {Arr.C4.Nat.up(n, Arr.C4.Bit(k)) == cm(k, M) : Nat}:
  match k:
    case True{}:
      hM
    case False{}:
      Arr.V.Up.zero(n)

def MODJ.c(c: Bool, +M: Nat, +S2: Nat, +j: Nat, +K: Nat, +hKM: {Nat.is_lt(K, M) == True{} : Bool}, +e: {Nat.add(Nat.add(S2, j), M) == Nat.add(K, cm(c, M)) : Nat}) -> Sigma<&2, &2, Bool, c2 => {Nat.add(S2, j) == Nat.add(K, cm(c2, M)) : Nat}>:
  match c:
    case True{}:
      +X = Nat.add(S2, j)
      (False{}, Equal.trans(Nat, X, K, Nat.add(K, 0n), Arr.V.Cancel(M, X, K, Equal.trans(Nat, Nat.add(M, X), Nat.add(X, M), Nat.add(M, K), Nt.add.comm(M, X), Equal.trans(Nat, Nat.add(X, M), Nat.add(K, M), Nat.add(M, K), e, Nt.add.comm(K, M)))), Equal.sym(Nat, Nat.add(K, 0n), K, Rs.ad0(K))))
    case False{}:
      +X = Nat.add(S2, j)
      Arr.V.Wrap.no(Sigma<&2, &2, Bool, c2 => {Nat.add(S2, j) == Nat.add(K, cm(c2, M)) : Nat}>, X, M, K, Equal.trans(Nat, Nat.add(X, M), Nat.add(K, 0n), K, e, Rs.ad0(K)), hKM)

# 4 further on
def MODJ(k: Bool, c: Bool, +M: Nat, +S: Nat, +S2: Nat, +j: Nat, +K: Nat, +hKM: {Nat.is_lt(K, M) == True{} : Bool}, +e2: {Nat.add(S2, cm(k, M)) == Nat.add(S, 4n) : Nat}, +hJ: {Nat.add(S, 4n+j) == Nat.add(K, cm(c, M)) : Nat}) -> Sigma<&2, &2, Bool, c2 => {Nat.add(S2, j) == Nat.add(K, cm(c2, M)) : Nat}>:
  match k c:
    case False{} +c:
      (c, Equal.trans(Nat, Nat.add(S2, j), Nat.add(Nat.add(S2, 0n), j), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(z, j), S2, Nat.add(S2, 0n), Equal.sym(Nat, Nat.add(S2, 0n), S2, Rs.ad0(S2))),
    Equal.trans(Nat, Nat.add(Nat.add(S2, 0n), j), Nat.add(Nat.add(S, 4n), j), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(z, j), Nat.add(S2, 0n), Nat.add(S, 4n), e2),
    Equal.trans(Nat, Nat.add(Nat.add(S, 4n), j), Nat.add(S, 4n+j), Nat.add(K, cm(c, M)), Arr.C4.Nat.add_assoc(S, 4n, j),
    hJ))))
    case True{} +c:
      +X = Nat.add(S2, j)
      +e3 = Equal.trans(Nat, Nat.add(X, M), Nat.add(S2, Nat.add(j, M)), Nat.add(K, cm(c, M)), Arr.C4.Nat.add_assoc(S2, j, M),
    Equal.trans(Nat, Nat.add(S2, Nat.add(j, M)), Nat.add(S2, Nat.add(M, j)), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(S2, z), Nat.add(j, M), Nat.add(M, j), Nt.add.comm(j, M)),
    Equal.trans(Nat, Nat.add(S2, Nat.add(M, j)), Nat.add(Nat.add(S2, M), j), Nat.add(K, cm(c, M)), Equal.sym(Nat, Nat.add(Nat.add(S2, M), j), Nat.add(S2, Nat.add(M, j)), Arr.C4.Nat.add_assoc(S2, M, j)),
    Equal.trans(Nat, Nat.add(Nat.add(S2, M), j), Nat.add(Nat.add(S, 4n), j), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(z, j), Nat.add(S2, M), Nat.add(S, 4n), e2),
    Equal.trans(Nat, Nat.add(Nat.add(S, 4n), j), Nat.add(S, 4n+j), Nat.add(K, cm(c, M)), Arr.C4.Nat.add_assoc(S, 4n, j),
    hJ)))))
      MODJ.c(c, M, S2, j, K, hKM, e3)

# byte i of a stored word
def PTi(i: Nat, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +s: U32, +acc: List<&2, U32>, +E: List<&2, U32>, +hi: {Nat.is_lt(i, 4n) == True{} : Bool}, +K: Nat, +c: Bool, +hJ: {Nat.add(U32.to_nat(s), i) == Nat.add(K, cm(c, M)) : Nat}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}) -> {Pk.Sp(Lk.lapp(E, Lk.lapp(T4(lw(y, s)), acc)), Nat.add(i, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}:
  match i:
    case 0n:
      +v = lw(y, s)
      +L = Pk.lenn(acc)
      +b = PB(By.byte0(v))
      +r : List<&2, U32> = acc
      Equal.trans(U32, Pk.Sp(Lk.lapp(E, Lk.lapp(T4(v), acc)), 0n+L), Pk.Sp(Lk.lapp(T4(v), acc), 0n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(E, Lk.lapp(T4(v), acc), 0n+L, Nt.le.addl(3n, L)),
    Equal.trans(U32, Pk.Sp(Lk.lapp(T4(v), acc), 0n+L), Pk.Sp(Con{b, r}, 0n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(Con{PB(By.byte3(v)), Con{PB(By.byte2(v)), Con{PB(By.byte1(v)), []}}}, Con{b, r}, 0n+L, Nt.le.addl(0n, L)),
    Equal.trans(U32, Pk.Sp(Con{b, r}, 0n+L), U32.and(b, 255), PB(Lb.Bt(e, y, K)), Cr.Sp.top(b, r),
    Equal.trans(U32, U32.and(b, 255), b, PB(Lb.Bt(e, y, K)), PB255(By.byte0(v)),
    Equal.cong(Word(8n), U32, z => PB(z), Lb.WB(v, 0n), Lb.Bt(e, y, K), WK(e, h2, y, hy, M, V, eV, eM, s, 0n, hi, K, c, hJ, hK))))))
    case 1n:
      +v = lw(y, s)
      +L = Pk.lenn(acc)
      +b = PB(By.byte1(v))
      +r : List<&2, U32> = Con{PB(By.byte0(v)), acc}
      Equal.trans(U32, Pk.Sp(Lk.lapp(E, Lk.lapp(T4(v), acc)), 1n+L), Pk.Sp(Lk.lapp(T4(v), acc), 1n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(E, Lk.lapp(T4(v), acc), 1n+L, Nt.le.addl(2n, L)),
    Equal.trans(U32, Pk.Sp(Lk.lapp(T4(v), acc), 1n+L), Pk.Sp(Con{b, r}, 1n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(Con{PB(By.byte3(v)), Con{PB(By.byte2(v)), []}}, Con{b, r}, 1n+L, Nt.le.addl(0n, L)),
    Equal.trans(U32, Pk.Sp(Con{b, r}, 1n+L), U32.and(b, 255), PB(Lb.Bt(e, y, K)), Cr.Sp.top(b, r),
    Equal.trans(U32, U32.and(b, 255), b, PB(Lb.Bt(e, y, K)), PB255(By.byte1(v)),
    Equal.cong(Word(8n), U32, z => PB(z), Lb.WB(v, 1n), Lb.Bt(e, y, K), WK(e, h2, y, hy, M, V, eV, eM, s, 1n, hi, K, c, hJ, hK))))))
    case 2n:
      +v = lw(y, s)
      +L = Pk.lenn(acc)
      +b = PB(By.byte2(v))
      +r : List<&2, U32> = Con{PB(By.byte1(v)), Con{PB(By.byte0(v)), acc}}
      Equal.trans(U32, Pk.Sp(Lk.lapp(E, Lk.lapp(T4(v), acc)), 2n+L), Pk.Sp(Lk.lapp(T4(v), acc), 2n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(E, Lk.lapp(T4(v), acc), 2n+L, Nt.le.addl(1n, L)),
    Equal.trans(U32, Pk.Sp(Lk.lapp(T4(v), acc), 2n+L), Pk.Sp(Con{b, r}, 2n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(Con{PB(By.byte3(v)), []}, Con{b, r}, 2n+L, Nt.le.addl(0n, L)),
    Equal.trans(U32, Pk.Sp(Con{b, r}, 2n+L), U32.and(b, 255), PB(Lb.Bt(e, y, K)), Cr.Sp.top(b, r),
    Equal.trans(U32, U32.and(b, 255), b, PB(Lb.Bt(e, y, K)), PB255(By.byte2(v)),
    Equal.cong(Word(8n), U32, z => PB(z), Lb.WB(v, 2n), Lb.Bt(e, y, K), WK(e, h2, y, hy, M, V, eV, eM, s, 2n, hi, K, c, hJ, hK))))))
    case 3n:
      +v = lw(y, s)
      +L = Pk.lenn(acc)
      +b = PB(By.byte3(v))
      +r : List<&2, U32> = Con{PB(By.byte2(v)), Con{PB(By.byte1(v)), Con{PB(By.byte0(v)), acc}}}
      Equal.trans(U32, Pk.Sp(Lk.lapp(E, Lk.lapp(T4(v), acc)), 3n+L), Pk.Sp(Lk.lapp(T4(v), acc), 3n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low(E, Lk.lapp(T4(v), acc), 3n+L, Nt.le.addl(0n, L)),
    Equal.trans(U32, Pk.Sp(Lk.lapp(T4(v), acc), 3n+L), Pk.Sp(Con{b, r}, 3n+L), PB(Lb.Bt(e, y, K)), Cr.Sp.low([], Con{b, r}, 3n+L, Nt.le.addl(0n, L)),
    Equal.trans(U32, Pk.Sp(Con{b, r}, 3n+L), U32.and(b, 255), PB(Lb.Bt(e, y, K)), Cr.Sp.top(b, r),
    Equal.trans(U32, U32.and(b, 255), b, PB(Lb.Bt(e, y, K)), PB255(By.byte3(v)),
    Equal.cong(Word(8n), U32, z => PB(z), Lb.WB(v, 3n), Lb.Bt(e, y, K), WK(e, h2, y, hy, M, V, eV, eM, s, 3n, hi, K, c, hJ, hK))))))
    case 4n+i:
      Nt.nolt0({Pk.Sp(Lk.lapp(E, Lk.lapp(T4(lw(y, s)), acc)), Nat.add(4n+i, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}, i, hi)

def PT.m(+M: Nat, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +s: U32, +j: Nat, +K: Nat, +hKM: {Nat.is_lt(K, M) == True{} : Bool}, +c: Bool, +hJ: {Nat.add(U32.to_nat(s), 4n+j) == Nat.add(K, cm(c, M)) : Nat}, u: Sigma<&2, &2, Bool, k => {Nat.add(U32.to_nat(U32.add(s, 4)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(s), U32.to_nat(4)) : Nat}>) -> Sigma<&2, &2, Bool, c2 => {Nat.add(U32.to_nat((s + 4 : U32)), j) == Nat.add(K, cm(c2, M)) : Nat}>:
  match u:
    case (+k, +hk):
      +S2 = U32.to_nat((s + 4 : U32))
      MODJ(k, c, M, U32.to_nat(s), S2, j, K, hKM, Equal.trans(Nat, Nat.add(S2, cm(k, M)), Nat.add(S2, Arr.C4.Nat.up(32n, Arr.C4.Bit(k))), Nat.add(U32.to_nat(s), 4n), Equal.cong(Nat, Nat, z => Nat.add(S2, z), cm(k, M), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)), Equal.sym(Nat, Arr.C4.Nat.up(32n, Arr.C4.Bit(k)), cm(k, M), upcm(k, 32n, M, eM))), hk), hJ)

# Exported: byte j of the copy is byte K of the source, K the sum s + j or
# that less 2^32
def PT(n: Nat, j: Nat, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +s: U32, +acc: List<&2, U32>, +hj: {Nat.is_lt(j, Ob.dd(n)) == True{} : Bool}, +K: Nat, +hKM: {Nat.is_lt(K, M) == True{} : Bool}, +hK: {Nat.is_lt(K, Lk.Bd(e)) == True{} : Bool}, sg: Sigma<&2, &2, Bool, c2 => {Nat.add(U32.to_nat(s), j) == Nat.add(K, cm(c2, M)) : Nat}>) -> {Pk.Sp(EXT(n, y, s, acc), Nat.add(j, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}:
  match n j:
    case 0n j:
      Nt.nolt0({Pk.Sp(EXT(0n, y, s, acc), Nat.add(j, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}, j, hj)
    case 1n+(+p) 0n:
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), 0n+Pk.lenn(acc)), Pk.Sp(Lk.lapp(EXT(p, y, s2, []), X), 0n+Pk.lenn(acc)), PB(Lb.Bt(e, y, K)), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, 0n+Pk.lenn(acc)), EXT(p, y, s2, X), Lk.lapp(EXT(p, y, s2, []), X), EXT.app(p, y, s2, X)), PTi(0n, e, h2, y, hy, M, V, eV, eM, s, acc, EXT(p, y, s2, []), {==}, K, c, hJ, hK))
    case 1n+(+p) 1n:
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), 1n+Pk.lenn(acc)), Pk.Sp(Lk.lapp(EXT(p, y, s2, []), X), 1n+Pk.lenn(acc)), PB(Lb.Bt(e, y, K)), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, 1n+Pk.lenn(acc)), EXT(p, y, s2, X), Lk.lapp(EXT(p, y, s2, []), X), EXT.app(p, y, s2, X)), PTi(1n, e, h2, y, hy, M, V, eV, eM, s, acc, EXT(p, y, s2, []), {==}, K, c, hJ, hK))
    case 1n+(+p) 2n:
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), 2n+Pk.lenn(acc)), Pk.Sp(Lk.lapp(EXT(p, y, s2, []), X), 2n+Pk.lenn(acc)), PB(Lb.Bt(e, y, K)), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, 2n+Pk.lenn(acc)), EXT(p, y, s2, X), Lk.lapp(EXT(p, y, s2, []), X), EXT.app(p, y, s2, X)), PTi(2n, e, h2, y, hy, M, V, eV, eM, s, acc, EXT(p, y, s2, []), {==}, K, c, hJ, hK))
    case 1n+(+p) 3n:
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), 3n+Pk.lenn(acc)), Pk.Sp(Lk.lapp(EXT(p, y, s2, []), X), 3n+Pk.lenn(acc)), PB(Lb.Bt(e, y, K)), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, 3n+Pk.lenn(acc)), EXT(p, y, s2, X), Lk.lapp(EXT(p, y, s2, []), X), EXT.app(p, y, s2, X)), PTi(3n, e, h2, y, hy, M, V, eV, eM, s, acc, EXT(p, y, s2, []), {==}, K, c, hJ, hK))
    case 1n+(+p) 4n+(+j):
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), 4n+Nat.add(j, Pk.lenn(acc))), Pk.Sp(EXT(p, y, s2, X), Nat.add(j, 4n+Pk.lenn(acc))), PB(Lb.Bt(e, y, K)), Equal.cong(Nat, U32, z => Pk.Sp(EXT(p, y, s2, X), z), 4n+Nat.add(j, Pk.lenn(acc)), Nat.add(j, 4n+Pk.lenn(acc)), Equal.sym(Nat, Nat.add(j, 4n+Pk.lenn(acc)), 4n+Nat.add(j, Pk.lenn(acc)), Lb.add4(j, Pk.lenn(acc)))),
        PT(p, j, e, h2, y, hy, M, V, eV, eM, s2, X, hj, K, hKM, hK, PT.m(M, eM, s, j, K, hKM, c, hJ, UADD(s, 4))))

# The copy against the window's bytes
# -----------------------------------

# the array's byte is the list's
def SBA(+e: Nat, +y: Arr.D.BT, +os: List<&2, U32>, +h: {Rs.BA(e, y, os) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Pk.lenn(os)) == True{} : Bool}) -> {PB(Lb.Bt(e, y, k)) == Pk.Sp(os, k) : U32}:
  Equal.trans(U32, PB(Lb.Bt(e, y, k)), Pk.M.byte(e, y, k), Pk.Sp(os, k), Equal.sym(U32, Pk.M.byte(e, y, k), PB(Lb.Bt(e, y, k)), Lb.WBm(Arr.AR.A.at(e, y, Pk.q4(k)), Pk.r4(k), Pk.r4.lt(k))), Tb.BA.at(e, y, os, h, k, hk))

def lapp.len(xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(Lk.lapp(xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(Lk.lapp(r, ys)), Nat.add(Pk.lenn(r), Pk.lenn(ys)), lapp.len(r, ys))

def lapp.snoc(+t: List<&2, U32>, +b: U32, +r: List<&2, U32>) -> {Lk.lapp(t, Con{b, r}) == Lk.lapp(Lk.lapp(t, Con{b, []}), r) : List<&2, U32>}:
  Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(t, Con{b, []}), r), Lk.lapp(t, Con{b, r}), Lk.lapp.assoc(t, Con{b, []}, r))

def BH(+d: Nat, +B: List<&2, U32>, +L: List<&2, U32>) -> Arr.D.BT:
  Pk.packr(d, Lk.lapp(L, B))

def UNIb(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +hMB: {Nat.is_lt(Lk.Bd(e), 1n+M) == True{} : Bool}, +n: Nat, +s: U32, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +c: Bool, +B: List<&2, U32>, +O2: List<&2, U32>, +hs: {Nat.add(U32.to_nat(s), Pk.lenn(B)) == Nat.add(Pk.lenn(O2), cm(c, M)) : Nat}, +T1: List<&2, U32>, +T2: List<&2, U32>, +b: U32, +r: List<&2, U32>, +b2: U32, +r2: List<&2, U32>, +e1: {EXT(n, y, s, []) == Lk.lapp(T1, Con{b, Lk.lapp(r, B)}) : List<&2, U32>}, +e2: {os == Lk.lapp(T2, Con{b2, Lk.lapp(r2, O2)}) : List<&2, U32>}, +hr: {Pk.lenn(r) == Pk.lenn(r2) : Nat}) -> {U32.and(b, 255) == U32.and(b2, 255) : U32}:
  +V1 = EXT(n, y, s, [])
  +l1 = Lk.lapp(r, B)
  +l2 = Lk.lapp(r2, O2)
  +j = Pk.lenn(l1)
  +K = Pk.lenn(l2)
  +jV = Nt.lt.le2(j, 1n+j, Pk.lenn(Lk.lapp(T1, Con{b, l1})), Nt.le.addl(0n, j), Cr.le.app(T1, Con{b, l1}))
  +j1 = Nt.lt.sub2(j, Pk.lenn(V1), Pk.lenn(Lk.lapp(T1, Con{b, l1})), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), V1, Lk.lapp(T1, Con{b, l1}), e1), jV)
  +hjn = Nt.lt.sub2(j, Ob.dd(n), Pk.lenn(V1), Equal.sym(Nat, Pk.lenn(V1), Ob.dd(n), Equal.trans(Nat, Pk.lenn(V1), Nat.add(Ob.dd(n), 0n), Ob.dd(n), EXT.len(n, y, s, []), Rs.ad0(Ob.dd(n)))), j1)
  +KV = Nt.lt.le2(K, 1n+K, Pk.lenn(Lk.lapp(T2, Con{b2, l2})), Nt.le.addl(0n, K), Cr.le.app(T2, Con{b2, l2}))
  +hKo = Nt.lt.sub2(K, Pk.lenn(os), Pk.lenn(Lk.lapp(T2, Con{b2, l2})), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), os, Lk.lapp(T2, Con{b2, l2}), e2), KV)
  +hKB = Nt.lt.le2(K, Pk.lenn(os), Lk.Bd(e), hKo, hO)
  +hJ = Equal.trans(Nat, Nat.add(U32.to_nat(s), j), Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(r), Pk.lenn(B))), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(s), z), j, Nat.add(Pk.lenn(r), Pk.lenn(B)), lapp.len(r, B)),
    Equal.trans(Nat, Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(r), Pk.lenn(B))), Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(B), Pk.lenn(r))), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(s), z), Nat.add(Pk.lenn(r), Pk.lenn(B)), Nat.add(Pk.lenn(B), Pk.lenn(r)), Nt.add.comm(Pk.lenn(r), Pk.lenn(B))),
    Equal.trans(Nat, Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(B), Pk.lenn(r))), Nat.add(Nat.add(U32.to_nat(s), Pk.lenn(B)), Pk.lenn(r)), Nat.add(K, cm(c, M)), Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(s), Pk.lenn(B)), Pk.lenn(r)), Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(B), Pk.lenn(r))), Arr.C4.Nat.add_assoc(U32.to_nat(s), Pk.lenn(B), Pk.lenn(r))),
    Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(s), Pk.lenn(B)), Pk.lenn(r)), Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r)), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(r)), Nat.add(U32.to_nat(s), Pk.lenn(B)), Nat.add(Pk.lenn(O2), cm(c, M)), hs),
    Equal.trans(Nat, Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r)), Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r2)), Nat.add(K, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), z), Pk.lenn(r), Pk.lenn(r2), hr),
    Equal.trans(Nat, Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r2)), Nat.add(Pk.lenn(r2), Nat.add(Pk.lenn(O2), cm(c, M))), Nat.add(K, cm(c, M)), Nt.add.comm(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r2)),
    Equal.trans(Nat, Nat.add(Pk.lenn(r2), Nat.add(Pk.lenn(O2), cm(c, M))), Nat.add(Nat.add(Pk.lenn(r2), Pk.lenn(O2)), cm(c, M)), Nat.add(K, cm(c, M)), Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(r2), Pk.lenn(O2)), cm(c, M)), Nat.add(Pk.lenn(r2), Nat.add(Pk.lenn(O2), cm(c, M))), Arr.C4.Nat.add_assoc(Pk.lenn(r2), Pk.lenn(O2), cm(c, M))),
    Equal.cong(Nat, Nat, z => Nat.add(z, cm(c, M)), Nat.add(Pk.lenn(r2), Pk.lenn(O2)), K, Equal.sym(Nat, K, Nat.add(Pk.lenn(r2), Pk.lenn(O2)), lapp.len(r2, O2))))))))))
  Equal.trans(U32, U32.and(b, 255), Pk.Sp(Con{b, l1}, j), U32.and(b2, 255), Equal.sym(U32, Pk.Sp(Con{b, l1}, j), U32.and(b, 255), Cr.Sp.top(b, l1)),
    Equal.trans(U32, Pk.Sp(Con{b, l1}, j), Pk.Sp(Lk.lapp(T1, Con{b, l1}), j), U32.and(b2, 255), Equal.sym(U32, Pk.Sp(Lk.lapp(T1, Con{b, l1}), j), Pk.Sp(Con{b, l1}, j), Cr.Sp.low(T1, Con{b, l1}, j, Nt.le.addl(0n, j))),
    Equal.trans(U32, Pk.Sp(Lk.lapp(T1, Con{b, l1}), j), Pk.Sp(V1, j), U32.and(b2, 255), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, j), Lk.lapp(T1, Con{b, l1}), V1, Equal.sym(List<&2, U32>, V1, Lk.lapp(T1, Con{b, l1}), e1)),
    Equal.trans(U32, Pk.Sp(V1, j), Pk.Sp(V1, Nat.add(j, 0n)), U32.and(b2, 255), Equal.cong(Nat, U32, z => Pk.Sp(V1, z), j, Nat.add(j, 0n), Equal.sym(Nat, Nat.add(j, 0n), j, Rs.ad0(j))),
    Equal.trans(U32, Pk.Sp(V1, Nat.add(j, 0n)), PB(Lb.Bt(e, y, K)), U32.and(b2, 255), PT(n, j, e, h2, y, hy, M, V, eV, eM, s, [], hjn, K, Nt.lt.le2(K, Lk.Bd(e), M, hKB, hMB), hKB, (c, hJ)),
    Equal.trans(U32, PB(Lb.Bt(e, y, K)), Pk.Sp(os, K), U32.and(b2, 255), SBA(e, y, os, hb, K, hKo),
    Equal.trans(U32, Pk.Sp(os, K), Pk.Sp(Lk.lapp(T2, Con{b2, l2}), K), U32.and(b2, 255), Equal.cong(List<&2, U32>, U32, z => Pk.Sp(z, K), os, Lk.lapp(T2, Con{b2, l2}), e2),
    Equal.trans(U32, Pk.Sp(Lk.lapp(T2, Con{b2, l2}), K), Pk.Sp(Con{b2, l2}, K), U32.and(b2, 255), Cr.Sp.low(T2, Con{b2, l2}, K, Nt.le.addl(0n, K)),
    Cr.Sp.top(b2, l2)))))))))

# a list's bytes over B are packed as another's, when the copy's byte
# |B| + j is the list's D + j for every j (PT)
def UNI(v1: List<&2, U32>, o1: List<&2, U32>, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +hMB: {Nat.is_lt(Lk.Bd(e), 1n+M) == True{} : Bool}, +n: Nat, +s: U32, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +c: Bool, +B: List<&2, U32>, +O2: List<&2, U32>, +hs: {Nat.add(U32.to_nat(s), Pk.lenn(B)) == Nat.add(Pk.lenn(O2), cm(c, M)) : Nat}, +d: Nat,
    +T1: List<&2, U32>, +T2: List<&2, U32>, +e1: {EXT(n, y, s, []) == Lk.lapp(T1, Lk.lapp(v1, B)) : List<&2, U32>}, +e2: {os == Lk.lapp(T2, Lk.lapp(o1, O2)) : List<&2, U32>}, +hl: {Pk.lenn(v1) == Pk.lenn(o1) : Nat}) -> {BH(d, B, v1) == BH(d, B, o1) : Arr.D.BT}:
  match v1 o1:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, +r}:
      Nt.clash0({BH(d, B, []) == BH(d, B, Con{b, r}) : Arr.D.BT}, Pk.lenn(r), hl)
    case Con{b, +r} Nil{}:
      Nt.clash0({BH(d, B, Con{b, r}) == BH(d, B, []) : Arr.D.BT}, Pk.lenn(r), Equal.sym(Nat, 1n+Pk.lenn(r), 0n, hl))
    case Con{+b, +r} Con{+b2, +r2}:
      +hr : {Pk.lenn(r) == Pk.lenn(r2) : Nat} = Arr.V.Cancel(1n, Pk.lenn(r), Pk.lenn(r2), hl)
      +l1 = Lk.lapp(r, B)
      +l2 = Lk.lapp(r2, B)
      +ih = UNI(r, r2, e, h2, y, hy, M, V, eV, eM, hMB, n, s, os, hb, hO, c, B, O2, hs, d, Lk.lapp(T1, Con{b, []}), Lk.lapp(T2, Con{b2, []}),
        Equal.trans(List<&2, U32>, EXT(n, y, s, []), Lk.lapp(T1, Con{b, l1}), Lk.lapp(Lk.lapp(T1, Con{b, []}), l1), e1, lapp.snoc(T1, b, l1)),
        Equal.trans(List<&2, U32>, os, Lk.lapp(T2, Con{b2, Lk.lapp(r2, O2)}), Lk.lapp(Lk.lapp(T2, Con{b2, []}), Lk.lapp(r2, O2)), e2, lapp.snoc(T2, b2, Lk.lapp(r2, O2))), hr)
      +hll = Equal.trans(Nat, Pk.lenn(l1), Nat.add(Pk.lenn(r), Pk.lenn(B)), Pk.lenn(l2), lapp.len(r, B), Equal.trans(Nat, Nat.add(Pk.lenn(r), Pk.lenn(B)), Nat.add(Pk.lenn(r2), Pk.lenn(B)), Pk.lenn(l2), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(B)), Pk.lenn(r), Pk.lenn(r2), hr), Equal.sym(Nat, Pk.lenn(l2), Nat.add(Pk.lenn(r2), Pk.lenn(B)), lapp.len(r2, B))))
      +hbb = UNIb(e, h2, y, hy, M, V, eV, eM, hMB, n, s, os, hb, hO, c, B, O2, hs, T1, T2, b, r, b2, r2, e1, e2, hr)
      Equal.trans(Arr.D.BT, Pk.M.put(d, Pk.packr(d, l1), Pk.lenn(l1), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l1), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), U32.and(b2, 255)), Equal.cong(Arr.D.BT, Arr.D.BT, z => Pk.M.put(d, z, Pk.lenn(l1), U32.and(b, 255)), Pk.packr(d, l1), Pk.packr(d, l2), ih),
        Equal.trans(Arr.D.BT, Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l1), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), U32.and(b2, 255)), Equal.cong(Nat, Arr.D.BT, z => Pk.M.put(d, Pk.packr(d, l2), z, U32.and(b, 255)), Pk.lenn(l1), Pk.lenn(l2), hll),
          Equal.cong(U32, Arr.D.BT, z => Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), z), U32.and(b, 255), U32.and(b2, 255), hbb)))

# Exported: the copies
# --------------------

# the loop into a fresh array
def FRESH(+y: Arr.D.BT, +n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hn: {Nat.is_lt(n, 1n+Arr.AR.P2(d)) == True{} : Bool}, +s: U32) -> {Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, s, 0) == W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))} : W.Cw}:
  Equal.trans(W.Cw, Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, s, 0), Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, []))}, s, 0), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))},
    Equal.cong(Array<U32>, W.Cw, a => Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), a}, s, 0), Array.new(U32, d, 0), Arr.AR.toArr(Pk.Zt(d)), Pk.Zt.new(d)),
    LOOP(n, y, d, hd, s, 0, [], 0n, {==}, {==}, Nt.le.rw(Nat.add(n, 0n), n, Arr.AR.P2(d), Rs.ad0(n), hn)))

def EXT0(+n: Nat, +y: Arr.D.BT, +s: U32, +P: Nat, +h: {Ob.dd(n) == P : Nat}) -> {Pk.lenn(EXT(n, y, s, [])) == P : Nat}:
  Equal.trans(Nat, Pk.lenn(EXT(n, y, s, [])), Nat.add(Ob.dd(n), 0n), P, EXT.len(n, y, s, []), Equal.trans(Nat, Nat.add(Ob.dd(n), 0n), Ob.dd(n), P, Rs.ad0(Ob.dd(n)), h))

# at least P = 32 KiB of bytes, the last P of them from byte s on
def CUTL(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +hMB: {Nat.is_lt(Lk.Bd(e), 1n+M) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +n: Nat, +hn: {Ob.dd(n) == P : Nat}, +hPO: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +s: U32, +hs: {Nat.add(U32.to_nat(s), P) == Pk.lenn(os) : Nat}, +d: Nat) -> {Pk.packr(d, EXT(n, y, s, [])) == Pk.packr(d, Wo.tk(P, os)) : Arr.D.BT}:
  +V1 = EXT(n, y, s, [])
  +A = Wo.tk(P, os)
  +D = Wo.dp(P, os)
  +lA = Wo.tk.len(P, os, hPO)
  +eD = Equal.trans(Nat, Nat.add(P, U32.to_nat(s)), Nat.add(U32.to_nat(s), P), Nat.add(P, Pk.lenn(D)), Nt.add.comm(P, U32.to_nat(s)),
    Equal.trans(Nat, Nat.add(U32.to_nat(s), P), Pk.lenn(os), Nat.add(P, Pk.lenn(D)), hs,
    Equal.trans(Nat, Pk.lenn(os), Pk.lenn(Lk.lapp(A, D)), Nat.add(P, Pk.lenn(D)), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), os, Lk.lapp(A, D), Equal.sym(List<&2, U32>, Lk.lapp(A, D), os, Wo.tk.dp(P, os))),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(A, D)), Nat.add(Pk.lenn(A), Pk.lenn(D)), Nat.add(P, Pk.lenn(D)), lapp.len(A, D),
    Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(D)), Pk.lenn(A), P, lA)))))
  +h0 = Equal.cong(Nat, Nat, z => Nat.add(z, 0n), U32.to_nat(s), Pk.lenn(D), Arr.V.Cancel(P, U32.to_nat(s), Pk.lenn(D), eD))
  Equal.trans(Arr.D.BT, Pk.packr(d, V1), Pk.packr(d, Lk.lapp(V1, [])), Pk.packr(d, A), Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(d, z), V1, Lk.lapp(V1, []), Equal.sym(List<&2, U32>, Lk.lapp(V1, []), V1, Lk.lapp.nil(V1))),
    Equal.trans(Arr.D.BT, Pk.packr(d, Lk.lapp(V1, [])), Pk.packr(d, Lk.lapp(A, [])), Pk.packr(d, A), UNI(V1, A, e, h2, y, hy, M, V, eV, eM, hMB, n, s, os, hb, hO, False{}, [], D, h0, d, [], [], Equal.sym(List<&2, U32>, Lk.lapp(V1, []), V1, Lk.lapp.nil(V1)), Equal.sym(List<&2, U32>, Lk.lapp(A, D), os, Wo.tk.dp(P, os)), Equal.trans(Nat, Pk.lenn(V1), P, Pk.lenn(A), EXT0(n, y, s, P, hn), Equal.sym(Nat, Pk.lenn(A), P, lA))),
    Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(d, z), Lk.lapp(A, []), A, Lk.lapp.nil(A))))

# at most P bytes, from byte s = |os| - P, wrapped round: J before them
def WJ(+y: Arr.D.BT, +n: Nat, +s: U32, +os: List<&2, U32>) -> List<&2, U32>:
  Wo.dp(Pk.lenn(os), EXT(n, y, s, []))

def WJ.tk(+y: Arr.D.BT, +n: Nat, +s: U32, +os: List<&2, U32>, +P: Nat, +hn: {Ob.dd(n) == P : Nat}, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}) -> {Pk.lenn(Wo.tk(Pk.lenn(os), EXT(n, y, s, []))) == Pk.lenn(os) : Nat}:
  Wo.tk.len(Pk.lenn(os), EXT(n, y, s, []), Nt.le.nlt(Pk.lenn(os), Pk.lenn(EXT(n, y, s, [])), Nt.le.rwr(Pk.lenn(EXT(n, y, s, [])), P, Pk.lenn(os), EXT0(n, y, s, P, hn), hOP)))

def WJ.len(+y: Arr.D.BT, +n: Nat, +s: U32, +os: List<&2, U32>, +P: Nat, +hn: {Ob.dd(n) == P : Nat}, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}) -> {Nat.add(Pk.lenn(os), Pk.lenn(WJ(y, n, s, os))) == P : Nat}:
  +V1 = EXT(n, y, s, [])
  +k = Pk.lenn(os)
  +lV = EXT0(n, y, s, P, hn)
  Equal.trans(Nat, Nat.add(k, Pk.lenn(WJ(y, n, s, os))), Nat.add(Pk.lenn(Wo.tk(k, V1)), Pk.lenn(Wo.dp(k, V1))), P, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(Wo.dp(k, V1))), k, Pk.lenn(Wo.tk(k, V1)), Equal.sym(Nat, Pk.lenn(Wo.tk(k, V1)), k, WJ.tk(y, n, s, os, P, hn, hOP))),
    Equal.trans(Nat, Nat.add(Pk.lenn(Wo.tk(k, V1)), Pk.lenn(Wo.dp(k, V1))), Pk.lenn(Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1))), P, Equal.sym(Nat, Pk.lenn(Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1))), Nat.add(Pk.lenn(Wo.tk(k, V1)), Pk.lenn(Wo.dp(k, V1))), lapp.len(Wo.tk(k, V1), Wo.dp(k, V1))),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1))), Pk.lenn(V1), P, Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1)), V1, Wo.tk.dp(k, V1)),
    lV)))

def WINL(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}, +hMB: {Nat.is_lt(Lk.Bd(e), 1n+M) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +n: Nat, +hn: {Ob.dd(n) == P : Nat}, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}, +s: U32, +c: Bool, +hs: {Nat.add(U32.to_nat(s), P) == Nat.add(Pk.lenn(os), cm(c, M)) : Nat}, +d: Nat) -> {Pk.packr(d, EXT(n, y, s, [])) == Pk.packr(d, Lk.lapp(os, WJ(y, n, s, os))) : Arr.D.BT}:
  +V1 = EXT(n, y, s, [])
  +k = Pk.lenn(os)
  +A = Wo.tk(k, V1)
  +B = WJ(y, n, s, os)
  +h0 = Arr.V.Cancel(k, Nat.add(U32.to_nat(s), Pk.lenn(B)), cm(c, M), Equal.trans(Nat, Nat.add(k, Nat.add(U32.to_nat(s), Pk.lenn(B))), Nat.add(Nat.add(k, U32.to_nat(s)), Pk.lenn(B)), Nat.add(k, cm(c, M)), Equal.sym(Nat, Nat.add(Nat.add(k, U32.to_nat(s)), Pk.lenn(B)), Nat.add(k, Nat.add(U32.to_nat(s), Pk.lenn(B))), Arr.C4.Nat.add_assoc(k, U32.to_nat(s), Pk.lenn(B))),
    Equal.trans(Nat, Nat.add(Nat.add(k, U32.to_nat(s)), Pk.lenn(B)), Nat.add(Nat.add(U32.to_nat(s), k), Pk.lenn(B)), Nat.add(k, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(B)), Nat.add(k, U32.to_nat(s)), Nat.add(U32.to_nat(s), k), Nt.add.comm(k, U32.to_nat(s))),
    Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(s), k), Pk.lenn(B)), Nat.add(U32.to_nat(s), Nat.add(k, Pk.lenn(B))), Nat.add(k, cm(c, M)), Arr.C4.Nat.add_assoc(U32.to_nat(s), k, Pk.lenn(B)),
    Equal.trans(Nat, Nat.add(U32.to_nat(s), Nat.add(k, Pk.lenn(B))), Nat.add(U32.to_nat(s), P), Nat.add(k, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(s), z), Nat.add(k, Pk.lenn(B)), P, WJ.len(y, n, s, os, P, hn, hOP)),
    hs)))))
  +eW = Equal.sym(List<&2, U32>, Lk.lapp(A, B), V1, Wo.tk.dp(k, V1))
  Equal.trans(Arr.D.BT, Pk.packr(d, V1), Pk.packr(d, Lk.lapp(A, B)), Pk.packr(d, Lk.lapp(os, B)), Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(d, z), V1, Lk.lapp(A, B), eW),
    UNI(A, os, e, h2, y, hy, M, V, eV, eM, hMB, n, s, os, hb, hO, c, B, [], h0, d, [], [], eW, Equal.sym(List<&2, U32>, Lk.lapp(os, []), os, Lk.lapp.nil(os)), WJ.tk(y, n, s, os, P, hn, hOP)))

# its bytes are bytes
def PBlt(+x: Word(8n)) -> {U32.is_lt(PB(x), 256) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(PB(x), 256), Nat.is_lt(U32.to_nat(PB(x)), 256n), True{}, Arr.AR.u32.lt(PB(x), 256),
    Nt.lt.rw(U32.to_nat(PB(x)), U32.to_nat(U32.and(PB(x), 255)), 256n, Equal.cong(U32, Nat, z => U32.to_nat(z), PB(x), U32.and(PB(x), 255), Equal.sym(U32, U32.and(PB(x), 255), PB(x), PB255(x))), Tb.Sp.lt(Con{PB(x), []}, 0n)))

def IBA(xs: List<&2, U32>, +ys: List<&2, U32>, +hx: {Sp.is_bytes(xs) == True{} : Bool}, +hy: {Sp.is_bytes(ys) == True{} : Bool}) -> {Sp.is_bytes(Lk.lapp(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+b, +r}:
      Arr.BP.and.mk(U32.is_lt(b, 256), Sp.is_bytes(Lk.lapp(r, ys)), Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(r), hx), IBA(r, ys, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(r), hx), hy))

def IBT(+v: U32) -> {Sp.is_bytes(T4(v)) == True{} : Bool}:
  Arr.BP.and.mk(U32.is_lt(PB(By.byte3(v)), 256), Sp.is_bytes(Con{PB(By.byte2(v)), Con{PB(By.byte1(v)), Con{PB(By.byte0(v)), []}}}), PBlt(By.byte3(v)),
    Arr.BP.and.mk(U32.is_lt(PB(By.byte2(v)), 256), Sp.is_bytes(Con{PB(By.byte1(v)), Con{PB(By.byte0(v)), []}}), PBlt(By.byte2(v)),
      Arr.BP.and.mk(U32.is_lt(PB(By.byte1(v)), 256), Sp.is_bytes(Con{PB(By.byte0(v)), []}), PBlt(By.byte1(v)),
        Arr.BP.and.mk(U32.is_lt(PB(By.byte0(v)), 256), Sp.is_bytes([]), PBlt(By.byte0(v)), {==}))))

def IBE(n: Nat, +y: Arr.D.BT, +s: U32, +acc: List<&2, U32>, +h: {Sp.is_bytes(acc) == True{} : Bool}) -> {Sp.is_bytes(EXT(n, y, s, acc)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      IBE(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc), IBA(T4(lw(y, s)), acc, IBT(lw(y, s)), h))

def IBD(k: Nat, xs: List<&2, U32>, +h: {Sp.is_bytes(xs) == True{} : Bool}) -> {Sp.is_bytes(Wo.dp(k, xs)) == True{} : Bool}:
  match k xs:
    case 0n xs:
      h
    case 1n+k Nil{}:
      {==}
    case 1n+k Con{+b, +r}:
      IBD(k, r, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(r), h))

def WJ.b(+y: Arr.D.BT, +n: Nat, +s: U32, +os: List<&2, U32>) -> {Sp.is_bytes(WJ(y, n, s, os)) == True{} : Bool}:
  IBD(Pk.lenn(os), EXT(n, y, s, []), IBE(n, y, s, [], {==}))

# Exported: the chain's functions
# -------------------------------

def SUBH(+P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +pos: U32, +L: Nat, +hp: {U32.to_nat(pos) == L : Nat}, +c: Bool, +hc: {Nat.is_lt(L, P) == c : Bool}, +M: Nat, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}) -> {Nat.add(U32.to_nat((pos - Cn.hist() : U32)), P) == Nat.add(L, cm(c, M)) : Nat}:
  +s = (pos - Cn.hist() : U32)
  +g = Nat.is_lt(U32.to_nat(pos), U32.to_nat(Cn.hist()))
  +eg = Equal.trans(Bool, g, Nat.is_lt(L, U32.to_nat(Cn.hist())), c, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Cn.hist())), U32.to_nat(pos), L, hp), Equal.trans(Bool, Nat.is_lt(L, U32.to_nat(Cn.hist())), Nat.is_lt(L, P), c, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), U32.to_nat(Cn.hist()), P, hP), hc))
  Equal.trans(Nat, Nat.add(U32.to_nat(s), P), Nat.add(U32.to_nat(s), U32.to_nat(Cn.hist())), Nat.add(L, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(s), z), P, U32.to_nat(Cn.hist()), Equal.sym(Nat, U32.to_nat(Cn.hist()), P, hP)),
    Equal.trans(Nat, Nat.add(U32.to_nat(s), U32.to_nat(Cn.hist())), Nat.add(U32.to_nat(pos), Arr.C4.Nat.up(32n, Arr.C4.Bit(g))), Nat.add(L, cm(c, M)), Ck.USUB(pos, Cn.hist()),
    Equal.trans(Nat, Nat.add(U32.to_nat(pos), Arr.C4.Nat.up(32n, Arr.C4.Bit(g))), Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(g))), Nat.add(L, cm(c, M)), Equal.cong(Nat, Nat, z => Nat.add(z, Arr.C4.Nat.up(32n, Arr.C4.Bit(g))), U32.to_nat(pos), L, hp),
    Equal.trans(Nat, Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(g))), Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(c))), Nat.add(L, cm(c, M)), Equal.cong(Bool, Nat, z => Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(z))), g, c, eg),
    Equal.cong(Nat, Nat, z => Nat.add(L, z), Arr.C4.Nat.up(32n, Arr.C4.Bit(c)), cm(c, M), upcm(c, 32n, M, eM))))))

# the last 32 KiB of at least as many, in a fresh array
def CUTS(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +hW: {Ob.dd(8192n) == P : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hdW: {Nat.is_lt(8192n, 1n+Arr.AR.P2(d)) == True{} : Bool}, +hPO: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +s: U32, +hs: {Nat.add(U32.to_nat(s), P) == Pk.lenn(os) : Nat}) -> {Cn.lw_loop(8192n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, s, 0) == W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))} : W.Cw}:
  Equal.trans(W.Cw, Cn.lw_loop(8192n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, s, 0), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(8192n, y, s, [])))}, W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}, FRESH(y, 8192n, d, hd, hdW, s),
    Equal.cong(Arr.D.BT, W.Cw, z => W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(z)}, Pk.packr(d, EXT(8192n, y, s, [])), Pk.packr(d, Wo.tk(P, os)), CUTL(e, h2, y, hy, Arr.C4.Nat.up(32n, 1n), Arr.AR.P2(30n), {==}, {==}, Nt.lt.le1(Lk.Bd(e), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(e, h2)), os, hb, hO, P, 8192n, hW, hPO, s, hs, d)))

# rebase: the window cut to its last 32 KiB, its bytes put out
def REBASE(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +hW: {Ob.dd(8192n) == P : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hdW: {Nat.is_lt(8192n, 1n+Arr.AR.P2(d)) == True{} : Bool}, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +hg: {Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}) -> {Cn.rebase(Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, d) == Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, total, Cn.hist(), at, eof, st}, Cn.hist(), Con{Cn.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, out}} : Cn.Ch}:
  +l1 = Nt.u.lt(Cn.hist(), pos, Arr.BP.and.l(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos), hg))
  +hPO = Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), (%hP : {Nat.is_lt(_, Pk.lenn(os)) == True{} : Bool}; %hp : {Nat.is_lt(U32.to_nat(Cn.hist()), _) == True{} : Bool}; l1)))
  +hs = Equal.trans(Nat, Nat.add(U32.to_nat((pos - Cn.hist() : U32)), P), Nat.add(Pk.lenn(os), 0n), Pk.lenn(os), SUBH(P, hP, pos, Pk.lenn(os), hp, False{}, hPO, Arr.C4.Nat.up(32n, 1n), {==}), Rs.ad0(Pk.lenn(os)))
  Equal.trans(Cn.Ch, Cn.rb_go(Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)), br, Arr.AR.toArr(y), pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Cn.rb_go(True{}, br, Arr.AR.toArr(y), pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, total, Cn.hist(), at, eof, st}, Cn.hist(), Con{Cn.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, out}},
    Equal.cong(Bool, Cn.Ch, g => Cn.rb_go(g, br, Arr.AR.toArr(y), pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)), True{}, hg),
    Equal.cong(W.Cw, Cn.Ch, k => Cn.rb_fin(k, br, pos, ph, last, crc, cnt, total, at, eof, st, em, out), Cn.lw_loop(8192n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, (pos - Cn.hist() : U32), 0), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}, CUTS(e, h2, y, hy, os, hb, hO, P, hP, hW, d, hd, hdW, hPO, (pos - Cn.hist() : U32), hs)))

# else the chain is left as it is
def REBASE.no(-o: Array<U32>, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +pos: U32, +from: U32, +d: Nat, +hg: {Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}) -> {Cn.rebase(Cn.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, d) == Cn.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out} : Cn.Ch}:
  Equal.cong(Bool, Cn.Ch, g => Cn.rb_go(g, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)), False{}, hg)

# roomy: a window of exactly 32 KiB in a fresh array
def ROOMY(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +hW: {Ob.dd(8192n) == P : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hdW: {Nat.is_lt(8192n, 1n+Arr.AR.P2(d)) == True{} : Bool}, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +from: U32, +hp: {Pk.lenn(os) == P : Nat}) -> {Cn.roomy(Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), Cn.hist(), ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, d) == Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os))), Cn.hist(), ph, last}, crc, cnt, total, from, at, eof, st}, em, out} : Cn.Ch}:
  +hPO = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), P), Nat.is_lt(P, P), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), Pk.lenn(os), P, hp), Pk.lt.irrefl(P))
  Equal.cong(W.Cw, Cn.Ch, k => Cn.rm_fin(k, br, Cn.hist(), ph, last, crc, cnt, total, from, at, eof, st, em, out), Cn.lw_loop(8192n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, 0, 0), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}, CUTS(e, h2, y, hy, os, hb, hO, P, hP, hW, d, hd, hdW, hPO, 0, Equal.sym(Nat, Pk.lenn(os), P, hp)))

def ROOMY.no(-o: Array<U32>, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +pos: U32, +from: U32, +d: Nat, +hg: {U32.is_eq(pos, Cn.hist()) == False{} : Bool}) -> {Cn.roomy(Cn.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, d) == Cn.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out} : Cn.Ch}:
  Equal.cong(Bool, Cn.Ch, g => Cn.rm_go(g, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), U32.is_eq(pos, Cn.hist()), False{}, hg)

# win_copy: the chain back, and its window over J (WJ.len, WJ.b: J fills it
# to 32 KiB, with bytes). wcp is win_copy with any size of array: the proof
# never makes one of 2^13 words.
def wcp(+n: Nat, +d: Nat, o: Array<U32>, br: D.Br, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Cn.Oc>, +pos: U32, +from: U32) -> Cn.Ch & Array<U32>:
  Cn.win_put(Cn.lw_loop(n, W.Cw{o, Array.new(U32, d, 0)}, (pos - Cn.hist() : U32), 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)

def WCOPYd(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, +n: Nat, +hW: {Ob.dd(n) == P : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hdW: {Nat.is_lt(n, 1n+Arr.AR.P2(d)) == True{} : Bool}, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}) -> {wcp(n, d, Arr.AR.toArr(y), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from) == (Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, Arr.AR.toArr(Pk.packr(d, Lk.lapp(os, WJ(y, n, (pos - Cn.hist() : U32), os))))) : Cn.Ch & Array<U32>}:
  +s = (pos - Cn.hist() : U32)
  +c = Nat.is_lt(Pk.lenn(os), P)
  Equal.trans(Cn.Ch & Array<U32>, Cn.win_put(Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, s, 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), Cn.win_put(W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))}, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), (Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, Arr.AR.toArr(Pk.packr(d, Lk.lapp(os, WJ(y, n, s, os))))),
    Equal.cong(W.Cw, Cn.Ch & Array<U32>, k => Cn.win_put(k, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), Cn.lw_loop(n, W.Cw{Arr.AR.toArr(y), Array.new(U32, d, 0)}, s, 0), W.Cw{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))}, FRESH(y, n, d, hd, hdW, s)),
    Equal.cong(Arr.D.BT, Cn.Ch & Array<U32>, z => (Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, Arr.AR.toArr(z)), Pk.packr(d, EXT(n, y, s, [])), Pk.packr(d, Lk.lapp(os, WJ(y, n, s, os))),
      WINL(e, h2, y, hy, Arr.C4.Nat.up(32n, 1n), Arr.AR.P2(30n), {==}, {==}, Nt.lt.le1(Lk.Bd(e), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(e, h2)), os, hb, hO, P, n, hW, hOP, s, c, SUBH(P, hP, pos, Pk.lenn(os), hp, c, {==}, Arr.C4.Nat.up(32n, 1n), {==}), d)))

def WCU(-o: Array<U32>, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +pos: U32, +from: U32) -> {Cn.win_copy(Cn.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}) == wcp(8192n, 13n, o, br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from) : Cn.Ch & Array<U32>}:
  {==}

# the sizes: 32 KiB is 4 * 8192 bytes, and 8192 words fit in 2^13 and up
def HW() -> {Ob.dd(8192n) == U32.to_nat(Cn.hist()) : Nat}:
  Equal.trans(Nat, Ob.dd(8192n), Ob.dd(Arr.AR.P2(13n)), U32.to_nat(Cn.hist()), Equal.cong(Nat, Nat, z => Ob.dd(z), 8192n, Arr.AR.P2(13n), HISTW()),
    Equal.trans(Nat, Ob.dd(Arr.AR.P2(13n)), Arr.AR.P2(15n), U32.to_nat(Cn.hist()), Equal.sym(Nat, Arr.AR.P2(15n), Ob.dd(Arr.AR.P2(13n)), P2dd(13n)), Equal.sym(Nat, U32.to_nat(Cn.hist()), Arr.AR.P2(15n), HIST())))

def P2le(a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(a), 1n+Arr.AR.P2(b)) == True{} : Bool}:
  match a b:
    case 0n +b:
      Arr.AR.p2.pos(b)
    case 1n+a 0n:
      Nt.nolt0({Nat.is_lt(Arr.AR.P2(1n+a), 1n+Arr.AR.P2(0n)) == True{} : Bool}, a, h)
    case 1n+(+a) 1n+(+b):
      Nt.DM(Arr.AR.P2(a), Arr.AR.P2(b), P2le(a, b, h))
def DW(+d: Nat, +h: {Nat.is_lt(12n, d) == True{} : Bool}) -> {Nat.is_lt(8192n, 1n+Arr.AR.P2(d)) == True{} : Bool}:
  Nt.le.rw(8192n, Arr.AR.P2(13n), Arr.AR.P2(d), HISTW(), P2le(13n, d, h))

# Exported: win_copy in the chain's own sizes
def WCOPY(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(e, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(Cn.hist()) == P : Nat}, -br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}) -> {Cn.win_copy(Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}) == (Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, Arr.AR.toArr(Pk.packr(13n, Lk.lapp(os, WJ(y, 8192n, (pos - Cn.hist() : U32), os))))) : Cn.Ch & Array<U32>}:
  Equal.trans(Cn.Ch & Array<U32>, Cn.win_copy(Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}), wcp(8192n, 13n, Arr.AR.toArr(y), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from), (Cn.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, Arr.AR.toArr(Pk.packr(13n, Lk.lapp(os, WJ(y, 8192n, (pos - Cn.hist() : U32), os))))),
    WCU(Arr.AR.toArr(y), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from),
    WCOPYd(e, h2, y, hy, os, hb, hO, P, hP, 8192n, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(Cn.hist()), P, HW(), hP), 13n, {==}, DW(13n, {==}), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, hp, from, hOP))

