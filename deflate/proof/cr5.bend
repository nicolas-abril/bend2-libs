# The model against SPEC.bend, blocks (PROOF-PLAN.md, "SPEC.bend and the
# model", law conforms): a well-formed model block (okb), written by encb
# with its zero padding and followed by any bits, is a SPEC `Block`, its
# output the block's semantics. The converse of cs9 and cs10.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./hfix.bend as Hf
import ./header.bend as Hh
import ./hdyn.bend as Hy
import ./hbits.bend as Hi
import ./decoder.bend as Dc
import ./tables.bend as Tb
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs4.bend as C4
import ./cs5.bend as C5
import ./cs9.bend as C9
import ./cs10.bend as C10
import ./cr1.bend as R1
import ./cr2.bend as R2
import ./cr3.bend as R3
import ./cr4.bend as R4
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Numbers
# -------

def dbl.lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(Nat.double(a), Nat.double(b)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(a, b), Nat.cmp(Nat.double(a), Nat.double(b)), Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Nt.dbl.cmp(a, b))), h)

# a word's increment, below the top (the bound U is 2^n, kept opaque: a
# closed 2^32 must not be expanded)
def w.inc(+n: Nat, +w: Word(n), +U: Nat, +eU: {Arr.C4.Nat.up(n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+Word.to_nat(n, w), U) == True{} : Bool}) -> {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      Arr.C1.Bool.clash.ft({Word.to_nat(0n, Word.inc(0n, WNil{})) == 1n+Word.to_nat(0n, WNil{}) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(1n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n, z), 1n, U, eU), h))
    case 1n+(+p) WCon{+b, +t}:
      match b:
        case False{}:
          {==}
        case True{}:
          +T = Word.to_nat(p, t)
          +h1 = Equal.trans(Bool, Nat.is_lt(Nat.double(1n+T), Nat.double(Arr.C4.Nat.up(p, 1n))), Nat.is_lt(2n+Nat.double(T), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(2n+Nat.double(T), z), Nat.double(Arr.C4.Nat.up(p, 1n)), U, eU), h)
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.inc(p, t)), 1n+T, w.inc(p, t, Arr.C4.Nat.up(p, 1n), {==}, dbl.lt(1n+T, Arr.C4.Nat.up(p, 1n), h1)))

def u.inc(+x: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+U32.to_nat(x), U) == True{} : Bool}) -> {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  match x:
    case U32{+w}:
      w.inc(32n, w, U, eU, h)

# to_nat inverts from_nat below 2^32
def tn.fn(+m: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(m, U) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(m)) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +ih = tn.fn(k, U, eU, Pk.lt.pred(k, U, h))
      +e1 = Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(k)), k, ih)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(k))), 1n+U32.to_nat(U32.from_nat(k)), 1n+k, u.inc(U32.from_nat(k), U, eU, Nt.lt.rw(1n+U32.to_nat(U32.from_nat(k)), 1n+k, U, e1, h)), e1)

def le15.lt(+x: Nat, +h: {Nat.is_le(x, 15n) == True{} : Bool}) -> {Nat.is_lt(x, 40n) == True{} : Bool}:
  match x:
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
    case 16n+(+m):
      Arr.C1.Bool.clash.ft({Nat.is_lt(16n+m, 40n) == True{} : Bool}, h)

# Bytes
# -----

def w.and.le(+n: Nat, +w: Word(n), +m: Word(n)) -> {Nat.is_lt(Word.to_nat(n, Word.and(n, w, m)), 1n+Word.to_nat(n, m)) == True{} : Bool}:
  match n w m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      Nt.lt.succ(Nat.double(Word.to_nat(p, Word.and(p, s, t))), 1n+Nat.double(Word.to_nat(p, t)), Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t)))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))

def u.and.le(+x: U32, +m: U32) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)) == True{} : Bool}:
  match x m:
    case U32{+w} U32{+v}:
      w.and.le(32n, w, v)

# a word that is its own low byte is a byte
def byte.lt(+b: U32, +h: {U32.is_eq(U32.and(b, 255), b) == True{} : Bool}) -> {U32.is_lt(b, 256) == True{} : Bool}:
  +e = Nt.ueq(U32.and(b, 255), b, h)
  Equal.trans(Bool, U32.is_lt(b, 256), Nat.is_lt(U32.to_nat(b), 256n), True{}, Arr.AR.u32.lt(b, 256),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), 256n), Nat.is_lt(U32.to_nat(U32.and(b, 255)), 256n), True{}, Equal.cong(U32, Bool, u => Nat.is_lt(U32.to_nat(u), 256n), b, U32.and(b, 255), Equal.sym(U32, U32.and(b, 255), b, e)), u.and.le(b, 255)))

def isb.bok(+bs: List<&2, U32>, +h: {Dc.bok(bs) == True{} : Bool}) -> {Sp.is_bytes(bs) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Arr.BP.and.mk(U32.is_lt(b, 256), Sp.is_bytes(t), byte.lt(b, Arr.BP.and.l(U32.is_eq(U32.and(b, 255), b), Dc.bok(t), h)), isb.bok(t, Arr.BP.and.r(U32.is_eq(U32.and(b, 255), b), Dc.bok(t), h)))

# Padding
# -------

def padz8(+y: Nat, +h: {Nat.is_lt(y, 8n) == True{} : Bool}) -> {Dc.r8(Nat.add(y, St.pad(y))) == 0n : Nat}:
  match y:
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
    case 8n+(+m):
      Arr.C1.Bool.clash.ft({Dc.r8(Nat.add(8n+m, St.pad(8n+m))) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Arr.V.Lt.no0(m)), h))

def padl8(+y: Nat, +h: {Nat.is_lt(y, 8n) == True{} : Bool}) -> {Nat.is_lt(St.pad(y), 8n) == True{} : Bool}:
  match y:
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
    case 8n+(+m):
      Arr.C1.Bool.clash.ft({Nat.is_lt(St.pad(8n+m), 8n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Arr.V.Lt.no0(m)), h))

# the padding reaches a byte boundary
def pad.z(+x: Nat) -> {Dc.r8(Nat.add(x, St.pad(x))) == 0n : Nat}:
  Equal.trans(Nat, Dc.r8(Nat.add(x, St.pad(x))), Dc.r8(Nat.add(Dc.r8(x), St.pad(x))), 0n, Dc.r8.add(x, St.pad(x)),
    Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(x), St.pad(x))), Dc.r8(Nat.add(Dc.r8(x), St.pad(Dc.r8(x)))), 0n, Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(Dc.r8(x), z)), St.pad(x), St.pad(Dc.r8(x)), Dc.pad.r8(x)), padz8(Dc.r8(x), Dc.r8.lt(x))))

def pad.lt(+x: Nat) -> {Nat.is_lt(St.pad(x), 8n) == True{} : Bool}:
  Nt.lt.rw(St.pad(x), St.pad(Dc.r8(x)), 8n, Dc.pad.r8(x), padl8(Dc.r8(x), Dc.r8.lt(x)))

# what follows a stored block's padding is whole bytes
def al.b2(+X: Nat, +BL: Nat, +h: {Dc.r8(Nat.add(X, Nat.add(St.pad(X), BL))) == 0n : Nat}) -> {Dc.r8(BL) == 0n : Nat}:
  +PL = St.pad(X)
  +e1 = Equal.sym(Nat, Nat.add(Nat.add(X, PL), BL), Nat.add(X, Nat.add(PL, BL)), Arr.C4.Nat.add_assoc(X, PL, BL))
  Equal.trans(Nat, Dc.r8(BL), Dc.r8(Nat.add(Dc.r8(Nat.add(X, PL)), BL)), 0n, Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(z, BL)), 0n, Dc.r8(Nat.add(X, PL)), Equal.sym(Nat, Dc.r8(Nat.add(X, PL)), 0n, pad.z(X))),
    Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(Nat.add(X, PL)), BL)), Dc.r8(Nat.add(Nat.add(X, PL), BL)), 0n, Equal.sym(Nat, Dc.r8(Nat.add(Nat.add(X, PL), BL)), Dc.r8(Nat.add(Dc.r8(Nat.add(X, PL)), BL)), Dc.r8.add(Nat.add(X, PL), BL)),
      Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(X, PL), BL)), Dc.r8(Nat.add(X, Nat.add(PL, BL))), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), Nat.add(Nat.add(X, PL), BL), Nat.add(X, Nat.add(PL, BL)), Equal.sym(Nat, Nat.add(X, Nat.add(PL, BL)), Nat.add(Nat.add(X, PL), BL), e1)), h)))

# 16-bit fields
# -------------

def val16(+x: U32, +hz: {U32.shrn(x, 16n) == 0 : U32}) -> {S.val(S.bitsn(16n, x)) == U32.to_nat(x) : Nat}:
  Equal.trans(Nat, S.val(S.bitsn(16n, x)), S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), U32.to_nat(x),
    Equal.sym(Nat, S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), S.val(S.bitsn(16n, x)), RB.val.zeros(S.bitsn(16n, x), 16n)),
    Equal.trans(Nat, S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), S.val(S.bitsn(32n, x)), U32.to_nat(x),
      Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.app(S.bitsn(16n, x), S.zeros(16n)), S.bitsn(32n, x), Equal.sym(List<&2, Bool>, S.bitsn(Nat.add(16n, 16n), x), S.app(S.bitsn(16n, x), S.zeros(16n)), RB.hi(16n, 16n, x, hz))),
      RB.val.u32(x)))

def bits16(+v: U32, +bits: List<&2, Bool>, +rest: List<&2, Bool>, +hz: {U32.shrn(v, 16n) == 0 : U32}, +hb: {bits == S.app(S.bitsn(16n, v), rest) : List<&2, Bool>}) -> Sp.Bits<16n, bits, v, rest>:
  +ex = S.bitsn(16n, v)
  +eL = Equal.trans(Nat, List.length(&2, Bool, ex), S.blen(ex), 16n, C1.len.eq(ex), RB.bits.len(16n, v))
  +hl = Nt.lt.rw(S.blen(ex), 16n, 32n, RB.bits.len(16n, v), {==})
  +eV = Nt.uinj(Sp.lsb(ex), v, Equal.trans(Nat, U32.to_nat(Sp.lsb(ex)), S.val(ex), U32.to_nat(v), C1.lsb.nat(ex, hl), val16(v, hz)))
  Sp.Bits{ex, eL, Equal.trans(List<&2, Bool>, bits, S.app(ex, rest), List.append(&2, Bool, ex, rest), hb, Equal.sym(List<&2, Bool>, List.append(&2, Bool, ex, rest), S.app(ex, rest), C1.app.eq(ex, rest))), eV}

# 2^d both ways, instantiated rather than computed (a closed 2^16 must not
# be expanded)
def P2.up(d: Nat) -> {Arr.AR.P2(d) == Arr.C4.Nat.up(d, 1n) : Nat}:
  {==}

def p2.up(+d: Nat) -> {S.p2(d) == Arr.C4.Nat.up(d, 1n) : Nat}:
  Equal.trans(Nat, S.p2(d), Arr.AR.P2(d), Arr.C4.Nat.up(d, 1n), Hi.p2.P2(d), P2.up(d))

def u16.lt.u32() -> {Nat.is_lt(Arr.C4.Nat.up(16n, 1n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(16n, 1n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Arr.AR.P2(16n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Arr.C4.Nat.up(16n, 1n), Arr.AR.P2(16n), Equal.sym(Nat, Arr.AR.P2(16n), Arr.C4.Nat.up(16n, 1n), P2.up(16n))), Nt.p2up(16n, 32n, {==}))

# a stored block's LEN is below 2^16
def len16(+n: Nat, +hL: {Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(n))), n) == True{} : Bool}) -> {Nat.is_lt(n, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}:
  +A = S.bitsn(16n, U32.from_nat(n))
  +eN = Equal.sym(Nat, S.val(A), n, Tb.eqn(S.val(A), n, hL))
  +h1 = Equal.trans(Bool, Nat.is_lt(S.val(A), S.p2(16n)), Nat.is_lt(S.val(A), S.p2(S.blen(A))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.val(A), S.p2(z)), 16n, S.blen(A), Equal.sym(Nat, S.blen(A), 16n, RB.bits.len(16n, U32.from_nat(n)))), C1.val.lt(A))
  +h2 = Nt.lt.rw(n, S.val(A), S.p2(16n), eN, h1)
  Equal.trans(Bool, Nat.is_lt(n, Arr.C4.Nat.up(16n, 1n)), Nat.is_lt(n, S.p2(16n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(n, z), Arr.C4.Nat.up(16n, 1n), S.p2(16n), Equal.sym(Nat, S.p2(16n), Arr.C4.Nat.up(16n, 1n), p2.up(16n))), h2)

# Stored blocks
# -------------

def sto.mk(+o: Nat, +bs: List<&2, U32>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hbok: {Dc.bok(bs) == True{} : Bool}, +hL: {Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)) == True{} : Bool}, +hs: {St.onto(out2, []) == St.onto(bs, St.onto(out, [])) : List<&2, U32>},
    +hal: {Dc.r8(Nat.add(o, 3n+S.blen(S.app(S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))), rest)))) == 0n : Nat})
    -> Sp.Block<out, Con{False{}, Con{False{}, S.app(S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))), rest)}}, out2, rest>:
  +n = St.lenb(bs)
  +X = Nat.add(o, 3n)
  +Z = S.zeros(St.pad(X))
  +A = S.bitsn(16n, U32.from_nat(n))
  +B = S.bitsn(16n, U32.xor(U32.from_nat(n), 65535))
  +C = S.bbits(bs)
  +b1 = S.app(S.app(Z, S.app(A, S.app(B, C))), rest)
  +b2 = S.app(A, S.app(B, S.app(C, rest)))
  +ea = Equal.sym(List<&2, Bool>, S.app(Z, b2), b1, C9.asc4(Z, A, B, C, rest))
  +hp = Equal.trans(List<&2, Bool>, b1, S.app(Z, b2), List.append(&2, Bool, Z, b2), ea, Equal.sym(List<&2, Bool>, List.append(&2, Bool, Z, b2), S.app(Z, b2), C1.app.eq(Z, b2)))
  +hpl = Nt.lt.rw(List.length(&2, Bool, Z), St.pad(X), 8n, Equal.trans(Nat, List.length(&2, Bool, Z), S.blen(Z), St.pad(X), C1.len.eq(Z), RB.zeros.len(St.pad(X))), pad.lt(X))
  +BL = S.blen(b2)
  +eb1 = Equal.trans(Nat, S.blen(b1), S.blen(S.app(Z, b2)), Nat.add(St.pad(X), BL), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), b1, S.app(Z, b2), ea),
    Equal.trans(Nat, S.blen(S.app(Z, b2)), Nat.add(S.blen(Z), BL), Nat.add(St.pad(X), BL), RB.app.len(Z, b2), Equal.cong(Nat, Nat, z => Nat.add(z, BL), S.blen(Z), St.pad(X), RB.zeros.len(St.pad(X)))))
  +e3 = Equal.trans(Nat, Nat.add(X, Nat.add(St.pad(X), BL)), Nat.add(X, S.blen(b1)), Nat.add(o, 3n+S.blen(b1)), Equal.cong(Nat, Nat, z => Nat.add(X, z), Nat.add(St.pad(X), BL), S.blen(b1), Equal.sym(Nat, S.blen(b1), Nat.add(St.pad(X), BL), eb1)), Arr.C4.Nat.add_assoc(o, 3n, S.blen(b1)))
  +hbl = al.b2(X, BL, Equal.trans(Nat, Dc.r8(Nat.add(X, Nat.add(St.pad(X), BL))), Dc.r8(Nat.add(o, 3n+S.blen(b1))), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), Nat.add(X, Nat.add(St.pad(X), BL)), Nat.add(o, 3n+S.blen(b1)), e3), hal))
  +ha = Equal.trans(Nat, Nat.mod(List.length(&2, Bool, b2), 8n), Dc.r8(List.length(&2, Bool, b2)), 0n, C9.r8.mod(List.length(&2, Bool, b2)),
    Equal.trans(Nat, Dc.r8(List.length(&2, Bool, b2)), Dc.r8(BL), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), List.length(&2, Bool, b2), BL, C1.len.eq(b2)), hbl))
  +h16 = len16(n, hL)
  +tn = tn.fn(n, Arr.C4.Nat.up(32n, 1n), {==}, Arr.BP.lt.trans(n, Arr.C4.Nat.up(16n, 1n), Arr.C4.Nat.up(32n, 1n), h16, u16.lt.u32()))
  +hz = L0l.sh16(U32.from_nat(n), Nt.lt.rw(U32.to_nat(U32.from_nat(n)), n, Arr.C4.Nat.up(16n, 1n), tn, h16))
  +hyl = Equal.trans(Nat, List.length(&2, U32, bs), n, U32.to_nat(U32.from_nat(n)), Equal.sym(Nat, n, List.length(&2, U32, bs), C9.lenb.len(bs)), Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, tn))
  +hy = Equal.sym(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(bs), rest), S.app(C, rest), Equal.trans(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(bs), rest), S.app(Sp.bits_of(bs), rest), S.app(C, rest), C1.app.eq(Sp.bits_of(bs), rest), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, rest), Sp.bits_of(bs), C, C1.bo.eq(bs))))
  +ho = R2.onto.inj(out2, List.append(&2, U32, out, bs), Equal.trans(List<&2, U32>, St.onto(out2, []), St.onto(bs, St.onto(out, [])), St.onto(List.append(&2, U32, out, bs), []), hs, Equal.sym(List<&2, U32>, St.onto(List.append(&2, U32, out, bs), []), St.onto(bs, St.onto(out, [])), C5.onto.app(out, bs, []))))
  Sp.Stored{b1, R1.bits.mk(2n, 0, Con{False{}, Con{False{}, b1}}, b1, {==}, {==}, {==}), Z, b2, hp, hpl, ha,
    U32.from_nat(n), S.app(B, S.app(C, rest)), bits16(U32.from_nat(n), b2, S.app(B, S.app(C, rest)), hz, {==}),
    U32.xor(U32.from_nat(n), 65535), S.app(C, rest), bits16(U32.xor(U32.from_nat(n), 65535), S.app(B, S.app(C, rest)), S.app(C, rest), L0.xz(U32.from_nat(n), hz), {==}), {==},
    bs, isb.bok(bs, hbok), hyl, hy, ho}

# Fixed blocks
# ------------

def fix.mk(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +ts: List<&2, St.Tk>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hw: {Hb.tsw(ts, St.fixlit(), St.fixdst(), St.onto(out, [])) == True{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool}, +hs: {St.onto(out2, []) == St.tsem(ts, St.onto(out, [])) : List<&2, U32>})
    -> Sp.Block<out, Con{True{}, Con{False{}, S.app(St.encts(St.fixlit(), St.fixdst(), ts), rest)}}, out2, rest>:
  +b1 = S.app(St.encts(St.fixlit(), St.fixdst(), ts), rest)
  +hv1 = Equal.trans(Bool, S.hvalid(Hl.mt(Sp.FIXED_LL()), P), S.hvalid(St.fixlit(), P), True{}, Equal.cong(List<&2, Nat>, Bool, l => S.hvalid(l, P), Hl.mt(Sp.FIXED_LL()), St.fixlit(), C4.fix.ll()), Hf.FL.valid(P, eP))
  +hv2 = C2.cok(Sp.FIXED_DL(), P, eP, {==}, {==})
  Sp.Fixed{b1, R1.bits.mk(2n, 1, Con{True{}, Con{False{}, b1}}, b1, {==}, {==}, {==}),
    R2.codes.mk(Sp.FIXED_LL(), Sp.FIXED_DL(), St.fixlit(), St.fixdst(), C4.fix.ll(), R2.fix.dvr(), P, eP, hv1, {==}, hv2, {==}, ts, out, out2, rest, hw, hx, hs)}
