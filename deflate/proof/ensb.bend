# L7, encoder chunks, part 6: the empty stored block between chunks as
# spec bits. stored_empty appends St.encb(False, o, BS{[]}) for o the
# writer's bit length (8 per history byte plus the buffered bits), for any
# buffered count: the writer pads to the byte as the spec's pad does
# (pad8(c) == pad(8 m + c)). The block decodes (okb), is well formed as a
# non-final block (wfc) and adds no bytes. See PROOF-PLAN.md (Encoder
# chunks).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./writer.bend as Wr
import ./level0.bend as Lv
import ./lzz.bend as Y
import ./decoder.bend as Dc
import ./enloop.bend as El
import ../../proof-kit/nat.bend as Nt

# Padding
# -------

# the writer's pad to the byte is the spec's
def PD(+c: Nat) -> {Wr.pad8(c) == St.pad(c) : Nat}:
  match c:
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
    case 8n+(+x):
      Equal.trans(Nat, Wr.pad8(x), St.pad(x), St.pad(8n+x), PD(x),
        Equal.trans(Nat, St.pad(x), St.pad(Dc.r8(x)), St.pad(8n+x), Dc.pad.r8(x), Equal.sym(Nat, St.pad(8n+x), St.pad(Dc.r8(x)), Dc.pad.r8(8n+x))))

def R8D(m: Nat, +c: Nat) -> {Dc.r8(Nat.add(Wr.d8(m), c)) == Dc.r8(c) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      R8D(p, c)

# Exported: whole bytes do not change the pad
def P8(+m: Nat, +c: Nat) -> {St.pad(Nat.add(Wr.d8(m), c)) == Wr.pad8(c) : Nat}:
  Equal.trans(Nat, St.pad(Nat.add(Wr.d8(m), c)), St.pad(Dc.r8(Nat.add(Wr.d8(m), c))), Wr.pad8(c), Dc.pad.r8(Nat.add(Wr.d8(m), c)),
    Equal.trans(Nat, St.pad(Dc.r8(Nat.add(Wr.d8(m), c))), St.pad(Dc.r8(c)), Wr.pad8(c), Equal.cong(Nat, Nat, z => St.pad(z), Dc.r8(Nat.add(Wr.d8(m), c)), Dc.r8(c), R8D(m, c)),
      Equal.trans(Nat, St.pad(Dc.r8(c)), St.pad(c), Wr.pad8(c), Equal.sym(Nat, St.pad(c), St.pad(Dc.r8(c)), Dc.pad.r8(c)), Equal.sym(Nat, Wr.pad8(c), St.pad(c), PD(c)))))

# Bit lengths
# -----------

# Exported: a sound writer's bits are 8 per history byte plus its count
def VL(+d0: Nat, a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}) -> {Sp.blen(Wr.aw.view(a)) == Nat.add(Wr.d8(Sk.hn(Wr.aw.h(a))), U32.to_nat(Wr.aw.cnt(a))) : Nat}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +c = U32.to_nat(cnt)
      +h32 = Y.lt.asym(c, 32n, Wr.wi.cnt(d0, h, C, p, buf, cnt, dm, hw))
      Equal.trans(Nat, Sp.blen(Sp.app(Wr.hb(h), U.take(c, U.ub(buf)))), Nat.add(Sp.blen(Wr.hb(h)), Sp.blen(U.take(c, U.ub(buf)))), Nat.add(Wr.d8(Sk.hn(h)), c),
        El.blen.app(Wr.hb(h), U.take(c, U.ub(buf))),
        Equal.trans(Nat, Nat.add(Sp.blen(Wr.hb(h)), Sp.blen(U.take(c, U.ub(buf)))), Nat.add(Wr.d8(Sk.hn(h)), Sp.blen(U.take(c, U.ub(buf)))), Nat.add(Wr.d8(Sk.hn(h)), c),
          Equal.cong(Nat, Nat, z => Nat.add(z, Sp.blen(U.take(c, U.ub(buf)))), Sp.blen(Wr.hb(h)), Wr.d8(Sk.hn(h)), Lv.blen.hb(h)),
          Equal.cong(Nat, Nat, z => Nat.add(Wr.d8(Sk.hn(h)), z), Sp.blen(U.take(c, U.ub(buf))), c, U.take.len(c, U.ub(buf), U.ub.len.lt(buf, c, h32)))))

# the header bits 0, 00: se2's bits
def SE2V(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.aw.view(Wr.se2(d0, a)) == Sp.app(Sp.app(Wr.aw.view(a), Sp.bitsn(1n, 0)), Sp.bitsn(2n, 0)) : List<&2, Bool>}:
  +w1 = Wr.PUTA.wi(d0, a, 0, 1, dm, hw, {==}, {==}, hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs))
  Equal.trans(List<&2, Bool>, Wr.aw.view(Wr.apA(d0, Wr.se1(d0, a), 0, 2)), Sp.app(Wr.aw.view(Wr.se1(d0, a)), Sp.bitsn(2n, 0)), Sp.app(Sp.app(Wr.aw.view(a), Sp.bitsn(1n, 0)), Sp.bitsn(2n, 0)),
    Wr.PUTA.view(d0, Wr.se1(d0, a), 0, 2, dm, w1, {==}),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, Sp.bitsn(2n, 0)), Wr.aw.view(Wr.se1(d0, a)), Sp.app(Wr.aw.view(a), Sp.bitsn(1n, 0)), Wr.PUTA.view(d0, a, 0, 1, dm, hw, {==})))

def SE2W(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.wi(d0, Wr.se2(d0, a), dm) == True{} : Bool}:
  +B = Lk.Bd(dm)
  +s1 = Wr.PUTA.slS(d0, a, 0, 1, 32n, B, hs)
  +w1 = Wr.PUTA.wi(d0, a, 0, 1, dm, hw, {==}, {==}, hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, hs))
  Wr.PUTA.wi(d0, Wr.se1(d0, a), 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(Wr.se1(d0, a)))), B, s1))

# Exported: the pad after the header is the spec's pad from o + 3
def PADE(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.pad8(U32.to_nat(Wr.aw.cnt(Wr.se2(d0, a)))) == St.pad(Nat.add(Sp.blen(Wr.aw.view(a)), 3n)) : Nat}:
  +a2 = Wr.se2(d0, a)
  +o = Sp.blen(Wr.aw.view(a))
  +c2 = U32.to_nat(Wr.aw.cnt(a2))
  +m2 = Sk.hn(Wr.aw.h(a2))
  +V = Wr.aw.view(a)
  +eb = Equal.trans(Nat, Sp.blen(Wr.aw.view(a2)), Sp.blen(Sp.app(Sp.app(V, Sp.bitsn(1n, 0)), Sp.bitsn(2n, 0))), Nat.add(o, 3n),
    Equal.cong(List<&2, Bool>, Nat, l => Sp.blen(l), Wr.aw.view(a2), Sp.app(Sp.app(V, Sp.bitsn(1n, 0)), Sp.bitsn(2n, 0)), SE2V(d0, a, dm, hw, hdm30, hs)),
    Equal.trans(Nat, Sp.blen(Sp.app(Sp.app(V, Sp.bitsn(1n, 0)), Sp.bitsn(2n, 0))), Nat.add(Sp.blen(Sp.app(V, Sp.bitsn(1n, 0))), 2n), Nat.add(o, 3n),
      El.blen.app(Sp.app(V, Sp.bitsn(1n, 0)), Sp.bitsn(2n, 0)),
      Equal.trans(Nat, Nat.add(Sp.blen(Sp.app(V, Sp.bitsn(1n, 0))), 2n), Nat.add(Nat.add(o, 1n), 2n), Nat.add(o, 3n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 2n), Sp.blen(Sp.app(V, Sp.bitsn(1n, 0))), Nat.add(o, 1n), El.blen.app(V, Sp.bitsn(1n, 0))),
        Arr.C4.Nat.add_assoc(o, 1n, 2n))))
  +el = Equal.trans(Nat, Nat.add(Wr.d8(m2), c2), Sp.blen(Wr.aw.view(a2)), Nat.add(o, 3n), Equal.sym(Nat, Sp.blen(Wr.aw.view(a2)), Nat.add(Wr.d8(m2), c2), VL(d0, a2, dm, SE2W(d0, a, dm, hw, hdm30, hs))), eb)
  Equal.trans(Nat, Wr.pad8(c2), St.pad(Nat.add(Wr.d8(m2), c2)), St.pad(Nat.add(o, 3n)), Equal.sym(Nat, St.pad(Nat.add(Wr.d8(m2), c2)), Wr.pad8(c2), P8(m2, c2)),
    Equal.cong(Nat, Nat, z => St.pad(z), Nat.add(Wr.d8(m2), c2), Nat.add(o, 3n), el))

# The block
# ---------

# Exported: stored_empty's bits are the spec's empty stored block (not
# final) at the writer's bit offset
def SEB(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.aw.view(Wr.ase(d0, a)) == Sp.app(Wr.aw.view(a), St.encb(False{}, Sp.blen(Wr.aw.view(a)), St.BS{[]})) : List<&2, Bool>}:
  +V = Wr.aw.view(a)
  +b1 = Sp.bitsn(1n, 0)
  +b2 = Sp.bitsn(2n, 0)
  +Zp = Sp.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(Wr.se2(d0, a)))))
  +B0 = Sp.bitsn(8n, Sk.bv(Wr.Z8()))
  +B1 = Sp.bitsn(8n, Sk.bv(Wr.O8()))
  +T1 = Sp.app(B1, B1)
  +T2 = Sp.app(B0, T1)
  +T3 = Sp.app(B0, T2)
  +T4 = Sp.app(Zp, T3)
  +T5 = Sp.app(b2, T4)
  +R0 = Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), B0), B0), B1), B1)
  +R1 = Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), B0), B0), T1)
  +R2 = Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), B0), T2)
  +R3 = Sp.app(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), T3)
  +R4 = Sp.app(Sp.app(Sp.app(V, b1), b2), T4)
  +R5 = Sp.app(Sp.app(V, b1), T5)
  +R6 = Sp.app(V, Sp.app(b1, T5))
  +Tl = Sp.app(Sp.bitsn(16n, U32.from_nat(St.lenb([]))), Sp.app(Sp.bitsn(16n, U32.xor(U32.from_nat(St.lenb([])), 65535)), Sp.bbits([])))
  +Pz = Sp.zeros(St.pad(Nat.add(Sp.blen(V), 3n)))
  +W1 = Sp.app(b1, Sp.app(b2, Sp.app(Pz, T3)))
  +W2 = Sp.app(b1, Sp.app(b2, Sp.app(Pz, Tl)))
  +ew = Equal.trans(List<&2, Bool>, Sp.app(b1, T5), W1, W2,
    Equal.cong(Nat, List<&2, Bool>, k => Sp.app(b1, Sp.app(b2, Sp.app(Sp.zeros(k), T3))), Wr.pad8(U32.to_nat(Wr.aw.cnt(Wr.se2(d0, a)))), St.pad(Nat.add(Sp.blen(V), 3n)), PADE(d0, a, dm, hw, hdm30, hs)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(b1, Sp.app(b2, Sp.app(Pz, l))), T3, Tl, {==}))
  Equal.trans(List<&2, Bool>, Wr.aw.view(Wr.ase(d0, a)), R0, Sp.app(V, W2), Wr.SE.view(d0, a, dm, hw, hdm30, hs),
    Equal.trans(List<&2, Bool>, R0, R1, Sp.app(V, W2), U.app.assoc(Sp.app(Sp.app(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), B0), B0), B1, B1),
      Equal.trans(List<&2, Bool>, R1, R2, Sp.app(V, W2), U.app.assoc(Sp.app(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), B0), B0, T1),
        Equal.trans(List<&2, Bool>, R2, R3, Sp.app(V, W2), U.app.assoc(Sp.app(Sp.app(Sp.app(V, b1), b2), Zp), B0, T2),
          Equal.trans(List<&2, Bool>, R3, R4, Sp.app(V, W2), U.app.assoc(Sp.app(Sp.app(V, b1), b2), Zp, T3),
            Equal.trans(List<&2, Bool>, R4, R5, Sp.app(V, W2), U.app.assoc(Sp.app(V, b1), b2, T4),
              Equal.trans(List<&2, Bool>, R5, R6, Sp.app(V, W2), U.app.assoc(V, b1, T5),
                Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(V, l), Sp.app(b1, T5), W2, ew))))))))

# Exported: as a one-block stream
def SEE(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.aw.view(Wr.ase(d0, a)) == Sp.app(Wr.aw.view(a), St.enc([St.Fb{False{}, St.BS{[]}}], Sp.blen(Wr.aw.view(a)))) : List<&2, Bool>}:
  +E = St.encb(False{}, Sp.blen(Wr.aw.view(a)), St.BS{[]})
  Equal.trans(List<&2, Bool>, Wr.aw.view(Wr.ase(d0, a)), Sp.app(Wr.aw.view(a), E), Sp.app(Wr.aw.view(a), St.enc([St.Fb{False{}, St.BS{[]}}], Sp.blen(Wr.aw.view(a)))),
    SEB(d0, a, dm, hw, hdm30, hs),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(Wr.aw.view(a), l), E, Sp.app(E, []), Equal.sym(List<&2, Bool>, Sp.app(E, []), E, U.app.nil(E))))

# Exported: the block decodes, adds no bytes, and is a well formed
# non-final part
def OKB(+h: List<&2, U32>, +Q: Nat) -> {Dc.okb(St.BS{[]}, h, Q) == True{} : Bool}:
  {==}

def SEM(+h: List<&2, U32>) -> {St.sem([St.Fb{False{}, St.BS{[]}}], h) == h : List<&2, U32>}:
  {==}

def WFE(+h: List<&2, U32>, +Q: Nat) -> {El.wfc([St.Fb{False{}, St.BS{[]}}], h, Q, False{}) == True{} : Bool}:
  {==}

# Exported: after the empty stored block no bits wait (the chunk's Sink
# ends on a byte without padding)
def PZ(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(d0, Wr.ase(d0, a))))) == 0n : Nat}:
  +A3 = Wr.se3(d0, a)
  +A4 = Wr.abyte(d0, A3, Wr.Z8())
  +A5 = Wr.abyte(d0, A4, Wr.Z8())
  +A6 = Wr.abyte(d0, A5, Wr.O8())
  +A = Wr.ase(d0, a)
  +cU = Equal.trans(U32, Wr.aw.cnt(A), Wr.aw.cnt(A6), Wr.aw.cnt(A3), Wr.BYTEA.cnt(d0, A6, Wr.O8()),
    Equal.trans(U32, Wr.aw.cnt(A6), Wr.aw.cnt(A5), Wr.aw.cnt(A3), Wr.BYTEA.cnt(d0, A5, Wr.O8()),
      Equal.trans(U32, Wr.aw.cnt(A5), Wr.aw.cnt(A4), Wr.aw.cnt(A3), Wr.BYTEA.cnt(d0, A4, Wr.Z8()), Wr.BYTEA.cnt(d0, A3, Wr.Z8()))))
  +c0 = Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(A)), U32.to_nat(Wr.aw.cnt(A3)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(A), Wr.aw.cnt(A3), cU), Wr.ALA.cnt(d0, Wr.se2(d0, a), dm, SE2W(d0, a, dm, hw, hdm30, hs)))
  +g = Wr.lt8.ge(Wr.aw.cnt(A), Equal.trans(Bool, Nat.is_lt(U32.to_nat(Wr.aw.cnt(A)), 8n), Nat.is_lt(0n, 8n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 8n), U32.to_nat(Wr.aw.cnt(A)), 0n, c0), {==}))
  +ed = Equal.cong(Bool, U32, m => Wr.aw.cnt(Wr.afl(4n, d0, A, m)), U32.is_ge(Wr.aw.cnt(A), 8), False{}, g)
  Equal.trans(Nat, Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(d0, A)))), Wr.padb(U32.to_nat(Wr.aw.cnt(A))), 0n,
    Equal.cong(U32, Nat, x => Wr.padb(U32.to_nat(x)), Wr.aw.cnt(Wr.drain(d0, A)), Wr.aw.cnt(A), ed),
    Equal.cong(Nat, Nat, z => Wr.padb(z), U32.to_nat(Wr.aw.cnt(A)), 0n, c0))

# Byte-aligned offsets
# --------------------

def PE(+m: Nat, +o: Nat) -> {St.pad(Nat.add(Nat.add(Wr.d8(m), o), 3n)) == St.pad(Nat.add(o, 3n)) : Nat}:
  Equal.trans(Nat, St.pad(Nat.add(Nat.add(Wr.d8(m), o), 3n)), St.pad(Nat.add(Wr.d8(m), Nat.add(o, 3n))), St.pad(Nat.add(o, 3n)),
    Equal.cong(Nat, Nat, z => St.pad(z), Nat.add(Nat.add(Wr.d8(m), o), 3n), Nat.add(Wr.d8(m), Nat.add(o, 3n)), Arr.C4.Nat.add_assoc(Wr.d8(m), o, 3n)),
    Equal.trans(Nat, St.pad(Nat.add(Wr.d8(m), Nat.add(o, 3n))), Wr.pad8(Nat.add(o, 3n)), St.pad(Nat.add(o, 3n)), P8(m, Nat.add(o, 3n)), PD(Nat.add(o, 3n))))

def EB8(+fin: Bool, +m: Nat, +o: Nat, b: St.Blk) -> {St.encb(fin, Nat.add(Wr.d8(m), o), b) == St.encb(fin, o, b) : List<&2, Bool>}:
  match b:
    case St.BS{+bs}:
      Equal.cong(Nat, List<&2, Bool>, k => Sp.app([fin, False{}, False{}], Sp.app(Sp.zeros(k), Sp.app(Sp.bitsn(16n, U32.from_nat(St.lenb(bs))), Sp.app(Sp.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Sp.bbits(bs))))), St.pad(Nat.add(Nat.add(Wr.d8(m), o), 3n)), St.pad(Nat.add(o, 3n)), PE(m, o))
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# Exported: a stream's bits from a byte-aligned offset are the same as
# from its remainder (from 8 m + o as from o)
def ENC8(fs: List<&2, St.Fb>, +m: Nat, +o: Nat) -> {St.enc(fs, Nat.add(Wr.d8(m), o)) == St.enc(fs, o) : List<&2, Bool>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +O1 = Nat.add(Wr.d8(m), o)
          +E = St.encb(fin, o, b)
          +L = Sp.blen(E)
          Equal.trans(List<&2, Bool>, Sp.app(St.encb(fin, O1, b), St.enc(r, Nat.add(O1, Sp.blen(St.encb(fin, O1, b))))), Sp.app(E, St.enc(r, Nat.add(O1, L))), Sp.app(E, St.enc(r, Nat.add(o, L))),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, x => Sp.app(x, St.enc(r, Nat.add(O1, Sp.blen(x)))), St.encb(fin, O1, b), E, EB8(fin, m, o, b)),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(E, l), St.enc(r, Nat.add(O1, L)), St.enc(r, Nat.add(o, L)),
              Equal.trans(List<&2, Bool>, St.enc(r, Nat.add(O1, L)), St.enc(r, Nat.add(Wr.d8(m), Nat.add(o, L))), St.enc(r, Nat.add(o, L)),
                Equal.cong(Nat, List<&2, Bool>, k => St.enc(r, k), Nat.add(O1, L), Nat.add(Wr.d8(m), Nat.add(o, L)), Arr.C4.Nat.add_assoc(Wr.d8(m), o, L)),
                ENC8(r, m, Nat.add(o, L)))))
