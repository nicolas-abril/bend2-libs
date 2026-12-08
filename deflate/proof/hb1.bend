# Output length bound, part 1: bit counting for one chunk's Sink. Its
# bits are view(cka af) then a pad of at most 8 bits (entile's CKV);
# view(af) is 8 hn + cnt bits with cnt < 32 (ensb's VL), the empty stored
# block adds at most 42 bits (ensb's SEB), so the Sink's bits number at
# most 8 hn(af) + 87 (BV). See PROOF-PLAN.md (Output bound).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./ubits.bend as U
import ./topa.bend as Ta
import ./enchk.bend as Ek
import ./ensb.bend as Eo
import ./entile3.bend as E3
import ./entile6.bend as E6
import ./chunks2.bend as C2
import ../../proof-kit/nat.bend as Nt

# a - y <= a
def sub.le(a: Nat, y: Nat) -> {Nat.is_lt(Nat.sub(a, y), 1n+a) == True{} : Bool}:
  match a y:
    case 0n +y:
      {==}
    case 1n+(+b) 0n:
      Nt.le.refl(1n+b)
    case 1n+(+b) 1n+(+z):
      Arr.V.Lt.succ(Nat.sub(b, z), 1n+b, sub.le(b, z))

def padb.le(c: Nat) -> {Nat.is_lt(Wr.padb(c), 1n+8n) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+x):
      sub.le(8n, 1n+x)

def pad.le(+o: Nat) -> {Nat.is_lt(St.pad(o), 1n+7n) == True{} : Bool}:
  sub.le(7n, Nat.mod(Nat.add(o, 7n), 8n))

# the empty stored block from any offset: at most 42 bits
def EBL(+o: Nat) -> {Nat.is_lt(Sp.blen(St.encb(False{}, o, St.BS{[]})), 1n+42n) == True{} : Bool}:
  +p = St.pad(Nat.add(o, 3n))
  +T = Sp.app(Sp.bitsn(16n, U32.from_nat(St.lenb([]))), Sp.app(Sp.bitsn(16n, U32.xor(U32.from_nat(St.lenb([])), 65535)), Sp.bbits([])))
  +e = Equal.trans(Nat, Sp.blen(Sp.app(Sp.zeros(p), T)), Nat.add(Sp.blen(Sp.zeros(p)), Sp.blen(T)), Nat.add(p, 32n), Ta.blen.app(Sp.zeros(p), T),
    Equal.cong(Nat, Nat, z => Nat.add(z, Sp.blen(T)), Sp.blen(Sp.zeros(p)), p, U.zeros.len(p)))
  C2.le.rw(Sp.blen(Sp.app(Sp.zeros(p), T)), Nat.add(p, 32n), 39n, e, Nt.add.le.l(p, 7n, 32n, pad.le(Nat.add(o, 3n))))

# a pad's zeros: at most 8
def ZL(+c: Nat) -> {Nat.is_lt(Sp.blen(Sp.zeros(Wr.padb(c))), 1n+8n) == True{} : Bool}:
  C2.le.rw(Sp.blen(Sp.zeros(Wr.padb(c))), Wr.padb(c), 8n, U.zeros.len(Wr.padb(c)), padb.le(c))

def CNT(+d0: Nat, a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Wr.aw.cnt(a)), 1n+31n) == True{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      Wr.wi.cnt(d0, h, C, p, buf, cnt, dm, hw)

# (D + c) + R <= D + 87 for c <= 31, R <= 50
def TOT(+D: Nat, +c: Nat, +R: Nat, +hc: {Nat.is_lt(c, 1n+31n) == True{} : Bool}, +hR: {Nat.is_lt(R, 1n+50n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(D, c), R), 1n+Nat.add(D, 87n)) == True{} : Bool}:
  +hs = Nt.le.trans(Nat.add(c, R), Nat.add(31n, 50n), 87n, Nt.add.le(c, R, 31n, 50n, hc, hR), {==})
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(D, c), R), 1n+Nat.add(D, 87n)), Nat.is_lt(Nat.add(D, Nat.add(c, R)), 1n+Nat.add(D, 87n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.add(D, 87n)), Nat.add(Nat.add(D, c), R), Nat.add(D, Nat.add(c, R)), Arr.C4.Nat.add_assoc(D, c, R)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(D, Nat.add(c, R)), 1n+Nat.add(D, 87n)), Nat.is_lt(Nat.add(c, R), 1n+87n), True{}, E6.addl.le(D, Nat.add(c, R), 87n), hs))

# d8 a < d8 b gives a < b
def d8.lt(+a: Nat, +b: Nat, h: {Nat.is_lt(Ta.d8(a), Ta.d8(b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  +e1 = Arr.BP.dbl.lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))
  +e2 = Arr.BP.dbl.lt(Nat.double(a), Nat.double(b))
  +e3 = Arr.BP.dbl.lt(a, b)
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(Nat.double(a), Nat.double(b)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(a, b), e3),
    Equal.trans(Bool, Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(Nat.double(a), Nat.double(b)), e2),
      Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(Ta.d8(a), Ta.d8(b)), True{}, Equal.sym(Bool, Nat.is_lt(Ta.d8(a), Ta.d8(b)), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), e1), h)))

# Exported: a chunk's final bits (the last chunk's writer, or it then the
# empty stored block, then the pad) number at most 8 hn(af) + 87
def BV(+af: Wr.AW, last: Bool, +dm: Nat, +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool})
    -> {Nat.is_lt(Sp.blen(Sp.app(Wr.aw.view(Ek.cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, last)))))))), 1n+Nat.add(Ta.d8(Sk.hn(Wr.aw.h(af))), 87n)) == True{} : Bool}:
  match last:
    case True{}:
      +H = Sk.hn(Wr.aw.h(af))
      +c = U32.to_nat(Wr.aw.cnt(af))
      +Zs = Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))))
      +e = Equal.trans(Nat, Sp.blen(Sp.app(Wr.aw.view(af), Zs)), Nat.add(Sp.blen(Wr.aw.view(af)), Sp.blen(Zs)), Nat.add(Nat.add(Ta.d8(H), c), Sp.blen(Zs)),
        Ta.blen.app(Wr.aw.view(af), Zs),
        Equal.cong(Nat, Nat, z => Nat.add(z, Sp.blen(Zs)), Sp.blen(Wr.aw.view(af)), Nat.add(Ta.d8(H), c), Eo.VL(16n, af, dm, hw)))
      +hR = Nt.le.trans(Sp.blen(Zs), 8n, 50n, ZL(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))), {==})
      C2.le.rw(Sp.blen(Sp.app(Wr.aw.view(af), Zs)), Nat.add(Nat.add(Ta.d8(H), c), Sp.blen(Zs)), Nat.add(Ta.d8(H), 87n), e, TOT(Ta.d8(H), c, Sp.blen(Zs), CNT(16n, af, dm, hw), hR))
    case False{}:
      +H = Sk.hn(Wr.aw.h(af))
      +c = U32.to_nat(Wr.aw.cnt(af))
      +o = Sp.blen(Wr.aw.view(af))
      +Eb = St.encb(False{}, o, St.BS{[]})
      +Zs = Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))))
      +Rr = Nat.add(Sp.blen(Eb), Sp.blen(Zs))
      +hw2 = E3.wi.s(16n, af, 1n+dm, E3.wi.s(16n, af, dm, hw))
      +H1 = Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, False{}))))), Lk.Bd(2n+dm))
      +H2 = Nat.is_lt(Nat.add(36n, H), Lk.Bd(2n+dm))
      +hs = Arr.BP.and.r(H1, H2, E3.ROOM(af, False{}, dm, hw, hdm4, h36))
      +e2 = Equal.trans(Nat, Sp.blen(Wr.aw.view(Wr.ase(16n, af))), Sp.blen(Sp.app(Wr.aw.view(af), Eb)), Nat.add(o, Sp.blen(Eb)),
        Equal.cong(List<&2, Bool>, Nat, l => Sp.blen(l), Wr.aw.view(Wr.ase(16n, af)), Sp.app(Wr.aw.view(af), Eb), Eo.SEB(16n, af, 2n+dm, hw2, hdm4, hs)),
        Ta.blen.app(Wr.aw.view(af), Eb))
      +e = Equal.trans(Nat, Sp.blen(Sp.app(Wr.aw.view(Wr.ase(16n, af)), Zs)), Nat.add(Sp.blen(Wr.aw.view(Wr.ase(16n, af))), Sp.blen(Zs)), Nat.add(Nat.add(Ta.d8(H), c), Rr),
        Ta.blen.app(Wr.aw.view(Wr.ase(16n, af)), Zs),
        Equal.trans(Nat, Nat.add(Sp.blen(Wr.aw.view(Wr.ase(16n, af))), Sp.blen(Zs)), Nat.add(Nat.add(o, Sp.blen(Eb)), Sp.blen(Zs)), Nat.add(Nat.add(Ta.d8(H), c), Rr),
          Equal.cong(Nat, Nat, z => Nat.add(z, Sp.blen(Zs)), Sp.blen(Wr.aw.view(Wr.ase(16n, af))), Nat.add(o, Sp.blen(Eb)), e2),
          Equal.trans(Nat, Nat.add(Nat.add(o, Sp.blen(Eb)), Sp.blen(Zs)), Nat.add(o, Rr), Nat.add(Nat.add(Ta.d8(H), c), Rr),
            Arr.C4.Nat.add_assoc(o, Sp.blen(Eb), Sp.blen(Zs)),
            Equal.cong(Nat, Nat, z => Nat.add(z, Rr), o, Nat.add(Ta.d8(H), c), Eo.VL(16n, af, dm, hw)))))
      +hR = Nt.add.le(Sp.blen(Eb), Sp.blen(Zs), 42n, 8n, EBL(o), ZL(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))))
      C2.le.rw(Sp.blen(Sp.app(Wr.aw.view(Wr.ase(16n, af)), Zs)), Nat.add(Nat.add(Ta.d8(H), c), Rr), Nat.add(Ta.d8(H), 87n), e, TOT(Ta.d8(H), c, Rr, CNT(16n, af, dm, hw), hR))
