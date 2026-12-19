# A region's reader is not mid-byte (PAR-PLAN.md 10, step 11's hxk): the
# arithmetic. A reader is mid-byte when it holds more bits than it has
# read bytes (8 bp < bc: bits from before its view). Its view of the input
# (Hb.rview) is its bc bits then the bytes from bp, so 8 bp - bc, its bit
# position, did not fall while the view got no longer (MONO): a reader
# not mid-byte stays so. A fresh one is not: at a byte (bc = 0, MID0), or
# a restart at bit j of byte b (bp = b + 1, bc = 8 - j: MIDR).
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/topa.bend as Ta
import ../../../proof-kit/nat.bend as Nt
import ../../proof/aseg.bend as As
import ../../proof/chk.bend as Pck

# Exported: a reader is mid-byte
def mid(+r: Hb.RS) -> Bool:
  Nat.is_lt(Ta.d8(Hb.rP(r)), Hb.rC(r))

# The arithmetic
# --------------

def M8(x: Nat) -> {Nat.mul(x, 8n) == Ta.d8(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 8n+y, Nat.mul(p, 8n), Ta.d8(p), M8(p))

def SA(k: Nat, m: Nat, h: {Nat.is_lt(k, 1n+m) == True{} : Bool}) -> {Nat.add(k, Nat.sub(m, k)) == m : Nat}:
  match k:
    case 0n:
      match m:
        case 0n:
          {==}
        case 1n+(+q):
          {==}
    case 1n+(+j):
      match m:
        case 0n:
          Nt.lt0.no({Nat.add(1n+j, Nat.sub(0n, 1n+j)) == 0n : Nat}, j, h)
        case 1n+(+q):
          Equal.cong(Nat, Nat, y => 1n+y, Nat.add(j, Nat.sub(q, j)), q, SA(j, q, h))

def CANC(c: Nat, +x: Nat, +y: Nat, h: {Nat.is_lt(Nat.add(c, x), 1n+Nat.add(c, y)) == True{} : Bool}) -> {Nat.is_lt(x, 1n+y) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+p):
      CANC(p, x, y, h)

# a view's length: its buffer, then 8 bits a byte left
def VLN(+X: List<&2, U32>, +E: Nat, +r: Hb.RS) -> {S.blen(Hb.rview(X, E, r)) == Nat.add(Hb.rC(r), Ta.d8(Nat.sub(E, Hb.rP(r)))) : Nat}:
  Equal.trans(Nat, S.blen(Hb.rview(X, E, r)), Nat.add(Hb.rC(r), Nat.mul(Nat.sub(E, Hb.rP(r)), 8n)), Nat.add(Hb.rC(r), Ta.d8(Nat.sub(E, Hb.rP(r)))),
    Hb.vw.len(X, E, Hb.rP(r), Hb.rC(r), Hb.rbuf(r)),
    Equal.cong(Nat, Nat, y => Nat.add(Hb.rC(r), y), Nat.mul(Nat.sub(E, Hb.rP(r)), 8n), Ta.d8(Nat.sub(E, Hb.rP(r))), M8(Nat.sub(E, Hb.rP(r)))))

# 8 E split at a byte P <= E
def E8(+P: Nat, +E: Nat, +h: {Nat.is_lt(P, 1n+E) == True{} : Bool}) -> {Nat.add(Ta.d8(P), Ta.d8(Nat.sub(E, P))) == Ta.d8(E) : Nat}:
  Equal.trans(Nat, Nat.add(Ta.d8(P), Ta.d8(Nat.sub(E, P))), Ta.d8(Nat.add(P, Nat.sub(E, P))), Ta.d8(E),
    Equal.sym(Nat, Ta.d8(Nat.add(P, Nat.sub(E, P))), Nat.add(Ta.d8(P), Ta.d8(Nat.sub(E, P))), Ta.d8.add(P, Nat.sub(E, P))),
    Equal.cong(Nat, Nat, y => Ta.d8(y), Nat.add(P, Nat.sub(E, P)), E, SA(P, E, h)))

# Exported: a reader not mid-byte whose view of X up to E did not get
# longer stays not mid-byte (both readers at or below E)
def MONO(+X: List<&2, U32>, +E: Nat, +r1: Hb.RS, +r2: Hb.RS, +h: {Nat.is_lt(S.blen(Hb.rview(X, E, r2)), 1n+S.blen(Hb.rview(X, E, r1))) == True{} : Bool},
    +h1: {mid(r1) == False{} : Bool}, +hA: {Nat.is_lt(Hb.rP(r1), 1n+E) == True{} : Bool}, +hB: {Nat.is_lt(Hb.rP(r2), 1n+E) == True{} : Bool}) -> {mid(r2) == False{} : Bool}:
  +A = Hb.rP(r1)
  +B = Hb.rP(r2)
  +C1 = Hb.rC(r1)
  +C2 = Hb.rC(r2)
  +a8 = Ta.d8(Nat.sub(E, A))
  +b8 = Ta.d8(Nat.sub(E, B))
  +h2 = Nt.le.rw(Nat.add(C2, b8), S.blen(Hb.rview(X, E, r2)), S.blen(Hb.rview(X, E, r1)), Equal.sym(Nat, S.blen(Hb.rview(X, E, r2)), Nat.add(C2, b8), VLN(X, E, r2)), h)
  +h3 = Nt.le.rwb(Nat.add(C2, b8), S.blen(Hb.rview(X, E, r1)), Nat.add(C1, a8), VLN(X, E, r1), h2)
  +h4 = Nt.le.trans(Nat.add(C2, b8), Nat.add(C1, a8), Nat.add(Ta.d8(A), a8), h3, Nt.add.le.l(C1, Ta.d8(A), a8, Nt.nlt.le(C1, Ta.d8(A), h1)))
  +h5 = Nt.le.rwb(Nat.add(C2, b8), Nat.add(Ta.d8(A), a8), Ta.d8(E), E8(A, E, hA), h4)
  +h6 = Nt.le.rwb(Nat.add(C2, b8), Ta.d8(E), Nat.add(Ta.d8(B), b8), Equal.sym(Nat, Nat.add(Ta.d8(B), b8), Ta.d8(E), E8(B, E, hB)), h5)
  +h7 = Nt.le.rw(Nat.add(b8, C2), Nat.add(C2, b8), Nat.add(Ta.d8(B), b8), Nt.add.comm(b8, C2), h6)
  +h8 = Nt.le.rwb(Nat.add(b8, C2), Nat.add(Ta.d8(B), b8), Nat.add(b8, Ta.d8(B)), Nt.add.comm(Ta.d8(B), b8), h7)
  Nt.le.flip(C2, Ta.d8(B), CANC(b8, C2, Ta.d8(B), h8))

# Exported: a reader at a byte (no bits held) is not mid-byte
def MID0(+r: Hb.RS, +h: {Hb.rC(r) == 0n : Nat}) -> {mid(r) == False{} : Bool}:
  Equal.trans(Bool, mid(r), Nat.is_lt(Ta.d8(Hb.rP(r)), 0n), False{}, Equal.cong(Nat, Bool, c => Nat.is_lt(Ta.d8(Hb.rP(r)), c), Hb.rC(r), 0n, h), Nt.lt0(Ta.d8(Hb.rP(r))))

# Exported: a reader one byte on, at most 8 bits held, is not mid-byte
def MIDR(+B: Nat, +C: Nat, +r: Hb.RS, +hP: {Hb.rP(r) == 1n+B : Nat}, +hC: {Hb.rC(r) == C : Nat}, +h8: {Nat.is_lt(C, 9n) == True{} : Bool}) -> {mid(r) == False{} : Bool}:
  +h1 = Nt.le.trans(C, 8n, 8n+Ta.d8(B), h8, Nt.le.addr(8n, Ta.d8(B)))
  +h2 = Nt.le.flip(C, 8n+Ta.d8(B), h1)
  Equal.trans(Bool, mid(r), Nat.is_lt(8n+Ta.d8(B), C), False{},
    Equal.trans(Bool, Nat.is_lt(Ta.d8(Hb.rP(r)), Hb.rC(r)), Nat.is_lt(Ta.d8(1n+B), Hb.rC(r)), Nat.is_lt(Ta.d8(1n+B), C),
      Equal.cong(Nat, Bool, p => Nat.is_lt(Ta.d8(p), Hb.rC(r)), Hb.rP(r), 1n+B, hP),
      Equal.cong(Nat, Bool, c => Nat.is_lt(Ta.d8(1n+B), c), Hb.rC(r), C, hC)), h2)

# Exported: a reader not mid-byte, read as the code's (its U32 byte and
# count are its Nats)
def MIDU(+r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +h: {mid(r) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(r))), U32.to_nat(Hb.rcnt(r))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(r))), U32.to_nat(Hb.rcnt(r))), Nat.is_lt(Ta.d8(Hb.rP(r)), U32.to_nat(Hb.rcnt(r))), False{},
    Equal.cong(Nat, Bool, p => Nat.is_lt(Ta.d8(p), U32.to_nat(Hb.rcnt(r))), U32.to_nat(Hb.rpos(r)), Hb.rP(r), Hb.ri.P(r, hi)),
    Equal.trans(Bool, Nat.is_lt(Ta.d8(Hb.rP(r)), U32.to_nat(Hb.rcnt(r))), mid(r), False{},
      Equal.cong(Nat, Bool, c => Nat.is_lt(Ta.d8(Hb.rP(r)), c), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Hb.ri.C(r, hi)), h))

# Exported: a restart snapshot's reader (aseg's r0: byte b + 1, 8 - j bits
# held, j < 8) is not mid-byte
def RKM(+b: U32, +j: U32, +x: U32, +hj8: {Nat.is_lt(U32.to_nat(j), 8n) == True{} : Bool}) -> {mid(As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), x)) == False{} : Bool}:
  +c = U32.to_nat((8 - j : U32))
  +h = Nt.le.rwb(c, Nat.add(c, U32.to_nat(j)), 8n, Pck.CN8(j, hj8), Nt.le.addr(c, U32.to_nat(j)))
  MIDR(U32.to_nat(b), c, As.r0(b, U32.to_nat(b), j, c, x), {==}, {==}, h)
