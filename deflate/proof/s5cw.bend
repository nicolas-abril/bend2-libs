# Soundness S5 at a member (PROOF-PLAN xgs 18): the bit buffer's whole
# bytes lie in the input window. The member twin's JW (gen_s5m.py) carries
# hCw: rC < 8 (rP + 1) next to hC8 (rC <= 8 (I + rP)): the buffer's whole
# bytes q = rC / 8 are at most the reader's window byte rP, so the trailer
# byte rP - q at a member's end does not wrap. VCW keeps it over a step on
# the window's view (as s5hum's VC8 keeps hC8); CWQ makes it from q <= rP
# (the frame's refill slides to at most rP - q); CQ reads q <= rP back.
import Base
import ./spec.bend as S
import ./topa.bend as Ta
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./s5end.bend as S5e
import ./hbits.bend as Hi
import ./cs2.bend as C2
import ./wfill.bend as Wf
import ../../proof-kit/nat.bend as Nt

# the view's length: C bits, then the bytes from P to E
def VWL(+X: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32) -> {S.blen(Rd.VW(X, E, P, C, buf)) == Nat.add(C, Ta.d8(Nat.sub(E, P))) : Nat}:
  +G = S.bbits(Rd.seg(Nat.sub(E, P), X, P))
  Equal.trans(Nat, S.blen(Rd.VW(X, E, P, C, buf)), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(G)), Nat.add(C, Ta.d8(Nat.sub(E, P))), RB.app.len(S.bitsn(C, buf), G),
    Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(G)), Nat.add(C, S.blen(G)), Nat.add(C, Ta.d8(Nat.sub(E, P))), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(G)), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)),
      Equal.cong(Nat, Nat, y => Nat.add(C, y), S.blen(G), Ta.d8(Nat.sub(E, P)), S5e.SGL(Nat.sub(E, P), X, P))))

# 8 (1 + P) + 8 (E - P) = 8 (1 + E)
def D8E(+E: Nat, +P: Nat, +hP: {Nat.is_lt(P, 1n+E) == True{} : Bool}) -> {Nat.add(Ta.d8(1n+P), Ta.d8(Nat.sub(E, P))) == Ta.d8(1n+E) : Nat}:
  Equal.trans(Nat, Nat.add(Ta.d8(1n+P), Ta.d8(Nat.sub(E, P))), Ta.d8(1n+Nat.add(P, Nat.sub(E, P))), Ta.d8(1n+E),
    Equal.sym(Nat, Ta.d8(1n+Nat.add(P, Nat.sub(E, P))), Nat.add(Ta.d8(1n+P), Ta.d8(Nat.sub(E, P))), Ta.d8.add(1n+P, Nat.sub(E, P))),
    Equal.cong(Nat, Nat, t => Ta.d8(1n+t), Nat.add(P, Nat.sub(E, P)), E, Rd.add.sub(P, E, hP)))

# the buffer's bits plus the bytes left do not grow: C < 8 (1 + P) is kept
def CWK(+E: Nat, +P: Nat, +C: Nat, +P1: Nat, +C1: Nat, +hP: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+E) == True{} : Bool},
    +hl: {Nat.is_lt(Nat.add(C1, Ta.d8(Nat.sub(E, P1))), 1n+Nat.add(C, Ta.d8(Nat.sub(E, P)))) == True{} : Bool}, +hC: {Nat.is_lt(C, Ta.d8(1n+P)) == True{} : Bool}) -> {Nat.is_lt(C1, Ta.d8(1n+P1)) == True{} : Bool}:
  +M = Ta.d8(Nat.sub(E, P))
  +M1 = Ta.d8(Nat.sub(E, P1))
  +A = Ta.d8(1n+P1)
  +l1 = Nt.lt.add2(C, Ta.d8(1n+P), M, M, hC, Nt.le.refl(M))
  +l2 = Nt.le.lt(Nat.add(C1, M1), Nat.add(C, M), Nat.add(Ta.d8(1n+P), M), hl, l1)
  +eA = Equal.trans(Nat, Nat.add(A, M1), Ta.d8(1n+E), Nat.add(Ta.d8(1n+P), M), D8E(E, P1, hP1), Equal.sym(Nat, Nat.add(Ta.d8(1n+P), M), Ta.d8(1n+E), D8E(E, P, hP)))
  +l3 = Nt.lt.sub2(Nat.add(C1, M1), Nat.add(A, M1), Nat.add(Ta.d8(1n+P), M), eA, l2)
  +l4 = Nt.lt.rw(Nat.add(M1, C1), Nat.add(C1, M1), Nat.add(A, M1), Nt.add.comm(M1, C1), l3)
  +l5 = Nt.lt.sub2(Nat.add(M1, C1), Nat.add(M1, A), Nat.add(A, M1), Nt.add.comm(M1, A), l4)
  Nt.lt.addl.inv(M1, C1, A, l5)

# Exported: hCw over a step on the window's view (s5hum's VC8's twin)
def VCW(+X: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32, +T: List<&2, Bool>, +P1: Nat, +C1: Nat, +buf1: U32,
    +hv: {Rd.VW(X, E, P, C, buf) == S.app(T, Rd.VW(X, E, P1, C1, buf1)) : List<&2, Bool>}, +hC: {Nat.is_lt(C, Ta.d8(1n+P)) == True{} : Bool},
    +hP: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+E) == True{} : Bool}) -> {Nat.is_lt(C1, Ta.d8(1n+P1)) == True{} : Bool}:
  +V = Rd.VW(X, E, P, C, buf)
  +V1 = Rd.VW(X, E, P1, C1, buf1)
  +l1 = Nt.le.rwb(S.blen(V1), Nat.add(S.blen(T), S.blen(V1)), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(S.blen(T), S.blen(V1)), Equal.trans(Nat, S.blen(V), S.blen(S.app(T, V1)), Nat.add(S.blen(T), S.blen(V1)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), V, S.app(T, V1), hv), RB.app.len(T, V1))), Nt.le.addl(S.blen(T), S.blen(V1)))
  +l2 = Nt.le.rw(Nat.add(C1, Ta.d8(Nat.sub(E, P1))), S.blen(V1), Nat.add(C, Ta.d8(Nat.sub(E, P))), Equal.sym(Nat, S.blen(V1), Nat.add(C1, Ta.d8(Nat.sub(E, P1))), VWL(X, E, P1, C1, buf1)), Nt.le.rwb(S.blen(V1), S.blen(V), Nat.add(C, Ta.d8(Nat.sub(E, P))), VWL(X, E, P, C, buf), l1))
  CWK(E, P, C, P1, C1, hP, hP1, l2, hC)

# x < 2 (1 + x / 2)
def HD1(+x: Nat) -> {Nat.is_lt(x, Nat.double(1n+Hi.half(x))) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+y):
      HD1(y)

# x < 8 (1 + x / 8)
def HD3(+x: Nat) -> {Nat.is_lt(x, Ta.d8(1n+C2.halfk(3n, x))) == True{} : Bool}:
  +h1 = Hi.half(x)
  +h2 = Hi.half(h1)
  +h3 = Hi.half(h2)
  +a2 = Nt.DM(1n+h1, Nat.double(1n+h2), HD1(h1))
  +a3 = Nt.DM(Nat.double(1n+h2), Nat.double(Nat.double(1n+h3)), Nt.DM(1n+h2, Nat.double(1n+h3), HD1(h2)))
  Nt.LTLE(x, Nat.double(1n+h1), Ta.d8(1n+h3), HD1(x), Nt.le.trans(Nat.double(1n+h1), Nat.double(Nat.double(1n+h2)), Ta.d8(1n+h3), a2, a3))

# Exported: the buffer's whole bytes q = C / 8 at most P give C < 8 (1 + P)
def CWQ(+C: Nat, +P: Nat, +h: {Nat.is_lt(C2.halfk(3n, C), 1n+P) == True{} : Bool}) -> {Nat.is_lt(C, Ta.d8(1n+P)) == True{} : Bool}:
  +q = C2.halfk(3n, C)
  +m = Nt.DM(Nat.double(Nat.double(1n+q)), Nat.double(Nat.double(1n+P)), Nt.DM(Nat.double(1n+q), Nat.double(1n+P), Nt.DM(1n+q, 1n+P, h)))
  Nt.LTLE(C, Ta.d8(1n+q), Ta.d8(1n+P), HD3(C), m)

# Exported: C < 8 (1 + P) gives the whole bytes q = C / 8 at most P
def CQ(+C: Nat, +P: Nat, +h: {Nat.is_lt(C, Ta.d8(1n+P)) == True{} : Bool}) -> {Nat.is_lt(C2.halfk(3n, C), 1n+P) == True{} : Bool}:
  Hi.half.lt(Hi.half(Hi.half(C)), 1n+P, Hi.half.lt(Hi.half(C), Nat.double(1n+P), Hi.half.lt(C, Nat.double(Nat.double(1n+P)), h)))

# Exported: q <= P and S <= P - q give q <= P - S
def QPS(+P: Nat, +q: Nat, +S: Nat, +hq: {Nat.is_lt(q, 1n+P) == True{} : Bool}, +hS: {Nat.is_lt(S, 1n+Nat.sub(P, q)) == True{} : Bool}) -> {Nat.is_lt(q, 1n+Nat.sub(P, S)) == True{} : Bool}:
  +l1 = Nt.add.le.l(S, Nat.sub(P, q), q, hS)
  +e1 = Equal.trans(Nat, Nat.add(Nat.sub(P, q), q), Nat.add(q, Nat.sub(P, q)), P, Nt.add.comm(Nat.sub(P, q), q), Rd.add.sub(q, P, hq))
  +l2 = Nt.le.rwb(Nat.add(S, q), Nat.add(Nat.sub(P, q), q), P, e1, l1)
  Nt.nlt.le(q, Nat.sub(P, S), Wf.SUBLE(P, S, q, Nt.le.nlt(Nat.add(S, q), P, l2)))
