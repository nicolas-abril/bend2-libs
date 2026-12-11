# The drive's first fuel bound for damaged input (law source_rejected;
# gralha-deflate's PROOF-PLAN.md, "Streaming"; gdz is the complete case).
# Hand-written. MEMR: members decoding to o, then t: |o| + qm(Q, |t|) <=
# qm(Q, |Y|) (gdz's MRX per member); DRAT: SPEC.bend's Damaged<z, out> has
# |out| <= qm(Q, |z|) (the bad member's data decodes as its good twin's,
# whose bytes are as long: a trailer is 8 bytes whatever it says).
import Base
import ../SPEC.bend as G
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/wacc.bend as Wc
import ./gsn.bend as Gn
import ./gch4.bend as Gh4
import ./gzw9.bend as W9
import ./gdz.bend as Gz
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# |o1 ++ o2| == |o1| + |o2|
def LAP(+o: List<&2, U32>, +o1: List<&2, U32>, +o2: List<&2, U32>, +ho: {o == List.append(&2, U32, o1, o2) : List<&2, U32>}) -> {Pk.lenn(o) == Nat.add(Pk.lenn(o1), Pk.lenn(o2)) : Nat}:
  Equal.trans(Nat, Pk.lenn(o), Pk.lenn(BL.app(o1, o2)), Nat.add(Pk.lenn(o1), Pk.lenn(o2)),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), o, BL.app(o1, o2), Equal.trans(List<&2, U32>, o, List.append(&2, U32, o1, o2), BL.app(o1, o2), ho, Gh4.LA(o1, o2))),
    Lk.lenn.app(o1, o2))

def MEMR.f(f: Nat, +Y: List<&2, U32>, +o: List<&2, U32>, +t: List<&2, U32>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hf: {Nat.is_lt(Pk.lenn(Y), f) == True{} : Bool}, v: G.Members<Y, o, t>) -> {Nat.is_lt(Nat.add(Pk.lenn(o), Wc.qm(Q, Pk.lenn(t))), 1n+Wc.qm(Q, Pk.lenn(Y))) == True{} : Bool}:
  match f:
    case 0n:
      Nt.lt0.no({Nat.is_lt(Nat.add(Pk.lenn(o), Wc.qm(Q, Pk.lenn(t))), 1n+Wc.qm(Q, Pk.lenn(Y))) == True{} : Bool}, Pk.lenn(Y), hf)
    case 1n+(+g):
      match v:
        case G.Nomore{+hb, +ho}:
          +e1 = Equal.cong(List<&2, U32>, Nat, l => Nat.add(Pk.lenn(l), Wc.qm(Q, Pk.lenn(t))), o, [], ho)
          +e2 = Equal.cong(List<&2, U32>, Nat, l => Wc.qm(Q, Pk.lenn(l)), t, Y, Equal.sym(List<&2, U32>, Y, t, hb))
          Nt.le.rw(Nat.add(Pk.lenn(o), Wc.qm(Q, Pk.lenn(t))), Wc.qm(Q, Pk.lenn(Y)), Wc.qm(Q, Pk.lenn(Y)), Equal.trans(Nat, Nat.add(Pk.lenn(o), Wc.qm(Q, Pk.lenn(t))), Wc.qm(Q, Pk.lenn(t)), Wc.qm(Q, Pk.lenn(Y)), e1, e2), Nt.le.refl(Wc.qm(Q, Pk.lenn(Y))))
        case G.More{+o1, +rest, +m, +o2, k, +ho}:
          +qt = Wc.qm(Q, Pk.lenn(t))
          +r = Gz.MRX(Y, o1, rest, Q, hQ, Gn.MXT(Y, o1, rest, Q, hQ, m))
          +ih = MEMR.f(g, rest, o2, t, Q, hQ, Nt.lt.le2(Pk.lenn(rest), Pk.lenn(Y), g, W9.MSZ(Y, o1, rest, m), hf), k)
          +s = Nt.le.trans(Nat.add(Pk.lenn(o1), Nat.add(Pk.lenn(o2), qt)), Nat.add(Pk.lenn(o1), Wc.qm(Q, Pk.lenn(rest))), Wc.qm(Q, Pk.lenn(Y)), Nt.add.le.r(Pk.lenn(o1), Nat.add(Pk.lenn(o2), qt), Wc.qm(Q, Pk.lenn(rest)), ih), r)
          +e = Equal.trans(Nat, Nat.add(Pk.lenn(o), qt), Nat.add(Nat.add(Pk.lenn(o1), Pk.lenn(o2)), qt), Nat.add(Pk.lenn(o1), Nat.add(Pk.lenn(o2), qt)),
            Equal.cong(Nat, Nat, x => Nat.add(x, qt), Pk.lenn(o), Nat.add(Pk.lenn(o1), Pk.lenn(o2)), LAP(o, o1, o2, ho)),
            Arr.C4.Nat.add_assoc(Pk.lenn(o1), Pk.lenn(o2), qt))
          Nt.le.rw(Nat.add(Pk.lenn(o), qt), Nat.add(Pk.lenn(o1), Nat.add(Pk.lenn(o2), qt)), Wc.qm(Q, Pk.lenn(Y)), e, s)

# Exported: members decoding to o, then t
def MEMR(+Y: List<&2, U32>, +o: List<&2, U32>, +t: List<&2, U32>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, v: G.Members<Y, o, t>) -> {Nat.is_lt(Nat.add(Pk.lenn(o), Wc.qm(Q, Pk.lenn(t))), 1n+Wc.qm(Q, Pk.lenn(Y))) == True{} : Bool}:
  MEMR.f(1n+Pk.lenn(Y), Y, o, t, Q, hQ, Nt.le.refl(Pk.lenn(Y)), v)

# two trailers, whatever they say, are as long
def L8(body: List<&2, U32>, +a: U32, +b: U32, +c: U32, +e: U32, +tl: List<&2, U32>) -> {Pk.lenn(List.append(&2, U32, body, List.append(&2, U32, G.le32(a), List.append(&2, U32, G.le32(b), tl)))) == Pk.lenn(List.append(&2, U32, body, List.append(&2, U32, G.le32(c), List.append(&2, U32, G.le32(e), tl)))) : Nat}:
  match body:
    case Nil{}:
      {==}
    case Con{+h, +r}:
      Equal.cong(Nat, Nat, x => 1n+x, Pk.lenn(List.append(&2, U32, r, List.append(&2, U32, G.le32(a), List.append(&2, U32, G.le32(b), tl)))), Pk.lenn(List.append(&2, U32, r, List.append(&2, U32, G.le32(c), List.append(&2, U32, G.le32(e), tl)))), L8(r, a, b, c, e, tl))

# x <= x + y
def LEA(+x: Nat, +y: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(x, y), 1n+B) == True{} : Bool}) -> {Nat.is_lt(x, 1n+B) == True{} : Bool}:
  Nt.le.trans(x, Nat.add(x, y), B, Nt.le.addr(x, y), h)

# Exported: a damaged input's output is at most qm(Q, |z|) bytes
def DRAT(+z: List<&2, U32>, +out: List<&2, U32>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, v: G.Damaged<z, out>) -> {Nat.is_lt(Pk.lenn(out), 1n+Wc.qm(Q, Pk.lenn(z))) == True{} : Bool}:
  match v:
    case G.NoBytes{+hb, +ho}:
      Nt.le.rw(Pk.lenn(out), 0n, Wc.qm(Q, Pk.lenn(z)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), out, [], ho), {==})
    case G.Stray{+t, +k, +hne, +hid}:
      LEA(Pk.lenn(out), Wc.qm(Q, Pk.lenn(t)), Wc.qm(Q, Pk.lenn(z)), MEMR(z, out, t, Q, hQ, k))
    case G.BadHeader{+t, +k, +cm, +flg, +rest, +ht, +bad}:
      LEA(Pk.lenn(out), Wc.qm(Q, Pk.lenn(t)), Wc.qm(Q, Pk.lenn(z)), MEMR(z, out, t, Q, hQ, k))
    case G.BadHcrc{+t, +k, +flg, +hf, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:
      LEA(Pk.lenn(out), Wc.qm(Q, Pk.lenn(t)), Wc.qm(Q, Pk.lenn(z)), MEMR(z, out, t, Q, hQ, k))
    case G.BadCheck{+o1, +rest, +k, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho}:
      +Yg = List.append(&2, U32, body, List.append(&2, U32, G.le32(G.crc32(o2)), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, o2))), tail)))
      +r1 = MEMR(z, o1, rest, Q, hQ, k)
      +g1 = LEA(Pk.lenn(o2), Wc.qm(Q, Pk.lenn(tail)), Wc.qm(Q, Pk.lenn(Yg)), Gz.MRX(Yg, o2, tail, Q, hQ, Gn.MXT(Yg, o2, tail, Q, hQ, good)))
      +eL = Equal.trans(Nat, Pk.lenn(Yg), Pk.lenn(List.append(&2, U32, body, List.append(&2, U32, G.le32(crc), List.append(&2, U32, G.le32(isize), tail)))), Pk.lenn(rest),
        L8(body, G.crc32(o2), U32.from_nat(List.length(&2, U32, o2)), crc, isize, tail),
        Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), List.append(&2, U32, body, List.append(&2, U32, G.le32(crc), List.append(&2, U32, G.le32(isize), tail))), rest, Equal.sym(List<&2, U32>, rest, List.append(&2, U32, body, List.append(&2, U32, G.le32(crc), List.append(&2, U32, G.le32(isize), tail))), hr)))
      +g2 = Nt.le.rwb(Pk.lenn(o2), Wc.qm(Q, Pk.lenn(Yg)), Wc.qm(Q, Pk.lenn(rest)), Equal.cong(Nat, Nat, x => Wc.qm(Q, x), Pk.lenn(Yg), Pk.lenn(rest), eL), g1)
      +s = Nt.le.trans(Nat.add(Pk.lenn(o1), Pk.lenn(o2)), Nat.add(Pk.lenn(o1), Wc.qm(Q, Pk.lenn(rest))), Wc.qm(Q, Pk.lenn(z)), Nt.add.le.r(Pk.lenn(o1), Pk.lenn(o2), Wc.qm(Q, Pk.lenn(rest)), g2), r1)
      Nt.le.rw(Pk.lenn(out), Nat.add(Pk.lenn(o1), Pk.lenn(o2)), Wc.qm(Q, Pk.lenn(z)), LAP(out, o1, o2, ho), s)
