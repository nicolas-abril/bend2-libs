# Multi-member gzip, part 3: where a member's deflate stream ends (PROOF-
# PLAN.md in gralha-deflate, "Multi-member gzip"). fin of the inflater
# after the blocks (decoder.bend's real state s) is its arrays, its count
# and dend(s), the reader's byte less the whole bytes its buffer holds;
# with BL.end's RE (s's byte P, its C < 33 buffered bits, its view the
# pad and K whole bytes after the stream) dend(s) is the stream's end B.
import Base
import ../gzip.bend as Gz
import ../../deflate/deflate.bend as D
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/cs2.bend as C2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./gzw2.bend as W2
import ../../deflate/proof/topa.bend as Ta

def dend(+s: Dc.DS) -> U32:
  match s:
    case Dc.DS{+pos, +buf, +cnt, +P, +C, +os, +at, +last}:
      (pos - (cnt >> 3n) : U32)

def FINe(+d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +cap: U32, +s: Dc.DS) -> {Gz.fin(Dc.real(d, rs, n, e, cap, s)) == Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, Dc.dos(s))), Dc.dat(s), dend(s)} : Gz.Fin}:
  match s:
    case Dc.DS{+pos, +buf, +cnt, +P, +C, +os, +at, +last}:
      {==}

def D8M(k: Nat) -> {Nat.mul(k, 8n) == Ta.d8(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(Nat, Nat, x => 8n+x, Nat.mul(i, 8n), Ta.d8(i), D8M(i))

def DEND.go(+rs: List<&2, U32>, +E: Nat, +T: List<&2, Bool>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hv: {Rd.VW(rs, E, P, C, buf) == T : List<&2, Bool>}, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == E : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}) -> {U32.to_nat((pos - (cnt >> 3n) : U32)) == B : Nat}:
  +h3 = C2.halfk(3n, C)
  +hPE = Dc.VB(rs, E, P, C, buf, [], T, hv, hT, hC33)
  +hlen = Equal.trans(Nat, Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), S.blen(Rd.VW(rs, E, P, C, buf)), Nat.add(pd, Nat.mul(K, 8n)), Equal.sym(Nat, S.blen(Rd.VW(rs, E, P, C, buf)), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), Dc.vw.len(rs, E, P, C, buf)),
    Equal.trans(Nat, S.blen(Rd.VW(rs, E, P, C, buf)), S.blen(T), Nat.add(pd, Nat.mul(K, 8n)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Rd.VW(rs, E, P, C, buf), T, hv), hTl))
  +eB = W2.ENDA(P, C, E, B, K, pd, hpd, hPE, hE, hlen)
  +e8 = Equal.trans(Nat, U32.to_nat(U32.shrn(cnt, 3n)), C2.halfk(3n, U32.to_nat(cnt)), h3, C2.shrn.nat(cnt, 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(cnt), C, hC))
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(Nat.add(B, h3), h3), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(P, h3), Nat.is_lt(Nat.add(B, h3), h3),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(P, U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(P, h3), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(U32.shrn(cnt, 3n))), U32.to_nat(pos), P, hP), Equal.cong(Nat, Bool, x => Nat.is_lt(P, x), U32.to_nat(U32.shrn(cnt, 3n)), h3, e8)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, h3), P, Nat.add(B, h3), Equal.sym(Nat, Nat.add(B, h3), P, eB))),
    Lk.ge.addl(B, h3, h3, Pk.lt.irrefl(h3)))
  Equal.trans(Nat, U32.to_nat((pos - (cnt >> 3n) : U32)), Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), B, Arr.BP.U.sub(pos, U32.shrn(cnt, 3n), hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(Nat.add(B, h3), h3), B,
      Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(P, h3), Nat.sub(Nat.add(B, h3), h3),
        Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(P, U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(P, h3), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(U32.shrn(cnt, 3n))), U32.to_nat(pos), P, hP), Equal.cong(Nat, Nat, x => Nat.sub(P, x), U32.to_nat(U32.shrn(cnt, 3n)), h3, e8)),
        Equal.cong(Nat, Nat, x => Nat.sub(x, h3), P, Nat.add(B, h3), Equal.sym(Nat, Nat.add(B, h3), P, eB))),
      W2.SUBADD(h3, B)))

# Exported: the view after the blocks is T, pd < 8 bits of pad then K
# whole bytes (8 K bits), at least 128 bits; the stream ends at B = E - K
def DEND(+rs: List<&2, U32>, +E: Nat, +T: List<&2, Bool>, +s: Dc.DS, +r: Dc.RE(rs, E, T, s), +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == E : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}) -> {U32.to_nat(dend(s)) == B : Nat}:
  match s:
    case Dc.DS{+pos, +buf, +cnt, +P, +C, +os, +at, +last}:
      match r:
        case (+hP, r1):
          match r1:
            case (+hC, r2):
              match r2:
                case (+hC33, +hv):
                  DEND.go(rs, E, T, pos, buf, cnt, P, C, hP, hC, hC33, hv, B, K, pd, hpd, hE, hTl, hT)
