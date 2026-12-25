# Multi-member gzip, part 13: a Gzip's output is bytes (GZB). The
# decoder's answer on a whole Gzip (UTL, CMP, VAT) moved to gy15 / gy16
# with decode_verified on the streaming reader.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/proof/cs12.bend as C12
import ./gzw9.bend as W9
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt

# A Gzip's output is bytes
# -----------------------

def MB.i(+rest: List<&2, U32>, +o: List<&2, U32>, +after: List<&2, U32>, inf: Sp.Inflate<rest, o, after>) -> {Sp.is_bytes(o) == True{} : Bool}:
  match inf:
    case Sp.Inflate{+ni, +hbi, +pad, +bl, +hp, +hti}:
      C12.blocks.ib(1n+C11.bsz([], Sp.bits_of(List.take(&2, U32, rest, ni)), o, pad, bl), [], Sp.bits_of(List.take(&2, U32, rest, ni)), o, pad, bl, Nt.lt.self(C11.bsz([], Sp.bits_of(List.take(&2, U32, rest, ni)), o, pad, bl)), {==})

def MB(+Y: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, v: G.Member<Y, o, tl>) -> {Sp.is_bytes(o) == True{} : Bool}:
  match v:
    case G.Member{+flg, +hf, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +c16, +h16, +rest, +hb, +after, +inf, +ht}:
      MB.i(rest, o, after, inf)

def GZB(+f: Nat, +Y: List<&2, U32>, +o: List<&2, U32>, +hf: {Nat.is_lt(Pk.lenn(Y), f) == True{} : Bool}, v: G.Gzip<Y, o>) -> {Sp.is_bytes(o) == True{} : Bool}:
  match f:
    case 0n:
      Nt.lt0.no({Sp.is_bytes(o) == True{} : Bool}, Pk.lenn(Y), hf)
    case 1n+f1:
      match v:
        case G.One{+m}:
          MB(Y, o, [], m)
        case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
          Equal.trans(Bool, Sp.is_bytes(o), Sp.is_bytes(List.append(&2, U32, o1, o2)), True{},
            Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), o, List.append(&2, U32, o1, o2), ho),
            C12.isb.app(o1, o2, MB(Y, o1, rest, m), GZB(f1, rest, o2, Nt.lt.le(Pk.lenn(Y), Pk.lenn(rest), f1, W9.MSZ(Y, o1, rest, m), hf), k)))
