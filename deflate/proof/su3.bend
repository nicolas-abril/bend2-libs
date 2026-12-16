# SPEC.bend's parses are unique (soundness plan S0, xsd 3), continued: a
# Huffman block's compressed data (Codes) under usable codes of at most 512
# lengths, read from bits that agree once extended and after the same
# output, writes the same output and leaves the same rest (su1's form).
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./cs4.bend as C4
import ./cs6.bend as C6
import ./su1.bend as U
import ./su2.bend as U2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def codes.T(+p1: List<&2, U32>, +p2: List<&2, U32>, +r1: List<&2, Bool>, +y1: List<&2, Bool>, +r2: List<&2, Bool>, +y2: List<&2, Bool>) -> Data:
  Sigma<&2, &2, {p1 == p2 : List<&2, U32>}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>

# a literal is below 257, a length code is not
def lit.lt(+x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), 257n) == True{} : Bool}:
  Nt.lt.succ(U32.to_nat(x), 256n, Nt.u.lt(x, 256, hx))

# the output a copy writes, from equal parts
def copy.eq(+c1: U32, +c2: U32, +e1: U32, +e2: U32, +o1: List<&2, U32>, +o2: List<&2, U32>, +d1: U32, +d2: U32, +f1: U32, +f2: U32,
    +ec: {c1 == c2 : U32}, +ee: {e1 == e2 : U32}, +eo: {o1 == o2 : List<&2, U32>}, +ed: {d1 == d2 : U32}, +ef: {f1 == f2 : U32}) -> {Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, f1))) == Sp.copy(U32.to_nat(Sp.length(c2, e2)), o2, U32.to_nat(Sp.distance(d2, f2))) : List<&2, U32>}:
  %ec : {Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, f1))) == Sp.copy(U32.to_nat(Sp.length(_, e2)), o2, U32.to_nat(Sp.distance(d2, f2))) : List<&2, U32>}
  %ee : {Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, f1))) == Sp.copy(U32.to_nat(Sp.length(c1, _)), o2, U32.to_nat(Sp.distance(d2, f2))) : List<&2, U32>}
  %eo : {Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, f1))) == Sp.copy(U32.to_nat(Sp.length(c1, e1)), _, U32.to_nat(Sp.distance(d2, f2))) : List<&2, U32>}
  %ed : {Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, f1))) == Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(_, f2))) : List<&2, U32>}
  %ef : {Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, f1))) == Sp.copy(U32.to_nat(Sp.length(c1, e1)), o1, U32.to_nat(Sp.distance(d1, _))) : List<&2, U32>}
  {==}

def lco.le(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(c), 257n) == False{} : Bool}:
  C4.lc.lo(c, e, hc)

def codes.u(fu: Nat, +ll: List<&2, U32>, +dl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hkl: {Sp.code_ok(ll) == True{} : Bool}, +hnl: {Nat.is_lt(512n, List.length(&2, U32, ll)) == False{} : Bool},
    +hkd: {Sp.code_ok(dl) == True{} : Bool}, +hnd: {Nat.is_lt(512n, List.length(&2, U32, dl)) == False{} : Bool},
    +o1: List<&2, U32>, +b1: List<&2, Bool>, +p1: List<&2, U32>, +r1: List<&2, Bool>, +kd1: Sp.Codes<ll, dl, o1, b1, p1, r1>,
    +o2: List<&2, U32>, +b2: List<&2, Bool>, +p2: List<&2, U32>, +r2: List<&2, Bool>, +kd2: Sp.Codes<ll, dl, o2, b2, p2, r2>,
    +eo: {o1 == o2 : List<&2, U32>}, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>},
    +hf: {Nat.is_lt(C6.csz(ll, dl, o1, b1, p1, r1, kd1), fu) == True{} : Bool}) -> codes.T(p1, p2, r1, y1, r2, y2):
  match fu kd1:
    case 0n kd1:
      Nt.nolt0(codes.T(p1, p2, r1, y1, r2, y2), C6.csz(ll, dl, o1, b1, p1, r1, kd1), hf)
    case 1n+(+fp) Sp.Stop{+s1, +ho1}:
      match kd2:
        case Sp.Stop{+s2, +ho2}:
          +u = U.sym.u(ll, P, eP, hkl, hnl, b1, 256, r1, s1, b2, 256, r2, s2, y1, y2, e)
          +ep = Equal.trans(List<&2, U32>, p1, o1, p2, Equal.sym(List<&2, U32>, o1, p1, ho1), Equal.trans(List<&2, U32>, o1, o2, p2, eo, ho2))
          (ep, U.snd({256 == 256 : U32}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, u))
        case Sp.Lit{+x, +c2, +s2, +hx, +k2}:
          U2.sym.ne(codes.T(p1, p2, r1, y1, r2, y2), z => U32.is_lt(z, 256), ll, P, eP, hkl, hnl, b1, 256, r1, s1, b2, x, c2, s2, y1, y2, e, {==}, hx)
        case Sp.Ref{+c, +c2, +s2, +ex, +d2, +eb, +hc, +dc, +d3, +ds, +hd, +f, +d4, +fb, +hr, +k2}:
          U2.sym.ne(codes.T(p1, p2, r1, y1, r2, y2), z => Nat.is_lt(U32.to_nat(z), 257n), ll, P, eP, hkl, hnl, b2, c, c2, s2, b1, 256, r1, s1, y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e), lco.le(c, ex, hc), {==})
    case 1n+(+fp) Sp.Lit{+x1, +c1, +s1, +hx1, +k1}:
      match kd2:
        case Sp.Stop{+s2, +ho2}:
          U2.sym.ne(codes.T(p1, p2, r1, y1, r2, y2), z => U32.is_lt(z, 256), ll, P, eP, hkl, hnl, b2, 256, r2, s2, b1, x1, c1, s1, y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e), {==}, hx1)
        case Sp.Lit{+x2, +c2, +s2, +hx2, +k2}:
          +u = U.sym.u(ll, P, eP, hkl, hnl, b1, x1, c1, s1, b2, x2, c2, s2, y1, y2, e)
          +ex = U.fst({x1 == x2 : U32}, {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, c2, y2) : List<&2, Bool>}, u)
          +ec = U.snd({x1 == x2 : U32}, {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, c2, y2) : List<&2, Bool>}, u)
          +eo2 = Equal.trans(List<&2, U32>, List.append(&2, U32, o1, [x1]), List.append(&2, U32, o2, [x1]), List.append(&2, U32, o2, [x2]),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, [x1]), o1, o2, eo), Equal.cong(U32, List<&2, U32>, z => List.append(&2, U32, o2, [z]), x1, x2, ex))
          codes.u(fp, ll, dl, P, eP, hkl, hnl, hkd, hnd, List.append(&2, U32, o1, [x1]), c1, p1, r1, k1, List.append(&2, U32, o2, [x2]), c2, p2, r2, k2, eo2, y1, y2, ec, hf)
        case Sp.Ref{+c, +c2, +s2, +ex, +d2, +eb, +hc, +dc, +d3, +ds, +hd, +f, +d4, +fb, +hr, +k2}:
          U2.sym.ne(codes.T(p1, p2, r1, y1, r2, y2), z => Nat.is_lt(U32.to_nat(z), 257n), ll, P, eP, hkl, hnl, b2, c, c2, s2, b1, x1, c1, s1, y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e), lco.le(c, ex, hc), lit.lt(x1, hx1))
    case 1n+(+fp) Sp.Ref{+c1, +g1, +s1, +ex1, +h1, +eb1, +hc1, +dc1, +i1, +ds1, +hd1, +f1, +j1, +fb1, +hr1, +k1}:
      match kd2:
        case Sp.Stop{+s2, +ho2}:
          U2.sym.ne(codes.T(p1, p2, r1, y1, r2, y2), z => Nat.is_lt(U32.to_nat(z), 257n), ll, P, eP, hkl, hnl, b1, c1, g1, s1, b2, 256, r2, s2, y1, y2, e, lco.le(c1, ex1, hc1), {==})
        case Sp.Lit{+x2, +c2, +s2, +hx2, +k2}:
          U2.sym.ne(codes.T(p1, p2, r1, y1, r2, y2), z => Nat.is_lt(U32.to_nat(z), 257n), ll, P, eP, hkl, hnl, b1, c1, g1, s1, b2, x2, c2, s2, y1, y2, e, lco.le(c1, ex1, hc1), lit.lt(x2, hx2))
        case Sp.Ref{+c2, +g2, +s2, +ex2, +h2, +eb2, +hc2, +dc2, +i2, +ds2, +hd2, +f2, +j2, +fb2, +hr2, +k2}:
          +u1 = U.sym.u(ll, P, eP, hkl, hnl, b1, c1, g1, s1, b2, c2, g2, s2, y1, y2, e)
          +ec = U.fst({c1 == c2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, u1)
          +eg = U.snd({c1 == c2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, u1)
          +u2 = U.bits.u(Sp.len_extra(c1), Sp.len_extra(c2), Equal.cong(U32, Nat, z => Sp.len_extra(z), c1, c2, ec), g1, ex1, h1, eb1, g2, ex2, h2, eb2, y1, y2, eg)
          +ee = U.fst({ex1 == ex2 : U32}, {List.append(&2, Bool, h1, y1) == List.append(&2, Bool, h2, y2) : List<&2, Bool>}, u2)
          +eh = U.snd({ex1 == ex2 : U32}, {List.append(&2, Bool, h1, y1) == List.append(&2, Bool, h2, y2) : List<&2, Bool>}, u2)
          +u3 = U.sym.u(dl, P, eP, hkd, hnd, h1, dc1, i1, ds1, h2, dc2, i2, ds2, y1, y2, eh)
          +ed = U.fst({dc1 == dc2 : U32}, {List.append(&2, Bool, i1, y1) == List.append(&2, Bool, i2, y2) : List<&2, Bool>}, u3)
          +ei = U.snd({dc1 == dc2 : U32}, {List.append(&2, Bool, i1, y1) == List.append(&2, Bool, i2, y2) : List<&2, Bool>}, u3)
          +u4 = U.bits.u(Sp.dist_extra(dc1), Sp.dist_extra(dc2), Equal.cong(U32, Nat, z => Sp.dist_extra(z), dc1, dc2, ed), i1, f1, j1, fb1, i2, f2, j2, fb2, y1, y2, ei)
          +ef = U.fst({f1 == f2 : U32}, {List.append(&2, Bool, j1, y1) == List.append(&2, Bool, j2, y2) : List<&2, Bool>}, u4)
          +ej = U.snd({f1 == f2 : U32}, {List.append(&2, Bool, j1, y1) == List.append(&2, Bool, j2, y2) : List<&2, Bool>}, u4)
          +eo2 = copy.eq(c1, c2, ex1, ex2, o1, o2, dc1, dc2, f1, f2, ec, ee, eo, ed, ef)
          codes.u(fp, ll, dl, P, eP, hkl, hnl, hkd, hnd, Sp.copy(U32.to_nat(Sp.length(c1, ex1)), o1, U32.to_nat(Sp.distance(dc1, f1))), j1, p1, r1, k1, Sp.copy(U32.to_nat(Sp.length(c2, ex2)), o2, U32.to_nat(Sp.distance(dc2, f2))), j2, p2, r2, k2, eo2, y1, y2, ej, hf)
