# What RFC 1951 leaves out has no parse (soundness plan S0, xsd 3): a
# block's compressed data (Codes, under usable codes of at most 512
# lengths) cannot go on with a literal/length symbol over 285, with a
# distance symbol over 29 after a length, or with length symbol 284 and
# extra bits 31: the next symbol is one (su1), and Codes has no case for
# it.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./cs4.bend as C4
import ./su1.bend as U
import ./su2.bend as U2
import ./su3.bend as U3
import ./su4.bend as U4
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def nle.of(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      nle.of(p, q, h)

def big(+c: U32) -> Bool:
  Nat.is_lt(285n, U32.to_nat(c))

def len.code.small(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {big(c) == False{} : Bool}:
  Nt.le.flip(U32.to_nat(c), 285n, C4.lc.hi(c, e, hc))

def lit.small(+x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}) -> {big(x) == False{} : Bool}:
  Nt.le.flip(U32.to_nat(x), 285n, Arr.BP.lt.trans(U32.to_nat(x), 257n, 286n, U3.lit.lt(x, hx), {==}))

# a literal/length symbol over 285
def bad.len(+ll: List<&2, U32>, +dl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Sp.code_ok(ll) == True{} : Bool}, +hn: {Nat.is_lt(512n, List.length(&2, U32, ll)) == False{} : Bool},
    +bits: List<&2, Bool>, +c: U32, +b1: List<&2, Bool>, +y: Sp.Sym<ll, bits, c, b1>, +hc: {U32.is_lt(285, c) == True{} : Bool},
    +o: List<&2, U32>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, bits, p, r>) -> Empty:
  match kd:
    case Sp.Stop{+s, +ho}:
      +u = U.sym.u(ll, P, eP, hk, hn, bits, 256, r, s, bits, c, b1, y, [], [], {==})
      U2.clash.u(Empty, z => big(z), 256, c, U.fst({256 == c : U32}, U4.T2(r, [], b1, []), u), {==}, Nt.u.lt(285, c, hc))
    case Sp.Lit{+x, +c1, +s, +hx, +k}:
      +u = U.sym.u(ll, P, eP, hk, hn, bits, x, c1, s, bits, c, b1, y, [], [], {==})
      U2.clash.u(Empty, z => big(z), x, c, U.fst({x == c : U32}, U4.T2(c1, [], b1, []), u), lit.small(x, hx), Nt.u.lt(285, c, hc))
    case Sp.Ref{+c2, +g1, +s, +e, +g2, +eb, +hc2, +dc, +g3, +ds, +hd, +f, +g4, +fb, +hr, +k}:
      +u = U.sym.u(ll, P, eP, hk, hn, bits, c2, g1, s, bits, c, b1, y, [], [], {==})
      U2.clash.u(Empty, z => big(z), c2, c, U.fst({c2 == c : U32}, U4.T2(g1, [], b1, []), u), len.code.small(c2, e, hc2), Nt.u.lt(285, c, hc))

def low(+c: U32) -> Bool:
  Nat.is_lt(U32.to_nat(c), 257n)

def far(+c: U32) -> Bool:
  Nat.is_lt(U32.to_nat(c), 30n)

# a distance symbol over 29 after a length
def bad.dist(+ll: List<&2, U32>, +dl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hkl: {Sp.code_ok(ll) == True{} : Bool}, +hnl: {Nat.is_lt(512n, List.length(&2, U32, ll)) == False{} : Bool},
    +hkd: {Sp.code_ok(dl) == True{} : Bool}, +hnd: {Nat.is_lt(512n, List.length(&2, U32, dl)) == False{} : Bool},
    +bits: List<&2, Bool>, +c: U32, +b1: List<&2, Bool>, +y: Sp.Sym<ll, bits, c, b1>, +e: U32, +b2: List<&2, Bool>, +eb: Sp.Bits<Sp.len_extra(c), b1, e, b2>, +hc: {Sp.len_code_ok(c, e) == True{} : Bool},
    +dc: U32, +b3: List<&2, Bool>, +ds: Sp.Sym<dl, b2, dc, b3>, +hd: {U32.is_lt(29, dc) == True{} : Bool},
    +o: List<&2, U32>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, bits, p, r>) -> Empty:
  match kd:
    case Sp.Stop{+s, +ho}:
      +u = U.sym.u(ll, P, eP, hkl, hnl, bits, c, b1, y, bits, 256, r, s, [], [], {==})
      U2.clash.u(Empty, z => low(z), c, 256, U.fst({c == 256 : U32}, U4.T2(b1, [], r, []), u), C4.lc.lo(c, e, hc), {==})
    case Sp.Lit{+x, +c1, +s, +hx, +k}:
      +u = U.sym.u(ll, P, eP, hkl, hnl, bits, c, b1, y, bits, x, c1, s, [], [], {==})
      U2.clash.u(Empty, z => low(z), c, x, U.fst({c == x : U32}, U4.T2(b1, [], c1, []), u), C4.lc.lo(c, e, hc), U3.lit.lt(x, hx))
    case Sp.Ref{+c2, +g1, +s, +e2, +g2, +eb2, +hc2, +dc2, +g3, +ds2, +hd2, +f, +g4, +fb, +hr, +k}:
      +u1 = U.sym.u(ll, P, eP, hkl, hnl, bits, c, b1, y, bits, c2, g1, s, [], [], {==})
      +ec = U.fst({c == c2 : U32}, U4.T2(b1, [], g1, []), u1)
      +u2 = U.bits.u(Sp.len_extra(c), Sp.len_extra(c2), Equal.cong(U32, Nat, z => Sp.len_extra(z), c, c2, ec), b1, e, b2, eb, g1, e2, g2, eb2, [], [], U.snd({c == c2 : U32}, U4.T2(b1, [], g1, []), u1))
      +u3 = U.sym.u(dl, P, eP, hkd, hnd, b2, dc, b3, ds, g2, dc2, g3, ds2, [], [], U.snd({e == e2 : U32}, U4.T2(b2, [], g2, []), u2))
      U2.clash.u(Empty, z => far(z), dc, dc2, U.fst({dc == dc2 : U32}, U4.T2(b3, [], g3, []), u3), Nt.le.flip(30n, U32.to_nat(dc), Nt.u.lt(29, dc, hd)), Nt.u.lt(dc2, 30, hd2))

# length symbol 284 with extra bits 31 (a length of 258 spelled the long way)
def bad.long(+ll: List<&2, U32>, +dl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Sp.code_ok(ll) == True{} : Bool}, +hn: {Nat.is_lt(512n, List.length(&2, U32, ll)) == False{} : Bool},
    +bits: List<&2, Bool>, +b1: List<&2, Bool>, +y: Sp.Sym<ll, bits, 284, b1>, +b2: List<&2, Bool>, +eb: Sp.Bits<5n, b1, 31, b2>,
    +o: List<&2, U32>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, bits, p, r>) -> Empty:
  match kd:
    case Sp.Stop{+s, +ho}:
      +u = U.sym.u(ll, P, eP, hk, hn, bits, 284, b1, y, bits, 256, r, s, [], [], {==})
      U4.clash.bt(Empty, 284, 256, U.fst({284 == 256 : U32}, U4.T2(b1, [], r, []), u), {==})
    case Sp.Lit{+x, +c1, +s, +hx, +k}:
      +u = U.sym.u(ll, P, eP, hk, hn, bits, 284, b1, y, bits, x, c1, s, [], [], {==})
      U2.clash.u(Empty, z => U32.is_lt(z, 256), 284, x, U.fst({284 == x : U32}, U4.T2(b1, [], c1, []), u), {==}, hx)
    case Sp.Ref{+c2, +g1, +s, +e2, +g2, +eb2, +hc2, +dc2, +g3, +ds2, +hd2, +f, +g4, +fb, +hr, +k}:
      +u1 = U.sym.u(ll, P, eP, hk, hn, bits, 284, b1, y, bits, c2, g1, s, [], [], {==})
      +ec = U.fst({284 == c2 : U32}, U4.T2(b1, [], g1, []), u1)
      +u2 = U.bits.u(5n, Sp.len_extra(c2), Equal.cong(U32, Nat, z => Sp.len_extra(z), 284, c2, ec), b1, 31, b2, eb, g1, e2, g2, eb2, [], [], U.snd({284 == c2 : U32}, U4.T2(b1, [], g1, []), u1))
      +ee = U.fst({31 == e2 : U32}, U4.T2(b2, [], g2, []), u2)
      +g = Equal.trans(Bool, Sp.len_code_ok(284, 31), Sp.len_code_ok(c2, 31), True{}, Equal.cong(U32, Bool, z => Sp.len_code_ok(z, 31), 284, c2, ec),
        Equal.trans(Bool, Sp.len_code_ok(c2, 31), Sp.len_code_ok(c2, e2), True{}, Equal.cong(U32, Bool, z => Sp.len_code_ok(c2, z), 31, e2, ee), hc2))
      Arr.C1.Bool.clash.ft(Empty, g)

# The laws' forms: at most 512 lengths as Nat.is_le
def law.len(+ll: List<&2, U32>, +dl: List<&2, U32>, +hk: {Sp.code_ok(ll) == True{} : Bool}, +hn: {Nat.is_le(List.length(&2, U32, ll), 512n) == True{} : Bool},
    +bits: List<&2, Bool>, +c: U32, +b1: List<&2, Bool>, +y: Sp.Sym<ll, bits, c, b1>, +hc: {U32.is_lt(285, c) == True{} : Bool},
    +o: List<&2, U32>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, bits, p, r>) -> Empty:
  bad.len(ll, dl, S.p2(15n), {==}, hk, nle.of(List.length(&2, U32, ll), 512n, hn), bits, c, b1, y, hc, o, p, r, kd)

def law.dist(+ll: List<&2, U32>, +dl: List<&2, U32>,
    +hkl: {Sp.code_ok(ll) == True{} : Bool}, +hnl: {Nat.is_le(List.length(&2, U32, ll), 512n) == True{} : Bool},
    +hkd: {Sp.code_ok(dl) == True{} : Bool}, +hnd: {Nat.is_le(List.length(&2, U32, dl), 512n) == True{} : Bool},
    +bits: List<&2, Bool>, +c: U32, +b1: List<&2, Bool>, +y: Sp.Sym<ll, bits, c, b1>, +e: U32, +b2: List<&2, Bool>, +eb: Sp.Bits<Sp.len_extra(c), b1, e, b2>, +hc: {Sp.len_code_ok(c, e) == True{} : Bool},
    +dc: U32, +b3: List<&2, Bool>, +ds: Sp.Sym<dl, b2, dc, b3>, +hd: {U32.is_lt(29, dc) == True{} : Bool},
    +o: List<&2, U32>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, bits, p, r>) -> Empty:
  bad.dist(ll, dl, S.p2(15n), {==}, hkl, nle.of(List.length(&2, U32, ll), 512n, hnl), hkd, nle.of(List.length(&2, U32, dl), 512n, hnd), bits, c, b1, y, e, b2, eb, hc, dc, b3, ds, hd, o, p, r, kd)

def law.long(+ll: List<&2, U32>, +dl: List<&2, U32>, +hk: {Sp.code_ok(ll) == True{} : Bool}, +hn: {Nat.is_le(List.length(&2, U32, ll), 512n) == True{} : Bool},
    +bits: List<&2, Bool>, +b1: List<&2, Bool>, +y: Sp.Sym<ll, bits, 284, b1>, +b2: List<&2, Bool>, +eb: Sp.Bits<5n, b1, 31, b2>,
    +o: List<&2, U32>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, bits, p, r>) -> Empty:
  bad.long(ll, dl, S.p2(15n), {==}, hk, nle.of(List.length(&2, U32, ll), 512n, hn), bits, b1, y, b2, eb, o, p, r, kd)
