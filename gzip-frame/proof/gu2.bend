# A gzip member, and so a gzip file, is unambiguous (soundness plan S0,
# xsd 3): one header (gu1), FHCRC's bytes there or not as FLG says, then
# one DEFLATE stream (deflate/proof/su5), whose output fixes the 8 trailer
# bytes, so the tail. And the expansion bound: a member's output and 1032
# times its tail fit in 1032 times its bytes; a file's output in 1032
# times its bytes.
import Base
import ../SPEC.bend as G
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as Sm
import ../../deflate/proof/su1.bend as U
import ../../deflate/proof/su5.bend as U5
import ../../deflate/proof/su6.bend as U6
import ./gu1.bend as H
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

def L(+xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def ap(+a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

def pf(p: List<&2, U32> & List<&2, U32>) -> List<&2, U32>:
  match p:
    case (+a, +b):
      a

def ps(p: List<&2, U32> & List<&2, U32>) -> List<&2, U32>:
  match p:
    case (+a, +b):
      b

def pr.f(+o1: List<&2, U32>, +t1: List<&2, U32>, +o2: List<&2, U32>, +t2: List<&2, U32>, +e: {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}) -> {o1 == o2 : List<&2, U32>}:
  Equal.cong(List<&2, U32> & List<&2, U32>, List<&2, U32>, p => pf(p), (o1, t1), (o2, t2), e)

def pr.s(+o1: List<&2, U32>, +t1: List<&2, U32>, +o2: List<&2, U32>, +t2: List<&2, U32>, +e: {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}) -> {t1 == t2 : List<&2, U32>}:
  Equal.cong(List<&2, U32> & List<&2, U32>, List<&2, U32>, p => ps(p), (o1, t1), (o2, t2), e)

def tr.inf(+r1: List<&2, U32>, +r2: List<&2, U32>, +e: {r2 == r1 : List<&2, U32>}, +o: List<&2, U32>, +a: List<&2, U32>, +kd: Sp.Inflate<r2, o, a>) -> Sp.Inflate<r1, o, a>:
  %e : Sp.Inflate<_, o, a>
  kd

def tr.gz(+z1: List<&2, U32>, +z2: List<&2, U32>, +e: {z2 == z1 : List<&2, U32>}, +o: List<&2, U32>, +kd: G.Gzip<z2, o>) -> G.Gzip<z1, o>:
  %e : G.Gzip<_, o>
  kd

def tr.mem(+z1: List<&2, U32>, +z2: List<&2, U32>, +e: {z2 == z1 : List<&2, U32>}, +o: List<&2, U32>, +t: List<&2, U32>, +kd: G.Member<z2, o, t>) -> G.Member<z1, o, t>:
  %e : G.Member<_, o, t>
  kd

def bt2(+flg1: U32, +flg2: U32, +H1: List<&2, U32>, +H2: List<&2, U32>, +c: List<&2, U32>, +ef: {flg1 == flg2 : U32}, +eh: {H1 == H2 : List<&2, U32>}, +h: {G.hcrc_ok(flg2, H2, c) == True{} : Bool}) -> {G.hcrc_ok(flg1, H1, c) == True{} : Bool}:
  %Equal.sym(U32, flg1, flg2, ef) : {G.hcrc_ok(_, H1, c) == True{} : Bool}
  %Equal.sym(List<&2, U32>, H1, H2, eh) : {G.hcrc_ok(flg2, _, c) == True{} : Bool}
  h

# the trailer: the same output, then two tails
def trl(+o: List<&2, U32>, +t1: List<&2, U32>, +t2: List<&2, U32>, +e: {ap(G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t1)) == ap(G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t2)) : List<&2, U32>}) -> {t1 == t2 : List<&2, U32>}:
  +c1 = H.cancel.l(G.le32(G.crc32(o)), G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t1), ap(G.le32(U32.from_nat(L(o))), t2), {==}, e)
  +c2 = H.cancel.l(G.le32(U32.from_nat(L(o))), G.le32(U32.from_nat(L(o))), t1, t2, {==}, U.snd({G.le32(G.crc32(o)) == G.le32(G.crc32(o)) : List<&2, U32>}, {ap(G.le32(U32.from_nat(L(o))), t1) == ap(G.le32(U32.from_nat(L(o))), t2) : List<&2, U32>}, c1))
  U.snd({G.le32(U32.from_nat(L(o))) == G.le32(U32.from_nat(L(o))) : List<&2, U32>}, {t1 == t2 : List<&2, U32>}, c2)

def HP(+H1: List<&2, U32>, +H2: List<&2, U32>, +W1: List<&2, U32>, +W2: List<&2, U32>) -> Data:
  Sigma<&2, &2, {H1 == H2 : List<&2, U32>}, _ => {W1 == W2 : List<&2, U32>}>

def mem.u(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +z: List<&2, U32>, +o1: List<&2, U32>, +t1: List<&2, U32>, +o2: List<&2, U32>, +t2: List<&2, U32>, +m1: G.Member<z, o1, t1>, +m2: G.Member<z, o2, t2>) -> {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}:
  match m1:
    case G.Member{+flg1, +hf1, +mt1, +hm1, +xfl1, +os1, +ex1, +hx1, +nm1, +hn1, +cm1, +hc1, +hby1, +c1, +h161, +r1, +hb1, +a1, +inf1, +ht1}:
      match m2:
        case G.Member{+flg2, +hf2, +mt2, +hm2, +xfl2, +os2, +ex2, +hx2, +nm2, +hn2, +cm2, +hc2, +hby2, +c2, +h162, +r2, +hb2, +a2, +inf2, +ht2}:
          +H1 = H.hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1)
          +H2 = H.hdr(flg2, mt2, xfl2, os2, ex2, nm2, cm2)
          +e = Equal.trans(List<&2, U32>, ap(H1, ap(c1, r1)), z, ap(H2, ap(c2, r2)), Equal.sym(List<&2, U32>, z, ap(H1, ap(c1, r1)), hb1), hb2)
          +u = H.hdr.u(flg1, mt1, hm1, xfl1, os1, ex1, hx1, nm1, hn1, cm1, hc1, flg2, mt2, hm2, xfl2, os2, ex2, hx2, nm2, hn2, cm2, hc2, ap(c1, r1), ap(c2, r2), e)
          +ef = U.fst({flg1 == flg2 : U32}, HP(H1, H2, ap(c1, r1), ap(c2, r2)), u)
          +hw = U.snd({flg1 == flg2 : U32}, HP(H1, H2, ap(c1, r1), ap(c2, r2)), u)
          +eh = U.fst({H1 == H2 : List<&2, U32>}, {ap(c1, r1) == ap(c2, r2) : List<&2, U32>}, hw)
          +eW = U.snd({H1 == H2 : List<&2, U32>}, {ap(c1, r1) == ap(c2, r2) : List<&2, U32>}, hw)
          +hl = H.c16.len(G.flag(flg1, 1n), H1, H1, c1, c2, h161, bt2(flg1, flg2, H1, H2, c2, ef, eh, h162))
          +er = U.snd({c1 == c2 : List<&2, U32>}, {r1 == r2 : List<&2, U32>}, H.cancel.l(c1, c2, r1, r2, hl, eW))
          +pu = U5.inflate.u(P, eP, r1, o1, a1, o2, a2, inf1, tr.inf(r1, r2, Equal.sym(List<&2, U32>, r1, r2, er), o2, a2, inf2))
          +eo = pr.f(o1, a1, o2, a2, pu)
          +ea = pr.s(o1, a1, o2, a2, pu)
          +T1 = ap(G.le32(G.crc32(o1)), ap(G.le32(U32.from_nat(L(o1))), t1))
          +T2 = ap(G.le32(G.crc32(o2)), ap(G.le32(U32.from_nat(L(o2))), t2))
          +T2b = ap(G.le32(G.crc32(o1)), ap(G.le32(U32.from_nat(L(o1))), t2))
          +eT = Equal.trans(List<&2, U32>, T1, a1, T2b, Equal.sym(List<&2, U32>, a1, T1, ht1),
            Equal.trans(List<&2, U32>, a1, a2, T2b, ea, Equal.trans(List<&2, U32>, a2, T2, T2b, ht2, Equal.cong(List<&2, U32>, List<&2, U32>, w => ap(G.le32(G.crc32(w)), ap(G.le32(U32.from_nat(L(w))), t2)), o2, o1, Equal.sym(List<&2, U32>, o1, o2, eo)))))
          U5.pr.eq(o1, t1, o2, t2, eo, trl(o1, t1, t2, eT))

# no member has no bytes
def mem.nil(+o: List<&2, U32>, +t: List<&2, U32>, +m: G.Member<[], o, t>) -> Empty:
  match m:
    case G.Member{+flg, +hf, +mt, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm, +hc, +hby, +c16, +h16, +r, +hb, +a, +inf, +ht}:
      +X = ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, ap(cm, ap(c16, r))))}})
      U.con.nil(U32, Empty, 31, Con{139, Con{8, Con{flg, X}}}, Equal.sym(List<&2, U32>, [], Con{31, Con{139, Con{8, Con{flg, X}}}}, Equal.trans(List<&2, U32>, [], ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), ap(c16, r)), Con{31, Con{139, Con{8, Con{flg, X}}}}, hb, H.hdr.assoc(flg, mt, xfl, os, ex, nm, cm, ap(c16, r)))))

def gz.nil(+o: List<&2, U32>, +g: G.Gzip<[], o>) -> Empty:
  match g:
    case G.One{+m}:
      mem.nil(o, [], m)
    case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
      mem.nil(o1, rest, m)

def gsz(-z: List<&2, U32>, -o: List<&2, U32>, g: G.Gzip<z, o>) -> Nat:
  match g:
    case G.One{m}:
      0n
    case G.Many{o1, rest, m, o2, k, ho}:
      1n+gsz(rest, o2, k)

def gz.u(fu: Nat, +P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +z: List<&2, U32>, +o1: List<&2, U32>, +o2: List<&2, U32>, +g1: G.Gzip<z, o1>, +g2: G.Gzip<z, o2>, +hf: {Nat.is_lt(gsz(z, o1, g1), fu) == True{} : Bool}) -> {o1 == o2 : List<&2, U32>}:
  match fu g1:
    case 0n g1:
      Nt.nolt0({o1 == o2 : List<&2, U32>}, gsz(z, o1, g1), hf)
    case 1n+(+fp) G.One{+m1}:
      match g2:
        case G.One{+m2}:
          pr.f(o1, [], o2, [], mem.u(P, eP, z, o1, [], o2, [], m1, m2))
        case G.Many{+oa, +ra, +ma, +ob, +kb, +ho}:
          Empty.absurd({o1 == o2 : List<&2, U32>}, gz.nil(ob, tr.gz([], ra, pr.s(oa, ra, o1, [], mem.u(P, eP, z, oa, ra, o1, [], ma, m1)), ob, kb)))
    case 1n+(+fp) G.Many{+oa, +ra, +ma, +ob, +kb, +ho}:
      match g2:
        case G.One{+m2}:
          Empty.absurd({o1 == o2 : List<&2, U32>}, gz.nil(ob, tr.gz([], ra, pr.s(oa, ra, o2, [], mem.u(P, eP, z, oa, ra, o2, [], ma, m2)), ob, kb)))
        case G.Many{+oc, +rc, +mc, +od, +kd, +hd}:
          +pu = mem.u(P, eP, z, oa, ra, oc, rc, ma, mc)
          +er = pr.s(oa, ra, oc, rc, pu)
          +eb = gz.u(fp, P, eP, ra, ob, od, kb, tr.gz(ra, rc, Equal.sym(List<&2, U32>, ra, rc, er), od, kd), hf)
          Equal.trans(List<&2, U32>, o1, ap(oa, ob), o2, ho, Equal.trans(List<&2, U32>, ap(oa, ob), ap(oc, od), o2, H.app2(oa, oc, ob, od, pr.f(oa, ra, oc, rc, pu), eb), Equal.sym(List<&2, U32>, o2, ap(oc, od), hd)))

def gzip.u(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +z: List<&2, U32>, +o1: List<&2, U32>, +o2: List<&2, U32>, +g1: G.Gzip<z, o1>, +g2: G.Gzip<z, o2>) -> {o1 == o2 : List<&2, U32>}:
  gz.u(1n+gsz(z, o1, g1), P, eP, z, o1, o2, g1, g2, Nt.lt.self2(gsz(z, o1, g1)))

# Sizes
# -----

def mem.sz(+z: List<&2, U32>, +o: List<&2, U32>, +t: List<&2, U32>, +m: G.Member<z, o, t>) -> U6.LE(Nat.add(L(o), Nat.mul(L(t), 1032n)), Nat.mul(L(z), 1032n)):
  match m:
    case G.Member{+flg, +hf, +mt, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm, +hc, +hby, +c16, +h16, +r, +hb, +a, +inf, +ht}:
      +Hd = H.hdr(flg, mt, xfl, os, ex, nm, cm)
      +h1 = U6.inflate.sz(r, o, a, inf)
      +ea = Equal.trans(Nat, L(a), L(ap(G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t))), Nat.add(8n, L(t)), Equal.cong(List<&2, U32>, Nat, w => L(w), a, ap(G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t)), ht),
        Equal.trans(Nat, L(ap(G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t))), Nat.add(4n, L(ap(G.le32(U32.from_nat(L(o))), t))), Nat.add(8n, L(t)), U.len.app(U32, G.le32(G.crc32(o)), ap(G.le32(U32.from_nat(L(o))), t)),
          Equal.cong(Nat, Nat, w => Nat.add(4n, w), L(ap(G.le32(U32.from_nat(L(o))), t)), Nat.add(4n, L(t)), U.len.app(U32, G.le32(U32.from_nat(L(o))), t))))
      +hta = U6.le.of.add(L(t), L(a), 8n, ea)
      +ez = Equal.trans(Nat, L(z), L(ap(Hd, ap(c16, r))), Nat.add(Nat.add(L(Hd), L(c16)), L(r)), Equal.cong(List<&2, U32>, Nat, w => L(w), z, ap(Hd, ap(c16, r)), hb),
        Equal.trans(Nat, L(ap(Hd, ap(c16, r))), Nat.add(L(Hd), Nat.add(L(c16), L(r))), Nat.add(Nat.add(L(Hd), L(c16)), L(r)),
          Equal.trans(Nat, L(ap(Hd, ap(c16, r))), Nat.add(L(Hd), L(ap(c16, r))), Nat.add(L(Hd), Nat.add(L(c16), L(r))), U.len.app(U32, Hd, ap(c16, r)), Equal.cong(Nat, Nat, w => Nat.add(L(Hd), w), L(ap(c16, r)), Nat.add(L(c16), L(r)), U.len.app(U32, c16, r))),
          Equal.sym(Nat, Nat.add(Nat.add(L(Hd), L(c16)), L(r)), Nat.add(L(Hd), Nat.add(L(c16), L(r))), Arr.C4.Nat.add_assoc(L(Hd), L(c16), L(r)))))
      +hrz = U6.le.of.add(L(r), L(z), Nat.add(L(Hd), L(c16)), ez)
      U6.le.trans(Nat.add(L(o), Nat.mul(L(t), 1032n)), Nat.add(L(o), Nat.mul(L(a), 1032n)), Nat.mul(L(z), 1032n), U6.le.addl(L(o), Nat.mul(L(t), 1032n), Nat.mul(L(a), 1032n), U6.mul.mono(L(t), L(a), 1032n, hta)),
        U6.le.trans(Nat.add(L(o), Nat.mul(L(a), 1032n)), Nat.mul(L(r), 1032n), Nat.mul(L(z), 1032n), h1, U6.mul.mono(L(r), L(z), 1032n, hrz)))

def gz.sz(fu: Nat, +z: List<&2, U32>, +o: List<&2, U32>, +g: G.Gzip<z, o>, +hf: {Nat.is_lt(gsz(z, o, g), fu) == True{} : Bool}) -> U6.LE(L(o), Nat.mul(L(z), 1032n)):
  match fu g:
    case 0n g:
      Nt.nolt0(U6.LE(L(o), Nat.mul(L(z), 1032n)), gsz(z, o, g), hf)
    case 1n+(+fp) G.One{+m}:
      Nt.le.rw(L(o), Nat.add(L(o), 0n), Nat.mul(L(z), 1032n), Equal.sym(Nat, Nat.add(L(o), 0n), L(o), Arr.C4.Nat.add_zero(L(o))), mem.sz(z, o, [], m))
    case 1n+(+fp) G.Many{+o1, +rest, +m, +o2, +k, +ho}:
      +h = U6.le.trans(Nat.add(L(o1), L(o2)), Nat.add(L(o1), Nat.mul(L(rest), 1032n)), Nat.mul(L(z), 1032n), U6.le.addl(L(o1), L(o2), Nat.mul(L(rest), 1032n), gz.sz(fp, rest, o2, k, hf)), mem.sz(z, o1, rest, m))
      Nt.le.rw(L(o), Nat.add(L(o1), L(o2)), Nat.mul(L(z), 1032n), Equal.trans(Nat, L(o), L(ap(o1, o2)), Nat.add(L(o1), L(o2)), Equal.cong(List<&2, U32>, Nat, w => L(w), o, ap(o1, o2), ho), U.len.app(U32, o1, o2)), h)

def lawform(+o: List<&2, U32>, +z: List<&2, U32>, +h: U6.LE(L(o), Nat.mul(L(z), 1032n))) -> {Nat.is_le(Pk.lenn(o), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}:
  +h2 = U6.le.trans(L(o), Nat.mul(L(z), 1032n), Nat.add(Nat.mul(L(z), 1032n), 258n), h, Nt.le.addr(Nat.mul(L(z), 1032n), 258n))
  %Equal.sym(Nat, Pk.lenn(o), L(o), U6.lenn.eq(o)) : {Nat.is_le(_, Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}
  %Equal.sym(Nat, Pk.lenn(z), L(z), U6.lenn.eq(z)) : {Nat.is_le(L(o), Nat.add(Nat.mul(_, 1032n), 258n)) == True{} : Bool}
  U6.le.is(L(o), Nat.add(Nat.mul(L(z), 1032n), 258n), h2)

def member.size(+z: List<&2, U32>, +o: List<&2, U32>, +t: List<&2, U32>, +m: G.Member<z, o, t>) -> {Nat.is_le(Pk.lenn(o), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}:
  lawform(o, z, U6.le.trans(L(o), Nat.add(L(o), Nat.mul(L(t), 1032n)), Nat.mul(L(z), 1032n), Nt.le.addr(L(o), Nat.mul(L(t), 1032n)), mem.sz(z, o, t, m)))

def gzip.size(+z: List<&2, U32>, +o: List<&2, U32>, +g: G.Gzip<z, o>) -> {Nat.is_le(Pk.lenn(o), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}:
  lawform(o, z, gz.sz(1n+gsz(z, o, g), z, o, g, Nt.lt.self2(gsz(z, o, g))))
