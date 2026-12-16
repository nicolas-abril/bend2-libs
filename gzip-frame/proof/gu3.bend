# What SPEC.bend calls damaged is no gzip file (soundness plan S0, xsd 3).
# The members a Damaged case reads are the gzip file's own first members
# (gu2: a member is unambiguous), so after them comes the empty list or
# the rest of the gzip file. NoBytes: a member has a header; Stray: a
# member begins 31 139; BadHeader: a member's CM is 8 and FLG under 32;
# BadHcrc: the header is the member's, so FHCRC's bytes are its; BadCheck:
# the good member's stream is the gzip member's (spec_inflate_tail, then
# spec_inflate_unique), so its trailer is the one the file holds.
import Base
import ../SPEC.bend as G
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as Sm
import ../../deflate/proof/su1.bend as U
import ../../deflate/proof/su5.bend as U5
import ./gu1.bend as H
import ./gu2.bend as M
import ./gzf.bend as Gf
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def L(+xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def ap(+a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

# le32 is one-to-one
def tl(+xs: List<&2, U32>) -> List<&2, U32>:
  U.tl(U32, xs)

def h(+xs: List<&2, U32>) -> U32:
  U.hd(U32, 0, xs)

def rd4(+xs: List<&2, U32>) -> U32:
  By.b4(By.byte0(h(xs)), By.byte0(h(tl(xs))), By.byte0(h(tl(tl(xs)))), By.byte0(h(tl(tl(tl(xs))))))

def le32.inj(+a: U32, +b: U32, +e: {G.le32(a) == G.le32(b) : List<&2, U32>}) -> {a == b : U32}:
  Equal.trans(U32, a, rd4(G.le32(a)), b, Equal.sym(U32, rd4(G.le32(a)), a, Gf.le4(a)), Equal.trans(U32, rd4(G.le32(a)), rd4(G.le32(b)), b, Equal.cong(List<&2, U32>, U32, w => rd4(w), G.le32(a), G.le32(b), e), Gf.le4(b)))

# Members, then a gzip file of the same bytes
# -------------------------------------------

type MG<-t: List<&2, U32>> is Data:
  MNil{e: {t == [] : List<&2, U32>}}
  MGz{o: List<&2, U32>, g: G.Gzip<t, o>}

def msz(-z: List<&2, U32>, -o: List<&2, U32>, -t: List<&2, U32>, k: G.Members<z, o, t>) -> Nat:
  match k:
    case G.Nomore{hb, ho}:
      0n
    case G.More{o1, rest, m, o2, k2, ho}:
      1n+msz(rest, o2, t, k2)

def tr.ms(+z1: List<&2, U32>, +z2: List<&2, U32>, +e: {z2 == z1 : List<&2, U32>}, +o: List<&2, U32>, +t: List<&2, U32>, +kd: G.Members<z2, o, t>) -> G.Members<z1, o, t>:
  %e : G.Members<_, o, t>
  kd

def ms.nil(+o: List<&2, U32>, +t: List<&2, U32>, +k: G.Members<[], o, t>) -> {t == [] : List<&2, U32>}:
  match k:
    case G.Nomore{+hb, +ho}:
      Equal.sym(List<&2, U32>, [], t, hb)
    case G.More{+o1, +rest, +m, +o2, +k2, +ho}:
      Empty.absurd({t == [] : List<&2, U32>}, M.mem.nil(o1, rest, m))

def mg(fu: Nat, +P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +z: List<&2, U32>, +out: List<&2, U32>, +t: List<&2, U32>, +k: G.Members<z, out, t>, +o: List<&2, U32>, +g: G.Gzip<z, o>, +hf: {Nat.is_lt(msz(z, out, t, k), fu) == True{} : Bool}) -> MG<t>:
  match fu k:
    case 0n k:
      Nt.nolt0(MG<t>, msz(z, out, t, k), hf)
    case 1n+(+fp) G.Nomore{+hb, +ho}:
      MGz{o, M.tr.gz(t, z, hb, o, g)}
    case 1n+(+fp) G.More{+o1, +rest, +m, +o2, +k2, +ho}:
      match g:
        case G.One{+m2}:
          +er = M.pr.s(o1, rest, o, [], M.mem.u(P, eP, z, o1, rest, o, [], m, m2))
          MNil{ms.nil(o2, t, tr.ms([], rest, er, o2, t, k2))}
        case G.Many{+oa, +ra, +ma, +ob, +kb, +hob}:
          +er = M.pr.s(o1, rest, oa, ra, M.mem.u(P, eP, z, o1, rest, oa, ra, m, ma))
          mg(fp, P, eP, rest, o2, t, k2, ob, M.tr.gz(rest, ra, Equal.sym(List<&2, U32>, rest, ra, er), ob, kb), hf)

def members.gz(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +z: List<&2, U32>, +out: List<&2, U32>, +t: List<&2, U32>, +k: G.Members<z, out, t>, +o: List<&2, U32>, +g: G.Gzip<z, o>) -> MG<t>:
  mg(1n+msz(z, out, t, k), P, eP, z, out, t, k, o, g, Nt.lt.self2(msz(z, out, t, k)))

# a header's bytes begin with 31 139 8 FLG
def hdr.con(+flg: U32, +mt: List<&2, U32>, +xfl: U32, +os: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +W: List<&2, U32>) -> {ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), W) == H.H4(31, 139, 8, flg, ap(mt, H.Yf(xfl, os, ex, nm, cm, W))) : List<&2, U32>}:
  H.hdr.assoc(flg, mt, xfl, os, ex, nm, cm, W)

def nonempty(-T: Type, +t: List<&2, U32>, +a: U32, +X: List<&2, U32>, +ht: {t == Con{a, X} : List<&2, U32>}, +e: {t == [] : List<&2, U32>}) -> T:
  U.con.nil(U32, T, a, X, Equal.trans(List<&2, U32>, Con{a, X}, t, [], Equal.sym(List<&2, U32>, t, Con{a, X}, ht), e))

# Stray
# -----

def mem.ids(+t: List<&2, U32>, +o: List<&2, U32>, +r: List<&2, U32>, +m: G.Member<t, o, r>) -> {G.ids_ok(t) == True{} : Bool}:
  match m:
    case G.Member{+flg, +hf, +mt, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm, +hc, +hby, +c16, +h16, +rest, +hb, +a, +inf, +ht}:
      +e = Equal.trans(List<&2, U32>, t, ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), ap(c16, rest)), H.H4(31, 139, 8, flg, ap(mt, H.Yf(xfl, os, ex, nm, cm, ap(c16, rest)))), hb, hdr.con(flg, mt, xfl, os, ex, nm, cm, ap(c16, rest)))
      Equal.cong(List<&2, U32>, Bool, w => G.ids_ok(w), t, H.H4(31, 139, 8, flg, ap(mt, H.Yf(xfl, os, ex, nm, cm, ap(c16, rest)))), e)

def gz.ids(+t: List<&2, U32>, +o: List<&2, U32>, +g: G.Gzip<t, o>) -> {G.ids_ok(t) == True{} : Bool}:
  match g:
    case G.One{+m}:
      mem.ids(t, o, [], m)
    case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
      mem.ids(t, o1, rest, m)

def stray(+t: List<&2, U32>, +hne: {List.is_empty(&2, U32, t) == False{} : Bool}, +hid: {G.ids_ok(t) == False{} : Bool}, +mgt: MG<t>) -> Empty:
  match mgt:
    case MNil{+e}:
      Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, List.is_empty(&2, U32, t), True{}, Equal.sym(Bool, List.is_empty(&2, U32, t), False{}, hne), Equal.cong(List<&2, U32>, Bool, w => List.is_empty(&2, U32, w), t, [], e)))
    case MGz{+o, +g}:
      Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, G.ids_ok(t), True{}, Equal.sym(Bool, G.ids_ok(t), False{}, hid), gz.ids(t, o, g)))

# BadHeader
# ---------

def BH(+cm: U32, +flg: U32) -> Bool:
  Bool.and(U32.is_eq(cm, 8), U32.is_lt(flg, 32))

def mem.bh(+t: List<&2, U32>, +cm: U32, +flg: U32, +rest: List<&2, U32>, +ht: {t == ap([31, 139, cm, flg], rest) : List<&2, U32>}, +bad: {BH(cm, flg) == False{} : Bool}, +o: List<&2, U32>, +r: List<&2, U32>, +m: G.Member<t, o, r>) -> Empty:
  match m:
    case G.Member{+f2, +hf, +mt, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm2, +hc, +hby, +c16, +h16, +rs, +hb, +a, +inf, +htt}:
      +X = ap(mt, H.Yf(xfl, os, ex, nm, cm2, ap(c16, rs)))
      +e = Equal.trans(List<&2, U32>, H.H4(31, 139, cm, flg, rest), t, H.H4(31, 139, 8, f2, X), Equal.sym(List<&2, U32>, t, H.H4(31, 139, cm, flg, rest), ht),
        Equal.trans(List<&2, U32>, t, ap(H.hdr(f2, mt, xfl, os, ex, nm, cm2), ap(c16, rs)), H.H4(31, 139, 8, f2, X), hb, hdr.con(f2, mt, xfl, os, ex, nm, cm2, ap(c16, rs))))
      +e2 = U.con.tl(U32, 139, 139, Con{cm, Con{flg, rest}}, Con{8, Con{f2, X}}, U.con.tl(U32, 31, 31, Con{139, Con{cm, Con{flg, rest}}}, Con{139, Con{8, Con{f2, X}}}, e))
      +ec = U.con.hd(U32, cm, 8, Con{flg, rest}, Con{f2, X}, e2)
      +ef = U.con.hd(U32, flg, f2, rest, X, U.con.tl(U32, cm, 8, Con{flg, rest}, Con{f2, X}, e2))
      +g = Equal.trans(Bool, BH(cm, flg), BH(8, flg), True{}, Equal.cong(U32, Bool, w => BH(w, flg), cm, 8, ec), Equal.trans(Bool, BH(8, flg), BH(8, f2), True{}, Equal.cong(U32, Bool, w => BH(8, w), flg, f2, ef), hf))
      Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, BH(cm, flg), True{}, Equal.sym(Bool, BH(cm, flg), False{}, bad), g))

def badhdr(+t: List<&2, U32>, +cm: U32, +flg: U32, +rest: List<&2, U32>, +ht: {t == ap([31, 139, cm, flg], rest) : List<&2, U32>}, +bad: {BH(cm, flg) == False{} : Bool}, +mgt: MG<t>) -> Empty:
  match mgt:
    case MNil{+e}:
      nonempty(Empty, t, 31, Con{139, Con{cm, Con{flg, rest}}}, ht, e)
    case MGz{+o, +g}:
      match g:
        case G.One{+m}:
          mem.bh(t, cm, flg, rest, ht, bad, o, [], m)
        case G.Many{+o1, +r1, +m, +o2, +k, +ho}:
          mem.bh(t, cm, flg, rest, ht, bad, o1, r1, m)

# BadHcrc
# -------

def c16.two(set: Bool, +hd: List<&2, U32>, +c: List<&2, U32>, +hs: {set == True{} : Bool}, +h: {G.hcrc_ok.if(hd, c, set) == True{} : Bool}) -> {L(c) == 2n : Nat}:
  match set:
    case False{}:
      Arr.C1.Bool.clash.ft({L(c) == 2n : Nat}, hs)
    case True{}:
      H.be2(c, U32.and(U32.and(G.crc32(hd), 65535), 255), U32.and(U32.shrn(U32.and(G.crc32(hd), 65535), 8n), 255), h)

def mem.hc(+t: List<&2, U32>, +flg: U32, +mt: List<&2, U32>, +hm: {L(mt) == 4n : Nat}, +xfl: U32, +os: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hn: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hc: {G.zstr_ok(flg, 4n, cm) == True{} : Bool},
    +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +bad: {G.hcrc_ok(flg, H.hdr(flg, mt, xfl, os, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>},
    +o: List<&2, U32>, +r: List<&2, U32>, +m: G.Member<t, o, r>) -> Empty:
  match m:
    case G.Member{+f2, +hf2, +mt2, +hm2, +xfl2, +os2, +ex2, +hx2, +nm2, +hn2, +cm2, +hc2, +hby2, +c16, +h16, +rs, +hb, +a, +inf, +htt}:
      +H1 = H.hdr(flg, mt, xfl, os, ex, nm, cm)
      +H2 = H.hdr(f2, mt2, xfl2, os2, ex2, nm2, cm2)
      +e = Equal.trans(List<&2, U32>, ap(H1, Con{c0, Con{c1, rest}}), t, ap(H2, ap(c16, rs)), Equal.sym(List<&2, U32>, t, ap(H1, Con{c0, Con{c1, rest}}), ht), hb)
      +u = H.hdr.u(flg, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, f2, mt2, hm2, xfl2, os2, ex2, hx2, nm2, hn2, cm2, hc2, Con{c0, Con{c1, rest}}, ap(c16, rs), e)
      +ef = U.fst({flg == f2 : U32}, M.HP(H1, H2, Con{c0, Con{c1, rest}}, ap(c16, rs)), u)
      +hw = U.snd({flg == f2 : U32}, M.HP(H1, H2, Con{c0, Con{c1, rest}}, ap(c16, rs)), u)
      +eh = U.fst({H1 == H2 : List<&2, U32>}, {Con{c0, Con{c1, rest}} == ap(c16, rs) : List<&2, U32>}, hw)
      +eW = U.snd({H1 == H2 : List<&2, U32>}, {Con{c0, Con{c1, rest}} == ap(c16, rs) : List<&2, U32>}, hw)
      +h16b = M.bt2(flg, f2, H1, H2, c16, ef, eh, h16)
      +l2 = c16.two(G.flag(flg, 1n), H1, c16, hs, h16b)
      +ec = U.fst({[c0, c1] == c16 : List<&2, U32>}, {rest == rs : List<&2, U32>}, H.cancel.l([c0, c1], c16, rest, rs, Equal.sym(Nat, L(c16), 2n, l2), eW))
      +g = Equal.trans(Bool, G.hcrc_ok(flg, H1, [c0, c1]), G.hcrc_ok(flg, H1, c16), True{}, Equal.cong(List<&2, U32>, Bool, w => G.hcrc_ok(flg, H1, w), [c0, c1], c16, ec), h16b)
      Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, G.hcrc_ok(flg, H1, [c0, c1]), True{}, Equal.sym(Bool, G.hcrc_ok(flg, H1, [c0, c1]), False{}, bad), g))

# BadCheck
# --------

def CK(+crc: U32, +isize: U32, +o2: List<&2, U32>) -> Bool:
  Bool.and(U32.is_eq(crc, G.crc32(o2)), U32.is_eq(isize, U32.from_nat(L(o2))))

def TR(+c: U32, +s: U32, +t: List<&2, U32>) -> List<&2, U32>:
  ap(G.le32(c), ap(G.le32(s), t))

def tr.mem2(+z1: List<&2, U32>, +z2: List<&2, U32>, +e: {z2 == z1 : List<&2, U32>}, +o: List<&2, U32>, +t: List<&2, U32>, +kd: G.Member<z2, o, t>) -> G.Member<z1, o, t>:
  M.tr.mem(z1, z2, e, o, t, kd)

def assoc3(+H1: List<&2, U32>, +c: List<&2, U32>, +s: List<&2, U32>, +X: List<&2, U32>) -> {ap(H1, ap(c, ap(s, X))) == ap(ap(H1, ap(c, s)), X) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, ap(H1, ap(c, ap(s, X))), ap(H1, ap(ap(c, s), X)), ap(ap(H1, ap(c, s)), X),
    Equal.cong(List<&2, U32>, List<&2, U32>, w => ap(H1, w), ap(c, ap(s, X)), ap(ap(c, s), X), Equal.sym(List<&2, U32>, ap(ap(c, s), X), ap(c, ap(s, X)), U.assoc(U32, c, s, X))),
    Equal.sym(List<&2, U32>, ap(ap(H1, ap(c, s)), X), ap(H1, ap(ap(c, s), X)), U.assoc(U32, H1, ap(c, s), X)))

# a gzip member of body ++ X, and a member of body ++ (le32(crc32 o2) ++
# le32(|o2|) ++ tail) with output o2: X begins with le32(crc32 o2) le32(|o2|)
def check.mem(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +body: List<&2, U32>, +o2: List<&2, U32>, +X: List<&2, U32>,
    +flg: U32, +mt: List<&2, U32>, +hm: {L(mt) == 4n : Nat}, +xfl: U32, +os: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hn: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hc: {G.zstr_ok(flg, 4n, cm) == True{} : Bool},
    +c16: List<&2, U32>, +h16: {G.hcrc_ok(flg, H.hdr(flg, mt, xfl, os, ex, nm, cm), c16) == True{} : Bool}, +s: List<&2, U32>, +eb: {body == ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), ap(c16, s)) : List<&2, U32>}, +infX: Sp.Inflate<ap(s, X), o2, X>,
    +oa: List<&2, U32>, +ra: List<&2, U32>, +m: G.Member<ap(body, X), oa, ra>) -> Sigma<&2, &2, {X == TR(G.crc32(oa), U32.from_nat(L(oa)), ra) : List<&2, U32>}, _ => {o2 == oa : List<&2, U32>}>:
  match m:
    case G.Member{+f2, +hf2, +mt2, +hm2, +xfl2, +os2, +ex2, +hx2, +nm2, +hn2, +cm2, +hc2, +hby2, +c2, +h162, +rm, +hbm, +am, +infm, +htm}:
      +H1 = H.hdr(flg, mt, xfl, os, ex, nm, cm)
      +H2 = H.hdr(f2, mt2, xfl2, os2, ex2, nm2, cm2)
      +e = Equal.trans(List<&2, U32>, ap(H1, ap(c16, ap(s, X))), ap(body, X), ap(H2, ap(c2, rm)),
        Equal.trans(List<&2, U32>, ap(H1, ap(c16, ap(s, X))), ap(ap(H1, ap(c16, s)), X), ap(body, X), assoc3(H1, c16, s, X), Equal.cong(List<&2, U32>, List<&2, U32>, w => ap(w, X), ap(H1, ap(c16, s)), body, Equal.sym(List<&2, U32>, body, ap(H1, ap(c16, s)), eb))), hbm)
      +u = H.hdr.u(flg, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, f2, mt2, hm2, xfl2, os2, ex2, hx2, nm2, hn2, cm2, hc2, ap(c16, ap(s, X)), ap(c2, rm), e)
      +ef = U.fst({flg == f2 : U32}, M.HP(H1, H2, ap(c16, ap(s, X)), ap(c2, rm)), u)
      +hw = U.snd({flg == f2 : U32}, M.HP(H1, H2, ap(c16, ap(s, X)), ap(c2, rm)), u)
      +eh = U.fst({H1 == H2 : List<&2, U32>}, {ap(c16, ap(s, X)) == ap(c2, rm) : List<&2, U32>}, hw)
      +eW = U.snd({H1 == H2 : List<&2, U32>}, {ap(c16, ap(s, X)) == ap(c2, rm) : List<&2, U32>}, hw)
      +hl = H.c16.len(G.flag(flg, 1n), H1, H1, c16, c2, h16, M.bt2(flg, f2, H1, H2, c2, ef, eh, h162))
      +er = U.snd({c16 == c2 : List<&2, U32>}, {ap(s, X) == rm : List<&2, U32>}, H.cancel.l(c16, c2, ap(s, X), rm, hl, eW))
      +pu = U5.inflate.u(P, eP, ap(s, X), o2, X, oa, am, infX, M.tr.inf(ap(s, X), rm, Equal.sym(List<&2, U32>, ap(s, X), rm, er), oa, am, infm))
      (Equal.trans(List<&2, U32>, X, am, TR(G.crc32(oa), U32.from_nat(L(oa)), ra), M.pr.s(o2, X, oa, am, pu), htm), M.pr.f(o2, X, oa, am, pu))

def check.core(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +body: List<&2, U32>, +o2: List<&2, U32>, +tail: List<&2, U32>, +X: List<&2, U32>,
    +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +mt: List<&2, U32>, +hm: {L(mt) == 4n : Nat}, +xfl: U32, +os: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hn: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hc: {G.zstr_ok(flg, 4n, cm) == True{} : Bool},
    +c16: List<&2, U32>, +h16: {G.hcrc_ok(flg, H.hdr(flg, mt, xfl, os, ex, nm, cm), c16) == True{} : Bool}, +rg: List<&2, U32>, +hbg: {ap(body, TR(G.crc32(o2), U32.from_nat(L(o2)), tail)) == ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), ap(c16, rg)) : List<&2, U32>},
    +ag: List<&2, U32>, +infg: Sp.Inflate<rg, o2, ag>, +htg: {ag == TR(G.crc32(o2), U32.from_nat(L(o2)), tail) : List<&2, U32>},
    +oa: List<&2, U32>, +ra: List<&2, U32>, +m: G.Member<ap(body, X), oa, ra>) -> Sigma<&2, &2, {X == TR(G.crc32(oa), U32.from_nat(L(oa)), ra) : List<&2, U32>}, _ => {o2 == oa : List<&2, U32>}>:
  match infg:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +XG = TR(G.crc32(o2), U32.from_nat(L(o2)), tail)
      +H1 = H.hdr(flg, mt, xfl, os, ex, nm, cm)
      +s = List.take(&2, U32, rg, n)
      +ers = Equal.trans(List<&2, U32>, rg, ap(s, List.drop(&2, U32, rg, n)), ap(s, ag), Equal.sym(List<&2, U32>, ap(s, List.drop(&2, U32, rg, n)), rg, U5.td(rg, n)), Equal.cong(List<&2, U32>, List<&2, U32>, w => ap(s, w), List.drop(&2, U32, rg, n), ag, Equal.sym(List<&2, U32>, ag, List.drop(&2, U32, rg, n), ht)))
      +infs = M.tr.inf(ap(s, ag), rg, ers, o2, ag, Sp.Inflate{n, hb, pad, bl, hp, ht})
      +e1 = Equal.trans(List<&2, U32>, ap(body, XG), ap(H1, ap(c16, rg)), ap(ap(H1, ap(c16, s)), XG), hbg,
        Equal.trans(List<&2, U32>, ap(H1, ap(c16, rg)), ap(H1, ap(c16, ap(s, XG))), ap(ap(H1, ap(c16, s)), XG),
          Equal.cong(List<&2, U32>, List<&2, U32>, w => ap(H1, ap(c16, w)), rg, ap(s, XG), Equal.trans(List<&2, U32>, rg, ap(s, ag), ap(s, XG), ers, Equal.cong(List<&2, U32>, List<&2, U32>, w => ap(s, w), ag, XG, htg))),
          assoc3(H1, c16, s, XG)))
      +eb = U.fst({body == ap(H1, ap(c16, s)) : List<&2, U32>}, {XG == XG : List<&2, U32>}, U.cancel.r(U32, body, XG, ap(H1, ap(c16, s)), XG, {==}, e1))
      +infX = U5.inflate.tail(s, ag, X, o2, infs)
      check.mem(P, eP, body, o2, X, flg, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, c16, h16, s, eb, infX, oa, ra, m)

def check.ok(+o2: List<&2, U32>, +oa: List<&2, U32>, +crc: U32, +isize: U32, +tail: List<&2, U32>, +ra: List<&2, U32>, +eX: {TR(crc, isize, tail) == TR(G.crc32(oa), U32.from_nat(L(oa)), ra) : List<&2, U32>}, +eo: {o2 == oa : List<&2, U32>}) -> {CK(crc, isize, o2) == True{} : Bool}:
  +c1 = H.cancel.l(G.le32(crc), G.le32(G.crc32(oa)), ap(G.le32(isize), tail), ap(G.le32(U32.from_nat(L(oa))), ra), {==}, eX)
  +ec = le32.inj(crc, G.crc32(oa), U.fst({G.le32(crc) == G.le32(G.crc32(oa)) : List<&2, U32>}, {ap(G.le32(isize), tail) == ap(G.le32(U32.from_nat(L(oa))), ra) : List<&2, U32>}, c1))
  +c2 = H.cancel.l(G.le32(isize), G.le32(U32.from_nat(L(oa))), tail, ra, {==}, U.snd({G.le32(crc) == G.le32(G.crc32(oa)) : List<&2, U32>}, {ap(G.le32(isize), tail) == ap(G.le32(U32.from_nat(L(oa))), ra) : List<&2, U32>}, c1))
  +es = le32.inj(isize, U32.from_nat(L(oa)), U.fst({G.le32(isize) == G.le32(U32.from_nat(L(oa))) : List<&2, U32>}, {tail == ra : List<&2, U32>}, c2))
  +g0 = Arr.BP.and.mk(U32.is_eq(G.crc32(oa), G.crc32(oa)), U32.is_eq(U32.from_nat(L(oa)), U32.from_nat(L(oa))), Nt.ueqr(G.crc32(oa)), Nt.ueqr(U32.from_nat(L(oa))))
  +q1 = Equal.cong(List<&2, U32>, Bool, w => CK(crc, isize, w), o2, oa, eo)
  +q2 = Equal.cong(U32, Bool, w => CK(w, isize, oa), crc, G.crc32(oa), ec)
  +q3 = Equal.cong(U32, Bool, w => CK(G.crc32(oa), w, oa), isize, U32.from_nat(L(oa)), es)
  Equal.trans(Bool, CK(crc, isize, o2), CK(crc, isize, oa), True{}, q1, Equal.trans(Bool, CK(crc, isize, oa), CK(G.crc32(oa), isize, oa), True{}, q2, Equal.trans(Bool, CK(G.crc32(oa), isize, oa), CK(G.crc32(oa), U32.from_nat(L(oa)), oa), True{}, q3, g0)))

def badcheck(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +body: List<&2, U32>, +o2: List<&2, U32>, +tail: List<&2, U32>, +zg: List<&2, U32>, +ez: {zg == ap(body, TR(G.crc32(o2), U32.from_nat(L(o2)), tail)) : List<&2, U32>}, +good: G.Member<zg, o2, tail>,
    +crc: U32, +isize: U32, +bad: {CK(crc, isize, o2) == False{} : Bool}, +oa: List<&2, U32>, +ra: List<&2, U32>, +m: G.Member<ap(body, TR(crc, isize, tail)), oa, ra>) -> Empty:
  match good:
    case G.Member{+flg, +hf, +mt, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm, +hc, +hby, +c16, +h16, +rg, +hbg, +ag, +infg, +htg}:
      +r = check.core(P, eP, body, o2, tail, TR(crc, isize, tail), flg, hf, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, c16, h16, rg, Equal.trans(List<&2, U32>, ap(body, TR(G.crc32(o2), U32.from_nat(L(o2)), tail)), zg, ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), ap(c16, rg)), Equal.sym(List<&2, U32>, zg, ap(body, TR(G.crc32(o2), U32.from_nat(L(o2)), tail)), ez), hbg), ag, infg, htg, oa, ra, m)
      +ok = check.ok(o2, oa, crc, isize, tail, ra, U.fst({TR(crc, isize, tail) == TR(G.crc32(oa), U32.from_nat(L(oa)), ra) : List<&2, U32>}, {o2 == oa : List<&2, U32>}, r), U.snd({TR(crc, isize, tail) == TR(G.crc32(oa), U32.from_nat(L(oa)), ra) : List<&2, U32>}, {o2 == oa : List<&2, U32>}, r))
      Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, CK(crc, isize, o2), True{}, Equal.sym(Bool, CK(crc, isize, o2), False{}, bad), ok))

def badcheck.mg(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +rest: List<&2, U32>, +body: List<&2, U32>, +o2: List<&2, U32>, +tail: List<&2, U32>, +zg: List<&2, U32>, +ez: {zg == ap(body, TR(G.crc32(o2), U32.from_nat(L(o2)), tail)) : List<&2, U32>}, +good: G.Member<zg, o2, tail>,
    +crc: U32, +isize: U32, +hr: {rest == ap(body, TR(crc, isize, tail)) : List<&2, U32>}, +bad: {CK(crc, isize, o2) == False{} : Bool}, +mgt: MG<rest>) -> Empty:
  match mgt:
    case MNil{+e}:
      +n = Equal.trans(Nat, 0n, L(rest), Nat.add(L(body), L(TR(crc, isize, tail))), Equal.cong(List<&2, U32>, Nat, w => L(w), [], rest, Equal.sym(List<&2, U32>, rest, [], e)),
        Equal.trans(Nat, L(rest), L(ap(body, TR(crc, isize, tail))), Nat.add(L(body), L(TR(crc, isize, tail))), Equal.cong(List<&2, U32>, Nat, w => L(w), rest, ap(body, TR(crc, isize, tail)), hr), U.len.app(U32, body, TR(crc, isize, tail))))
      Nt.clash0(Empty, Nat.add(L(body), Nat.add(3n, L(ap(G.le32(isize), tail)))), Equal.trans(Nat, 0n, Nat.add(L(body), L(TR(crc, isize, tail))), 1n+Nat.add(L(body), Nat.add(3n, L(ap(G.le32(isize), tail)))), n,
        Equal.trans(Nat, Nat.add(L(body), L(TR(crc, isize, tail))), Nat.add(L(body), 1n+Nat.add(3n, L(ap(G.le32(isize), tail)))), 1n+Nat.add(L(body), Nat.add(3n, L(ap(G.le32(isize), tail)))),
          Equal.cong(Nat, Nat, w => Nat.add(L(body), w), L(TR(crc, isize, tail)), 1n+Nat.add(3n, L(ap(G.le32(isize), tail))), U.len.app(U32, G.le32(crc), ap(G.le32(isize), tail))),
          Arr.C4.Nat.add_succ(L(body), Nat.add(3n, L(ap(G.le32(isize), tail)))))))
    case MGz{+o, +g}:
      match g:
        case G.One{+m}:
          badcheck(P, eP, body, o2, tail, zg, ez, good, crc, isize, bad, o, [], tr.mem2(ap(body, TR(crc, isize, tail)), rest, hr, o, [], m))
        case G.Many{+o1, +r1, +m, +o3, +k, +ho}:
          badcheck(P, eP, body, o2, tail, zg, ez, good, crc, isize, bad, o1, r1, tr.mem2(ap(body, TR(crc, isize, tail)), rest, hr, o1, r1, m))
