# What SPEC.bend calls damaged is no gzip file (soundness plan S0, xsd 3):
# each Damaged case, with gu3's lemma per case.
import Base
import ../SPEC.bend as G
import ../../deflate/proof/spec.bend as Sm
import ./gu1.bend as H
import ./gu2.bend as M
import ./gu3.bend as D

def ap(+a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

def hcrc.mg(+t: List<&2, U32>, +flg: U32, +mt: List<&2, U32>, +hm: {List.length(&2, U32, mt) == 4n : Nat}, +xfl: U32, +os: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hn: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hc: {G.zstr_ok(flg, 4n, cm) == True{} : Bool},
    +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +bad: {G.hcrc_ok(flg, H.hdr(flg, mt, xfl, os, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}, +mgt: D.MG<t>) -> Empty:
  match mgt:
    case D.MNil{+e}:
      D.nonempty(Empty, t, 31, Con{139, Con{8, Con{flg, ap(mt, H.Yf(xfl, os, ex, nm, cm, Con{c0, Con{c1, rest}}))}}},
        Equal.trans(List<&2, U32>, t, ap(H.hdr(flg, mt, xfl, os, ex, nm, cm), Con{c0, Con{c1, rest}}), H.H4(31, 139, 8, flg, ap(mt, H.Yf(xfl, os, ex, nm, cm, Con{c0, Con{c1, rest}}))), ht, D.hdr.con(flg, mt, xfl, os, ex, nm, cm, Con{c0, Con{c1, rest}})), e)
    case D.MGz{+o, +g}:
      match g:
        case G.One{+m}:
          D.mem.hc(t, flg, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, hs, c0, c1, bad, rest, ht, o, [], m)
        case G.Many{+o1, +r1, +m, +o2, +k, +ho}:
          D.mem.hc(t, flg, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, hs, c0, c1, bad, rest, ht, o1, r1, m)

def damaged(+P: Nat, +eP: {Sm.p2(15n) == P : Nat}, +z: List<&2, U32>, +out: List<&2, U32>, +v: G.Damaged<z, out>, +o: List<&2, U32>, +g: G.Gzip<z, o>) -> Empty:
  match v:
    case G.NoBytes{+hb, +ho}:
      M.gz.nil(o, M.tr.gz([], z, hb, o, g))
    case G.Stray{+t, +k, +hne, +hid}:
      D.stray(t, hne, hid, D.members.gz(P, eP, z, out, t, k, o, g))
    case G.BadCheck{+o1, +rest, +k, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho}:
      D.badcheck.mg(P, eP, rest, body, o2, tail, ap(body, D.TR(G.crc32(o2), U32.from_nat(List.length(&2, U32, o2)), tail)), {==}, good, crc, isize, hr, bad, D.members.gz(P, eP, z, o1, rest, k, o, g))
    case G.BadHeader{+t, +k, +cm, +flg, +rest, +ht, +bad}:
      D.badhdr(t, cm, flg, rest, ht, bad, D.members.gz(P, eP, z, out, t, k, o, g))
    case G.BadHcrc{+t, +k, +flg, +hf, +mt, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm, +hc, +hby, +hs, +c0, +c1, +bad, +rest, +ht}:
      hcrc.mg(t, flg, mt, hm, xfl, os, ex, hx, nm, hn, cm, hc, hs, c0, c1, bad, rest, ht, D.members.gz(P, eP, z, out, t, k, o, g))

def no.member(+z: List<&2, U32>, none: @+o: List<&2, U32> -> @+t: List<&2, U32> -> @+m: G.Member<z, o, t> -> Empty, +o: List<&2, U32>, +g: G.Gzip<z, o>) -> Empty:
  match g:
    case G.One{+m}:
      none(o, [], m)
    case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
      none(o1, rest, m)
