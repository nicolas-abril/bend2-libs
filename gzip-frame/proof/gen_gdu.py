#!/usr/bin/env python3
# Generates gdu.bend: law source_rejected's top (SR), as gdt's SC with the
# run mode G.Damaged names (KNo, KDm, KBad, KHc).
import os
D=os.path.dirname(os.path.abspath(__file__)) if '__file__' in dir() else '.'
D=os.path.dirname(os.path.abspath(__file__))
L="List<&2, U32>"
IB=lambda x: "Sp.is_bytes("+x+")"
def BT(a,b,e,h): return "Equal.trans(Bool, "+IB(a)+", "+IB(b)+", True{}, Equal.cong("+L+", Bool, l => Sp.is_bytes(l), "+a+", "+b+", "+e+"), "+h+")"
YGL="List.append(&2, U32, body, List.append(&2, U32, G.le32(G.crc32(o2)), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, o2))), tail)))"
T8="Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o)))"
MXP="Gn.MX{+flg, +m0, +m1, +m2, +m3, +xfl, +osb, +ex, +nm, +cm, +c16, +rest, +hY, +hfb, +hbx, +hbn, +hbc, +hx, +hnm, +hcm, +h16, +n0, +pad, +hpd, +fs, +ps, +hz0, +hps, +hwf, +hne, +hsem, +hob, +htl, +hbm, +hb16, +hf32}"
HL="Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))"
AEX="Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, d)))))"
SRP=("+z: "+L+", +out: "+L+", v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, "
     "+ss: "+L+", +big: {Dr.all_ge(ss, 32768) == True{} : Bool}, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +P: Nat, +hp: {Arr.AR.P2(20n) == P : Nat}, +fuel: Nat, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}")
def top(K,ch): return "Gt.TOPG("+K+", fuel, z, out, "+ch+", hbo, hqo, ss, d, cin, din, "+AEX+", {==}, inp, U64.up(64n, 1n), {==}, hz, ho, big, P, hp, hf)"
KHCB="\n# BadHcrc's facts as gs4's HB (MTIME four bytes)\ndef HBC.i(+z: List<&2, U32>, +out: List<&2, U32>, +t: List<&2, U32>, +k: G.Members<z, out, t>, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}, +isb: {Sp.is_bytes(z) == True{} : Bool}) -> R4.HB<z, out>:\n  +hbt = MTB(z, out, t, isb, k)\n  +hT = Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}})), Sp.is_bytes(t), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), t, Equal.sym(List<&2, U32>, t, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), ht)), hbt)\n  +hC = Gh4.IAR(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}, hT)\n  +hb0 = Arr.BP.and.l(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC)\n  +hb1 = Arr.BP.and.l(U32.is_lt(c1, 256), Sp.is_bytes(rest), Arr.BP.and.r(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC))\n  +hX = Gh4.IAR([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, cm)), hby)\n  +hNC = Gh4.IAR(ex, List.append(&2, U32, nm, cm), hX)\n  +hbm = Arr.BP.and.r(U32.is_lt(flg, 256), Sp.is_bytes([m0, m1, m2, m3, xfl, osb]), Gh4.IAL([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, cm)), hby))\n  +eT = Equal.trans(List<&2, U32>, t, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), ht, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1], rest))\n  R4.HB{t, k, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, hbm, Gh4.IAL(ex, List.append(&2, U32, nm, cm), hX), Gh4.IAL(nm, cm, hNC), Gh4.IAR(nm, cm, hNC), hx, hnm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, eT}\n\ndef HBC(+z: List<&2, U32>, +out: List<&2, U32>, +t: List<&2, U32>, +k: G.Members<z, out, t>, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +mtime: List<&2, U32>, +hm: {List.length(&2, U32, mtime) == 4n : Nat}, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, mtime, xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, G.header(flg, mtime, xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, mtime, xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}, +isb: {Sp.is_bytes(z) == True{} : Bool}) -> R4.HB<z, out>:\n  match mtime:\n    case Nil{}:\n      Nt.clash.ft(R4.HB<z, out>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, []), 4n, hm))\n    case Con{+m0, +t1}:\n      match t1:\n        case Nil{}:\n          Nt.clash.ft(R4.HB<z, out>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0]), 4n, hm))\n        case Con{+m1, +t2}:\n          match t2:\n            case Nil{}:\n              Nt.clash.ft(R4.HB<z, out>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0, m1]), 4n, hm))\n            case Con{+m2, +t3}:\n              match t3:\n                case Nil{}:\n                  Nt.clash.ft(R4.HB<z, out>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0, m1, m2]), 4n, hm))\n                case Con{+m3, +t4}:\n                  match t4:\n                    case Nil{}:\n                      HBC.i(z, out, t, k, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, isb)\n                    case Con{+x4, +t5}:\n                      Nt.clash.ft(R4.HB<z, out>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, Con{m0, Con{m1, Con{m2, Con{m3, Con{x4, t5}}}}}), 4n, hm))\n"
KHCS='    case G.BadHcrc{+t, +k, +flg, +hfl, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:\n      +hbo = DOB(z, out, G.BadHcrc{t, k, flg, hfl, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht})\n      +hqo = Gy.DRAT(z, out, S.p2(15n), {==}, G.BadHcrc{t, k, flg, hfl, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht})\n'
KHCD='    case G.BadHcrc{+t, k, +flg, +hf, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:\n      MOB(z, out, t, k)\n'
src=f'''# Law source_rejected's top: as gdt's SC, with the run mode (gs4's Km)
# G.Damaged names: NoBytes KNo, Stray and BadHeader KDm, BadCheck
# KBad{{|tail|, crc, isize}}, BadHcrc KHc (HBC); gd1's fin is then Dr.bad.
# Generated by gen_gdu.py.
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/cs12.bend as C12
import ../../u64/u64.bend as U64
import ./gsj.bend as Gj
import ./gsn.bend as Gn
import ./gsv.bend as Gv
import ./gch4.bend as Gh4
import ./gzw9.bend as W9
import ./gzwd.bend as Gw
import ./gs4.bend as R4
import ./gzwf.bend as Wf
import ./gdy.bend as Gy
import ./gdt.bend as Gt
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# a drop of bytes is bytes
def DRB(+Y: {L}, +k: Nat, +hy: {{Sp.is_bytes(Y) == True{{}} : Bool}}) -> {{Sp.is_bytes(List.drop(&2, U32, Y, k)) == True{{}} : Bool}}:
  Gv.IBR(List.take(&2, U32, Y, k), List.drop(&2, U32, Y, k), {BT("BL.app(List.take(&2, U32, Y, k), List.drop(&2, U32, Y, k))","Y","Gh4.TD(Y, k)","hy")})

# a member's tail is bytes when its bytes are
def MRB(+Y: {L}, +o: {L}, +tl: {L}, +Q: Nat, mx: Gn.MX<Y, o, tl, Q>, +hy: {{Sp.is_bytes(Y) == True{{}} : Bool}}) -> {{Sp.is_bytes(tl) == True{{}} : Bool}}:
  match mx:
    case {MXP}:
      +b2 = {BT("rest","List.drop(&2, U32, Y, "+HL+")","Equal.sym("+L+", List.drop(&2, U32, Y, "+HL+"), rest, Gn.DRS(Y, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY))","DRB(Y, "+HL+", hy)")}
      +b4 = {BT("BL.app("+T8+", tl)","List.drop(&2, U32, rest, n0)","Equal.sym("+L+", List.drop(&2, U32, rest, n0), BL.app("+T8+", tl), htl)","DRB(rest, n0, b2)")}
      Gv.IBR({T8}, tl, b4)

# members' output is bytes
def MOB.f(f: Nat, +Y: {L}, +o: {L}, +t: {L}, +hf: {{Nat.is_lt(Pk.lenn(Y), f) == True{{}} : Bool}}, v: G.Members<Y, o, t>) -> {{Sp.is_bytes(o) == True{{}} : Bool}}:
  match f:
    case 0n:
      Nt.lt0.no({{Sp.is_bytes(o) == True{{}} : Bool}}, Pk.lenn(Y), hf)
    case 1n+(+g):
      match v:
        case G.Nomore{{+hb, +ho}}:
          Equal.cong({L}, Bool, l => Sp.is_bytes(l), o, [], ho)
        case G.More{{+o1, +rest, +m, +o2, k, +ho}}:
          {BT("o","List.append(&2, U32, o1, o2)","ho","C12.isb.app(o1, o2, Gw.MB(Y, o1, rest, m), MOB.f(g, rest, o2, t, Nt.lt.le2(Pk.lenn(rest), Pk.lenn(Y), g, W9.MSZ(Y, o1, rest, m), hf), k))")}

def MOB(+Y: {L}, +o: {L}, +t: {L}, v: G.Members<Y, o, t>) -> {{Sp.is_bytes(o) == True{{}} : Bool}}:
  MOB.f(1n+Pk.lenn(Y), Y, o, t, Nt.le.refl(Pk.lenn(Y)), v)

# members' tail is bytes when their bytes are
def MTB.f(f: Nat, +Y: {L}, +o: {L}, +t: {L}, +hf: {{Nat.is_lt(Pk.lenn(Y), f) == True{{}} : Bool}}, +hy: {{Sp.is_bytes(Y) == True{{}} : Bool}}, v: G.Members<Y, o, t>) -> {{Sp.is_bytes(t) == True{{}} : Bool}}:
  match f:
    case 0n:
      Nt.lt0.no({{Sp.is_bytes(t) == True{{}} : Bool}}, Pk.lenn(Y), hf)
    case 1n+(+g):
      match v:
        case G.Nomore{{+hb, +ho}}:
          {BT("t","Y","Equal.sym("+L+", Y, t, hb)","hy")}
        case G.More{{+o1, +rest, +m, +o2, k, +ho}}:
          MTB.f(g, rest, o2, t, Nt.lt.le2(Pk.lenn(rest), Pk.lenn(Y), g, W9.MSZ(Y, o1, rest, m), hf), MRB(Y, o1, rest, S.p2(15n), Gn.MXT(Y, o1, rest, S.p2(15n), {{==}}, m), hy), k)

def MTB(+Y: {L}, +o: {L}, +t: {L}, +hy: {{Sp.is_bytes(Y) == True{{}} : Bool}}, v: G.Members<Y, o, t>) -> {{Sp.is_bytes(t) == True{{}} : Bool}}:
  MTB.f(1n+Pk.lenn(Y), Y, o, t, Nt.le.refl(Pk.lenn(Y)), hy, v)

# a damaged input's output is bytes
def DOB(+z: {L}, +out: {L}, v: G.Damaged<z, out>) -> {{Sp.is_bytes(out) == True{{}} : Bool}}:
  match v:
    case G.NoBytes{{+hb, +ho}}:
      Equal.cong({L}, Bool, l => Sp.is_bytes(l), out, [], ho)
    case G.Stray{{+t, k, +hne, +hid}}:
      MOB(z, out, t, k)
    case G.BadHeader{{+t, k, +cm, +flg, +rest, +ht, +bad}}:
      MOB(z, out, t, k)
{KHCD}    case G.BadCheck{{+o1, +rest, k, +body, +o2, +tail, good, +crc, +isize, +hr, +bad, +ho}}:
      {BT("out","List.append(&2, U32, o1, o2)","ho","C12.isb.app(o1, o2, MOB(z, o1, rest, k), Gw.MB("+YGL+", o2, tail, good))")}
{KHCB}
# Exported: the law (PROOF.bend's source_rejected)
def SR({SRP})
    -> {{Dr.bad(Dr.run(fuel, z, ss, d, cin, din)) == True{{}} : Bool}}:
  match v:
    case G.NoBytes{{+hb, +ho0}}:
      +hbo = DOB(z, out, G.NoBytes{{hb, ho0}})
      +hqo = Gy.DRAT(z, out, S.p2(15n), {{==}}, G.NoBytes{{hb, ho0}})
      {top("R4.KNo{}","hb")}
    case G.Stray{{+t, +k, +hne, +hid}}:
      +hbo = DOB(z, out, G.Stray{{t, k, hne, hid}})
      +hqo = Gy.DRAT(z, out, S.p2(15n), {{==}}, G.Stray{{t, k, hne, hid}})
      {top("R4.KDm{}","R4.SY{t, k, hne, Wf.IDH(t, hid), MTB(z, out, t, isb, k)}")}
    case G.BadHeader{{+t, +k, +cm, +flg, +rest, +ht, +bad}}:
      +hbo = DOB(z, out, G.BadHeader{{t, k, cm, flg, rest, ht, bad}})
      +hqo = Gy.DRAT(z, out, S.p2(15n), {{==}}, G.BadHeader{{t, k, cm, flg, rest, ht, bad}})
      +hne = Equal.cong({L}, Bool, l => List.is_empty(&2, U32, l), t, List.append(&2, U32, [31, 139, cm, flg], rest), ht)
      {top("R4.KDm{}","R4.SY{t, k, hne, Wf.BHH(t, cm, flg, rest, ht, bad), MTB(z, out, t, isb, k)}")}
{KHCS}      {top("R4.KHc{}","HBC(z, out, t, k, flg, hfl, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, isb)")}
    case G.BadCheck{{+o1, +rest, +k, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho0}}:
      +hbo = DOB(z, out, G.BadCheck{{o1, rest, k, body, o2, tail, good, crc, isize, hr, bad, ho0}})
      +hqo = Gy.DRAT(z, out, S.p2(15n), {{==}}, G.BadCheck{{o1, rest, k, body, o2, tail, good, crc, isize, hr, bad, ho0}})
      {top("R4.KBad{Pk.lenn(tail), crc, isize}","R4.BC{o1, rest, k, body, o2, tail, good, hr, bad, ho0, {==}}")}
'''
open(os.path.join(D,'gdu.bend'),'w').write(src)
print('ok')
