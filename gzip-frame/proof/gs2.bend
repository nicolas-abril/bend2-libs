# A header cut by the window's end, into the scanner (laws source_complete /
# source_rejected; gralha-deflate's PROOF-PLAN.md, "Streaming"). At AHdr /
# AFirst before the input's end, a Member's header (gsn's MX parts) from
# window byte P, its first 4 bytes in the window: when the header runs past
# the window (gsl's HL.c) or the 1024 bytes after it do (HL.w), st_hdr
# starts the scanner (gsu's HSE): the reader at P, AScan{flg, HFix{10}}.
# The scanner's state there: X = gsn's HDB (gsi's HDI.g / .h / .b), and
# z from I + P is HDB ++ rest (HYR).
import Base
import ./gzw7.bend as Z7
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsl.bend as Gl
import ./gsn.bend as Gn
import ./gsu.bend as Gu
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words

# Exported: a Member's bytes are its header (HDB) then rest
def HYR(+Y: List<&2, U32>, +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +hY: {Y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}) -> {Y == BL.app(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), rest) : List<&2, U32>}:
  +H = Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16)
  +e4 = Lk.app.assoc(cm, c16, rest)
  +e3 = Equal.trans(List<&2, U32>, BL.app(BL.app(nm, BL.app(cm, c16)), rest), BL.app(nm, BL.app(BL.app(cm, c16), rest)), BL.app(nm, BL.app(cm, BL.app(c16, rest))), Lk.app.assoc(nm, BL.app(cm, c16), rest), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(nm, l), BL.app(BL.app(cm, c16), rest), BL.app(cm, BL.app(c16, rest)), e4))
  +e2 = Equal.trans(List<&2, U32>, BL.app(BL.app(ex, BL.app(nm, BL.app(cm, c16))), rest), BL.app(ex, BL.app(BL.app(nm, BL.app(cm, c16)), rest)), BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest)))), Lk.app.assoc(ex, BL.app(nm, BL.app(cm, c16)), rest), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(ex, l), BL.app(BL.app(nm, BL.app(cm, c16)), rest), BL.app(nm, BL.app(cm, BL.app(c16, rest))), e3))
  +e1 = Equal.trans(List<&2, U32>, BL.app(H, rest), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(BL.app(ex, BL.app(nm, BL.app(cm, c16))), rest)), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), Lk.app.assoc([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, c16))), rest), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], l), BL.app(BL.app(ex, BL.app(nm, BL.app(cm, c16))), rest), BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest)))), e2))
  +eY = Equal.trans(List<&2, U32>, Y, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), BL.app(H, rest), hY, Equal.sym(List<&2, U32>, BL.app(H, rest), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), e1))
  eY

# Exported: the header runs past the window (hK: N + 2^17 < 2^32; the
# header's end Qt may be past 2^32)
def HSC.c(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +Qt: Nat, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hQ: {Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(Gj.WP(z, I, P), [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) == Qt : Nat}, +hfb: {U32.is_lt(flg, 32) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +h16: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, -at: Rr.At, -ok: Rr.Rs, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool}, +hcut: {Nat.is_lt(N, Qt) == True{} : Bool})
    -> {Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), total, False{}, at, ok) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, False{}, Rr.RGo{}} : Rr.Rd}:
  Equal.trans(Rr.Rd, Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), total, False{}, at, ok), Rr.hd_scan(Words.byte_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 3 : U32)), out, p, pos, n, total, False{}), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, False{}, Rr.RGo{}}, Gl.HL.c(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, Qt, hK, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, hQ, hfb, hbx, hbn, hbc, hx, hnm, hcm, hby, h16, out, pos, total, at, ok, h4, hcut), Gu.HSE(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, BL.app([m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), hY, Z7.LT256(flg, hfb), out, pos, total, False{}, h4))

# Exported: the header in the window, the 1024 bytes after it not
def HSC.w(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +Qt: Nat, +hU: {Nat.is_lt(Nat.add(Qt, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hQ: {Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(Gj.WP(z, I, P), [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) == Qt : Nat}, +hfb: {U32.is_lt(flg, 32) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +h16: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, -at: Rr.At, -ok: Rr.Rs, +gQ: {Nat.is_lt(N, Qt) == False{} : Bool}, +hf: {Nat.is_lt(N, Nat.add(Qt, 1024n)) == True{} : Bool}, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool})
    -> {Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), total, False{}, at, ok) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, False{}, Rr.RGo{}} : Rr.Rd}:
  Equal.trans(Rr.Rd, Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), total, False{}, at, ok), Rr.hd_scan(Words.byte_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 3 : U32)), out, p, pos, n, total, False{}), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, False{}, Rr.RGo{}}, Gl.HL.w(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, Qt, hU, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, hQ, hfb, hbx, hbn, hbc, hx, hnm, hcm, hby, h16, out, pos, total, at, ok, gQ, hf), Gu.HSE(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, BL.app([m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), hY, Z7.LT256(flg, hfb), out, pos, total, False{}, h4))
