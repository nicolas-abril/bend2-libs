# SPEC.bend's BadHcrc (law rejected, gzwk): a member's header as Member
# has it, FHCRC set, its CRC16 c0 c1 not the header's. Its magic passes
# (gzw7 MAG), its header walk ends at q (gch5 GBc, by the CRC16's shape
# alone), and hcrc_at fails there (ghm HMB). So the walk at it is WbadData
# (HBW.m, dm's pass), and decode_verified with it first is GzBadData or dm
# (HBV.m). MTIME, of length 4, is matched to four bytes first. Generated
# by gen_ghb.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gch5.bend as H5
import ./ghm.bend as Hm
import ./gzw7.bend as W7
import ./gzwg.bend as Wg
import ./gzwh.bend as Wh
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# The header
# ----------

# the header's walk ends at q, after the CRC16 (two bytes: GBc by its shape)
def HB.gb(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app(W, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}) -> H2.RS(H2.AZ(d, z), Gzh.gz_body_from(Words.byte_at(H2.AZ(d, z), (w + 3 : U32)), w, n), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1]))):
  +X = List.append(&2, U32, ex, List.append(&2, U32, nm, cm))
  +hX = Gh4.IAR([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], X, hby)
  +hNC = Gh4.IAR(ex, List.append(&2, U32, nm, cm), hX)
  +h2c = Equal.trans(Bool, H2.C2([c0, c1], U32.is_ne(U32.and(flg, 2), 0)), H2.C2([c0, c1], True{}), True{}, Equal.cong(Bool, Bool, b => H2.C2([c0, c1], b), U32.is_ne(U32.and(flg, 2), 0), True{}, Equal.trans(Bool, U32.is_ne(U32.and(flg, 2), 0), G.flag(flg, 1n), True{}, H1.FL1(flg), hs)), {==})
  H5.GBc(w, d, hd, h2, z, hL, n, hn, W, hw, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1], rest, hzR, W7.LT256(flg, hf), Gh4.IAL(ex, List.append(&2, U32, nm, cm), hX), Gh4.IAL(nm, cm, hNC), Gh4.IAR(nm, cm, hNC), hx, hnm, hcm, h2c)

# its CRC16 fails at q
def HB.hh(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app(W, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, +q: U32, +tq: {U32.to_nat(q) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])) : Nat}) -> {Gzh.hcrc_at(H2.AZ(d, z), w, q) == (H2.AZ(d, z), False{}) : Array<U32> & Bool}:
  Hm.HMB(d, hd, h2, z, hL, W, w, hw, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, rest, hzR, q, tq, W7.LT256(flg, hf), hs, hby, hb0, hb1, hbad)

# The walk (dm's pass)
# --------------------

def HBW.g(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app(W, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, -out: Array<U32>, +at: U32, +chk: Bool, g: H2.RS(H2.AZ(d, z), Gzh.gz_body_from(Words.byte_at(H2.AZ(d, z), (w + 3 : U32)), w, n), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])))) -> {Gz.wk_hdr(Gzh.gz_body_at(H2.AZ(d, z), w, n), out, w, at, n, chk) == Gz.WbadData{} : Gz.Wk}:
  match g:
    case (+q, r1):
      match r1:
        case (+eB, +tq):
          Equal.trans(Gz.Wk, Gz.wk_hdr(Gzh.gz_body_at(H2.AZ(d, z), w, n), out, w, at, n, chk), Gz.wk_hdr((H2.AZ(d, z), q), out, w, at, n, chk), Gz.WbadData{},
            Equal.cong(Array<U32> & U32, Gz.Wk, r => Gz.wk_hdr(r, out, w, at, n, chk), Gzh.gz_body_at(H2.AZ(d, z), w, n), (H2.AZ(d, z), q), eB),
            Equal.cong(Array<U32> & Bool, Gz.Wk, r => Gz.wk_hcv(r, out, q, at, n, chk), Gzh.hcrc_at(H2.AZ(d, z), w, q), (H2.AZ(d, z), False{}), HB.hh(d, hd, h2, z, hL, n, hn, W, w, hw, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR, q, tq)))

# the walk at the bad member: its magic passes, then its CRC16 fails
def HBW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app(W, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, -out: Array<U32>, +at: U32, +chk: Bool) -> {Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), w), out, w, at, n, chk) == Gz.WbadData{} : Gz.Wk}:
  Equal.trans(Gz.Wk, Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), w), out, w, at, n, chk), Gz.wk_magic((H2.AZ(d, z), True{}), out, w, at, n, chk), Gz.WbadData{},
    Equal.cong(Array<U32> & Bool, Gz.Wk, r => Gz.wk_magic(r, out, w, at, n, chk), Gzh.magic_at(H2.AZ(d, z), w), (H2.AZ(d, z), True{}), W7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, BL.app([m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), hzR, {==}, hf)),
    HBW.g(d, hd, h2, z, hL, n, hn, W, w, hw, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR, out, at, chk, HB.gb(d, hd, h2, z, hL, n, hn, W, w, hw, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR)))

# decode_verified, the bad member first
# -------------------------------------

def HBV.g(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app([], BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, +isize: U32, g: H2.RS(H2.AZ(d, z), Gzh.gz_body_from(Words.byte_at(H2.AZ(d, z), (0 + 3 : U32)), 0, n), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app([], [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])))) -> {Gz.dv_hdr(Gzh.gz_body_at(H2.AZ(d, z), 0, n), n, isize) == Gz.GzBadData{} : Gz.Gv}:
  match g:
    case (+q, r1):
      match r1:
        case (+eB, +tq):
          Equal.trans(Gz.Gv, Gz.dv_hdr(Gzh.gz_body_at(H2.AZ(d, z), 0, n), n, isize), Gz.dv_hdr((H2.AZ(d, z), q), n, isize), Gz.GzBadData{},
            Equal.cong(Array<U32> & U32, Gz.Gv, r => Gz.dv_hdr(r, n, isize), Gzh.gz_body_at(H2.AZ(d, z), 0, n), (H2.AZ(d, z), q), eB),
            Equal.cong(Array<U32> & Bool, Gz.Gv, r => Gz.dv_hcv(r, q, n, isize), Gzh.hcrc_at(H2.AZ(d, z), 0, q), (H2.AZ(d, z), False{}), HB.hh(d, hd, h2, z, hL, n, hn, [], 0, {==}, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR, q, tq)))

# ISIZE at most 2^30: the header's CRC16 fails; else dm
def HBV.s(b: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app([], BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, +hdmF: {Gz.passed(Gz.dm(H2.AZ(d, z), n)) == False{} : Bool}, +isize: U32) -> {Gz.passed(Gz.dv_sized(b, H2.AZ(d, z), n, isize)) == False{} : Bool}:
  match b:
    case False{}:
      hdmF
    case True{}:
      Equal.cong(Gz.Gv, Bool, g => Gz.passed(g), Gz.dv_sized(True{}, H2.AZ(d, z), n, isize), Gz.GzBadData{}, HBV.g(d, hd, h2, z, hL, n, hn, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR, isize, HB.gb(d, hd, h2, z, hL, n, hn, [], 0, {==}, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR)))

def HBV.r(r: Array<U32> & U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app([], BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, +hdmF: {Gz.passed(Gz.dm(H2.AZ(d, z), n)) == False{} : Bool}, +he: {Wg.rA(r) == H2.AZ(d, z) : Array<U32>}) -> {Gz.passed(Gz.dv_size(r, n)) == False{} : Bool}:
  match r:
    case (a, +isize):
      Equal.trans(Bool, Gz.passed(Gz.dv_sized(U32.is_le(isize, 1073741824), a, n, isize)), Gz.passed(Gz.dv_sized(U32.is_le(isize, 1073741824), H2.AZ(d, z), n, isize)), False{},
        Equal.cong(Array<U32>, Bool, x => Gz.passed(Gz.dv_sized(U32.is_le(isize, 1073741824), x, n, isize)), a, H2.AZ(d, z), he),
        HBV.s(U32.is_le(isize, 1073741824), d, hd, h2, z, hL, n, hn, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR, hdmF, isize))

# decode_verified with the bad member at 0: its magic passes, ISIZE read
# (the array handed back: gzwg), then HBV.s
def HBV(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +hzR: {z == BL.app([], BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))) : List<&2, U32>}, +hdmF: {Gz.passed(Gz.dm(H2.AZ(d, z), n)) == False{} : Bool}) -> {Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}:
  Equal.trans(Bool, Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)), Gz.passed(Gz.dv_magic((H2.AZ(d, z), True{}), n)), False{},
    Equal.cong(Array<U32> & Bool, Bool, r => Gz.passed(Gz.dv_magic(r, n)), Gzh.magic_at(H2.AZ(d, z), 0), (H2.AZ(d, z), True{}), W7.MAG(d, hd, h2, z, hL, [], 0, {==}, 8, flg, BL.app([m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), hzR, {==}, hf)),
    Wh.QG(Array<U32> & U32, Wg.rA, Words.le32_at(H2.AZ(d, z), (n - 4 : U32)), H2.AZ(d, z), r => Gz.passed(Gz.dv_size(r, n)), Wg.Q.le32(H2.AZ(d, z), (n - 4 : U32)), v => hv => HBV.r(v, d, hd, h2, z, hL, n, hn, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, hzR, hdmF, hv)))

# The bad member as SPEC.bend has it
# ----------------------------------

def HBW.i(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +t: List<&2, U32>, +hbt: {Sp.is_bytes(t) == True{} : Bool}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +hz: {z == BL.app(W, t) : List<&2, U32>}, -out: Array<U32>, +at: U32, +chk: Bool) -> {Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), w), out, w, at, n, chk) == Gz.WbadData{} : Gz.Wk}:
  +hT = Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}})), Sp.is_bytes(t), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), t, Equal.sym(List<&2, U32>, t, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), ht)), hbt)
  +hC = Gh4.IAR(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}, hT)
  +hb0 = Arr.BP.and.l(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC)
  +hb1 = Arr.BP.and.l(U32.is_lt(c1, 256), Sp.is_bytes(rest), Arr.BP.and.r(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC))
  +eT = Equal.trans(List<&2, U32>, t, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), ht, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1], rest))
  HBW(d, hd, h2, z, hL, n, hn, W, w, hw, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, Equal.trans(List<&2, U32>, z, BL.app(W, t), BL.app(W, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), t, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), eT)), out, at, chk)

# Exported: the walk at a BadHcrc member (t, after Wt) is WbadData
def HBW.m(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +t: List<&2, U32>, +hbt: {Sp.is_bytes(t) == True{} : Bool}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +mtime: List<&2, U32>, +hm: {List.length(&2, U32, mtime) == 4n : Nat}, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, mtime, xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, G.header(flg, mtime, xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, mtime, xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}, +Wt: List<&2, U32>, +wt: U32, +hwt: {U32.to_nat(wt) == Pk.lenn(Wt) : Nat}, +hz: {z == BL.app(Wt, t) : List<&2, U32>}, -out: Array<U32>, +at: U32, +chk: Bool) -> {Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), out, wt, at, n, chk) == Gz.WbadData{} : Gz.Wk}:
  match mtime:
    case Nil{}:
      Nt.clash.ft({Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), out, wt, at, n, chk) == Gz.WbadData{} : Gz.Wk}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, []), 4n, hm))
    case Con{+m0, +t1}:
      match t1:
        case Nil{}:
          Nt.clash.ft({Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), out, wt, at, n, chk) == Gz.WbadData{} : Gz.Wk}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0]), 4n, hm))
        case Con{+m1, +t2}:
          match t2:
            case Nil{}:
              Nt.clash.ft({Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), out, wt, at, n, chk) == Gz.WbadData{} : Gz.Wk}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0, m1]), 4n, hm))
            case Con{+m2, +t3}:
              match t3:
                case Nil{}:
                  Nt.clash.ft({Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), out, wt, at, n, chk) == Gz.WbadData{} : Gz.Wk}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0, m1, m2]), 4n, hm))
                case Con{+m3, +t4}:
                  match t4:
                    case Nil{}:
                      HBW.i(d, hd, h2, z, hL, n, hn, t, hbt, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, Wt, wt, hwt, hz, out, at, chk)
                    case Con{+x4, +t5}:
                      Nt.clash.ft({Gz.wk_magic(Gzh.magic_at(H2.AZ(d, z), wt), out, wt, at, n, chk) == Gz.WbadData{} : Gz.Wk}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, Con{m0, Con{m1, Con{m2, Con{m3, Con{x4, t5}}}}}), 4n, hm))

def HBV.i(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +hdmF: {Gz.passed(Gz.dm(H2.AZ(d, z), n)) == False{} : Bool}, +t: List<&2, U32>, +hb: {z == t : List<&2, U32>}, +hbt: {Sp.is_bytes(t) == True{} : Bool}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}) -> {Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}:
  +hT = Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}})), Sp.is_bytes(t), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), t, Equal.sym(List<&2, U32>, t, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), ht)), hbt)
  +hC = Gh4.IAR(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}, hT)
  +hb0 = Arr.BP.and.l(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC)
  +hb1 = Arr.BP.and.l(U32.is_lt(c1, 256), Sp.is_bytes(rest), Arr.BP.and.r(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hC))
  +eT = Equal.trans(List<&2, U32>, t, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), ht, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1], rest))
  HBV(d, hd, h2, z, hL, n, hn, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hb0, hb1, hbad, rest, Equal.trans(List<&2, U32>, z, t, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), hb, eT), hdmF)

# Exported: decode_verified fails with a BadHcrc member at 0 (z == t), if
# dm fails
def HBV.m(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +hdmF: {Gz.passed(Gz.dm(H2.AZ(d, z), n)) == False{} : Bool}, +t: List<&2, U32>, +hb: {z == t : List<&2, U32>}, +hbt: {Sp.is_bytes(t) == True{} : Bool}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +mtime: List<&2, U32>, +hm: {List.length(&2, U32, mtime) == 4n : Nat}, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, mtime, xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +hbad: {G.hcrc_ok(flg, G.header(flg, mtime, xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, mtime, xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}) -> {Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}:
  match mtime:
    case Nil{}:
      Nt.clash.ft({Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, []), 4n, hm))
    case Con{+m0, +t1}:
      match t1:
        case Nil{}:
          Nt.clash.ft({Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0]), 4n, hm))
        case Con{+m1, +t2}:
          match t2:
            case Nil{}:
              Nt.clash.ft({Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0, m1]), 4n, hm))
            case Con{+m2, +t3}:
              match t3:
                case Nil{}:
                  Nt.clash.ft({Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, [m0, m1, m2]), 4n, hm))
                case Con{+m3, +t4}:
                  match t4:
                    case Nil{}:
                      HBV.i(d, hd, h2, z, hL, n, hn, hdmF, t, hb, hbt, flg, hf, m0, m1, m2, m3, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht)
                    case Con{+x4, +t5}:
                      Nt.clash.ft({Gz.passed(Gz.decode_verified(H2.AZ(d, z), n)) == False{} : Bool}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), List.length(&2, U32, Con{m0, Con{m1, Con{m2, Con{m3, Con{x4, t5}}}}}), 4n, hm))

# Exported: a BadHcrc member has bytes
def NEH(+t: List<&2, U32>, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +mtime: List<&2, U32>, +hm: {List.length(&2, U32, mtime) == 4n : Nat}, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +nm: List<&2, U32>, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +cm: List<&2, U32>, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, mtime, xfl, osb, ex, nm, cm)) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +c0: U32, +c1: U32, +rest: List<&2, U32>, +ht: {t == List.append(&2, U32, G.header(flg, mtime, xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}) : List<&2, U32>}) -> {Nat.is_lt(0n, Pk.lenn(t)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(t)), Nat.is_lt(0n, Pk.lenn(List.append(&2, U32, G.header(flg, mtime, xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}))), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(0n, Pk.lenn(l)), t, List.append(&2, U32, G.header(flg, mtime, xfl, osb, ex, nm, cm), Con{c0, Con{c1, rest}}), ht), {==})
