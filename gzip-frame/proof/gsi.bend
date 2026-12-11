# The header scanner's start (laws source_complete / source_rejected;
# gralha-deflate's PROOF-PLAN.md, "Streaming"): a member's whole header
# (gsn's HDB, from its MX facts) is what the scanner reads from its first
# phase HFix{10}: the scan goes on through it (HDI.g) and ends in HEnd
# (HDI.h), from gss's HDR through gsv's HKG; and its bytes are bytes
# (HDI.b), as gsq's steps ask.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch4.bend as Gh4
import ./gss.bend as Gs
import ./gsv.bend as Gv
import ./gsn.bend as Gn
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/lists.bend as BL

# gss's header (List.append, with R = []) is gsn's HDB
def LAP(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>) -> {List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, List.append(&2, U32, cm, List.append(&2, U32, c16, []))))) == Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16) : List<&2, U32>}:
  +A1 = List.append(&2, U32, c16, [])
  +A2 = List.append(&2, U32, cm, A1)
  +A3 = List.append(&2, U32, nm, A2)
  +A4 = List.append(&2, U32, ex, A3)
  +a1 = Equal.trans(List<&2, U32>, A1, BL.app(c16, []), c16, Gh4.LA(c16, []), Lk.app.nil(c16))
  +a2 = Equal.trans(List<&2, U32>, A2, List.append(&2, U32, cm, c16), BL.app(cm, c16), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, cm, l), A1, c16, a1), Gh4.LA(cm, c16))
  +a3 = Equal.trans(List<&2, U32>, A3, List.append(&2, U32, nm, BL.app(cm, c16)), BL.app(nm, BL.app(cm, c16)), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, nm, l), A2, BL.app(cm, c16), a2), Gh4.LA(nm, BL.app(cm, c16)))
  +a4 = Equal.trans(List<&2, U32>, A4, List.append(&2, U32, ex, BL.app(nm, BL.app(cm, c16))), BL.app(ex, BL.app(nm, BL.app(cm, c16))), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, ex, l), A3, BL.app(nm, BL.app(cm, c16)), a3), Gh4.LA(ex, BL.app(nm, BL.app(cm, c16))))
  Equal.trans(List<&2, U32>, List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], A4), List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, c16)))), Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], l), A4, BL.app(ex, BL.app(nm, BL.app(cm, c16))), a4),
    Gh4.LA([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, c16)))))

# gss's fold over HDB, then nothing: HEnd, nothing left
def HK(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +h16: {G.hcrc_ok(flg, hdr, c16) == True{} : Bool})
    -> {Gs.hk(BL.app(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), []), flg, Rr.HFix{10}, True{}) == (Rr.HEnd{}, []) : Rr.Hp & List<&2, U32>}:
  +H = Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16)
  +C = List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, List.append(&2, U32, cm, List.append(&2, U32, c16, [])))))
  +e = Equal.trans(List<&2, U32>, BL.app(H, []), H, C, Lk.app.nil(H), Equal.sym(List<&2, U32>, C, H, LAP(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16)))
  Equal.trans(Rr.Hp & List<&2, U32>, Gs.hk(BL.app(H, []), flg, Rr.HFix{10}, True{}), Gs.hk(C, flg, Rr.HFix{10}, True{}), (Rr.HEnd{}, []),
    Equal.cong(List<&2, U32>, Rr.Hp & List<&2, U32>, l => Gs.hk(l, flg, Rr.HFix{10}, True{}), BL.app(H, []), C, e),
    Gs.HDR(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, hdr, c16, [], hx, hnm, hcm, h16))

# Exported: the scan from HFix{10} goes on through a member's header ...
def HDI.g(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +h16: {G.hcrc_ok(flg, hdr, c16) == True{} : Bool})
    -> {Gv.gor(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), flg, Rr.HFix{10}, Rr.hs_open(Rr.HFix{10})) == True{} : Bool}:
  Gv.HKG.g(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), [], flg, Rr.HFix{10}, True{}, HK(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, hdr, c16, hx, hnm, hcm, h16))

# Exported: ... and ends in HEnd after it
def HDI.h(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +hdr: List<&2, U32>, +c16: List<&2, U32>,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +h16: {G.hcrc_ok(flg, hdr, c16) == True{} : Bool})
    -> {Gv.hkh(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), flg, Rr.HFix{10}) == Rr.HEnd{} : Rr.Hp}:
  Gv.HKG.h(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), [], flg, Rr.HFix{10}, True{}, HK(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, hdr, c16, hx, hnm, hcm, h16))

# is_bytes over an append
def IBA(a: List<&2, U32>, +b: List<&2, U32>, +ha: {Sp.is_bytes(a) == True{} : Bool}, +hb: {Sp.is_bytes(b) == True{} : Bool}) -> {Sp.is_bytes(BL.app(a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      +hx = Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(t), ha)
      +ht = Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(t), ha)
      Equal.trans(Bool, Bool.and(U32.is_lt(x, 256), Sp.is_bytes(BL.app(t, b))), Bool.and(True{}, Sp.is_bytes(BL.app(t, b))), True{},
        Equal.cong(Bool, Bool, v => Bool.and(v, Sp.is_bytes(BL.app(t, b))), U32.is_lt(x, 256), True{}, hx), IBA(t, b, ht, hb))

# Exported: the header's bytes are bytes
def HDI.b(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>,
    +hfb: {U32.is_lt(flg, 256) == True{} : Bool}, +hbm: {Sp.is_bytes([m0, m1, m2, m3, xfl, osb]) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, +hb16: {Sp.is_bytes(c16) == True{} : Bool})
    -> {Sp.is_bytes(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16)) == True{} : Bool}:
  +h10 = Equal.trans(Bool, Bool.and(U32.is_lt(flg, 256), Sp.is_bytes([m0, m1, m2, m3, xfl, osb])), Bool.and(True{}, Sp.is_bytes([m0, m1, m2, m3, xfl, osb])), True{},
    Equal.cong(Bool, Bool, v => Bool.and(v, Sp.is_bytes([m0, m1, m2, m3, xfl, osb])), U32.is_lt(flg, 256), True{}, hfb), hbm)
  IBA([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, c16))), h10,
    IBA(ex, BL.app(nm, BL.app(cm, c16)), hbx, IBA(nm, BL.app(cm, c16), hbn, IBA(cm, c16, hbc, hb16))))

# The bad CRC16 (law source_rejected's BadHcrc): HDI.g / HDI.h for a header
# whose CRC16 is two bytes c0 c1, FHCRC set (gss's HDRB)
def HKB(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c0: U32, +c1: U32,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool})
    -> {Gs.hk(BL.app(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1]), []), flg, Rr.HFix{10}, True{}) == (Rr.HEnd{}, []) : Rr.Hp & List<&2, U32>}:
  +H = Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1])
  +C = List.append(&2, U32, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], List.append(&2, U32, ex, List.append(&2, U32, nm, List.append(&2, U32, cm, List.append(&2, U32, [c0, c1], [])))))
  +e = Equal.trans(List<&2, U32>, BL.app(H, []), H, C, Lk.app.nil(H), Equal.sym(List<&2, U32>, C, H, LAP(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1])))
  Equal.trans(Rr.Hp & List<&2, U32>, Gs.hk(BL.app(H, []), flg, Rr.HFix{10}, True{}), Gs.hk(C, flg, Rr.HFix{10}, True{}), (Rr.HEnd{}, []),
    Equal.cong(List<&2, U32>, Rr.Hp & List<&2, U32>, l => Gs.hk(l, flg, Rr.HFix{10}, True{}), BL.app(H, []), C, e),
    Gs.HDRB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, [], hx, hnm, hcm, hs))

# Exported
def HDI.gb(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c0: U32, +c1: U32,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool})
    -> {Gv.gor(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1]), flg, Rr.HFix{10}, Rr.hs_open(Rr.HFix{10})) == True{} : Bool}:
  Gv.HKG.g(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1]), [], flg, Rr.HFix{10}, True{}, HKB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, hx, hnm, hcm, hs))

# Exported
def HDI.hb(+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c0: U32, +c1: U32,
    +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool})
    -> {Gv.hkh(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1]), flg, Rr.HFix{10}) == Rr.HEnd{} : Rr.Hp}:
  Gv.HKG.h(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, [c0, c1]), [], flg, Rr.HFix{10}, True{}, HKB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, hx, hnm, hcm, hs))
