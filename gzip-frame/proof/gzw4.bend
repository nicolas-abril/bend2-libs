# Multi-member gzip, part 4: the reader's view of a member's deflate data
# with 8 bytes of room past the file (dts.bend's VS has 16): VS8, generated
# from it by gen_gzw4.py (16 -> 8).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dts.bend as Ds
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/lists.bend as BL

def e8.ge(+L: Nat, +Pn: Nat, +h: {Nat.is_lt(L, Pn) == False{} : Bool}) -> {Nat.is_lt(Nat.add(L, 8n), Pn) == False{} : Bool}:
  +a = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 8n), L), Nat.is_lt(Nat.add(8n, L), L), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, L), Nat.add(L, 8n), Nat.add(8n, L), Arr.C4.Nat.add_comm(L, 8n)), Lk.ge.addl(8n, L, L, Pk.lt.irrefl(L)))
  Lk.ge.trans(Nat.add(L, 8n), L, Pn, a, h)

def VS8(+d: Nat, +z: List<&2, U32>, +Pn: Nat, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +Y: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, Y) : List<&2, Bool>}) -> {S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Pn), Lk.rev_onto(z, []), Pn)) == S.app(Y, S.bbits(Rd.seg(8n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))) : List<&2, Bool>}:
  +rs = Lk.rev_onto(z, [])
  +L = Pk.lenn(rs)
  +E = Nat.add(L, 8n)
  +Tz = S.bbits(Rd.seg(8n, rs, Nat.add(L, 0n)))
  +M = Nat.sub(E, Pn)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(E, rs, 0n)), S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(Q, S.app(Y, Tz)), Ta.sg.split(L, 8n, rs, 0n),
    Equal.trans(List<&2, Bool>, S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(S.bbits(BL.bytes(z)), Tz), S.app(Q, S.app(Y, Tz)),
      Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.app(S.bbits(l), Tz), Rd.seg(L, rs, 0n), BL.bytes(z), Ta.seg.bytes(z)),
      Equal.trans(List<&2, Bool>, S.app(S.bbits(BL.bytes(z)), Tz), S.app(S.bbits(z), Tz), S.app(Q, S.app(Y, Tz)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(BL.bytes(z)), S.bbits(z), Ta.bb.bytes(z)),
        Equal.trans(List<&2, Bool>, S.app(S.bbits(z), Tz), S.app(S.app(Q, Y), Tz), S.app(Q, S.app(Y, Tz)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(z), S.app(Q, Y), hz),
          RB.app.assoc(Q, Y, Tz)))))
  +hpz = Equal.trans(Bool, Nat.is_lt(L, Pn), Nat.is_lt(Pk.lenn(z), Pn), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Pn), L, Pk.lenn(z), Lk.ro.len0(z)), Ds.pn.le(z, Q, Y, hz, Pn, hQ))
  +eE = Z.add.sub(Pn, E, e8.ge(L, Pn, hpz))
  +h2 = Equal.trans(List<&2, Bool>, S.app(S.bbits(Rd.seg(Pn, rs, 0n)), S.bbits(Rd.seg(M, rs, Nat.add(Pn, 0n)))), S.bbits(Rd.seg(Nat.add(Pn, M), rs, 0n)), S.app(Q, S.app(Y, Tz)),
    Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(Pn, M), rs, 0n)), S.app(S.bbits(Rd.seg(Pn, rs, 0n)), S.bbits(Rd.seg(M, rs, Nat.add(Pn, 0n)))), Ta.sg.split(Pn, M, rs, 0n)),
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(Pn, M), rs, 0n)), S.bbits(Rd.seg(E, rs, 0n)), S.app(Q, S.app(Y, Tz)),
      Equal.cong(Nat, List<&2, Bool>, k => S.bbits(Rd.seg(k, rs, 0n)), Nat.add(Pn, M), E, eE), hv))
  +hl = Equal.trans(Nat, S.blen(S.bbits(Rd.seg(Pn, rs, 0n))), Ta.d8(Pk.lenn(Rd.seg(Pn, rs, 0n))), S.blen(Q), Ta.blen.bb(Rd.seg(Pn, rs, 0n)),
    Equal.trans(Nat, Ta.d8(Pk.lenn(Rd.seg(Pn, rs, 0n))), Ta.d8(Pn), S.blen(Q),
      Equal.cong(Nat, Nat, k => Ta.d8(k), Pk.lenn(Rd.seg(Pn, rs, 0n)), Pn, Equal.trans(Nat, Pk.lenn(Rd.seg(Pn, rs, 0n)), St.lenb(Rd.seg(Pn, rs, 0n)), Pn, Equal.sym(Nat, St.lenb(Rd.seg(Pn, rs, 0n)), Pk.lenn(Rd.seg(Pn, rs, 0n)), Ta.lenb.lenn(Rd.seg(Pn, rs, 0n))), Dc.seg.len(Pn, rs, 0n))),
      Equal.sym(Nat, S.blen(Q), Ta.d8(Pn), hQ)))
  +hc = Z.canc(S.bbits(Rd.seg(Pn, rs, 0n)), Q, S.bbits(Rd.seg(M, rs, Nat.add(Pn, 0n))), S.app(Y, Tz), h2, hl)
  Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(M, rs, Pn)), S.bbits(Rd.seg(M, rs, Nat.add(Pn, 0n))), S.app(Y, Tz),
    Equal.cong(Nat, List<&2, Bool>, k => S.bbits(Rd.seg(M, rs, k)), Pn, Nat.add(Pn, 0n), Equal.sym(Nat, Nat.add(Pn, 0n), Pn, Arr.C4.Nat.add_zero(Pn))), hc)
