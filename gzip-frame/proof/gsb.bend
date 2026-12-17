# A member's start in the streaming reader (law source_complete;
# gralha-deflate's PROOF-PLAN.md, "Streaming"). Once st_hdr has walked a
# member's header (gsk's HSG), the reader stands at the member's deflate
# data, byte Qt of the input window (I + Qt of the input z), before its
# first block. MS: that reader is wstep's snapshot SH{RS{q, 0, 0, Qt, 0},
# 0, fs, ps, False} with INV (the view's extra bytes xb = 8), the model
# the member's blocks fs (paddings ps) from its derivation, over the
# history os ++ G of the members before: the input's view from I + Qt is
# the blocks' bits, then T = the final pad, the bytes after the stream
# (its trailer, the members after) and 8 zero bytes (TM); T has at least
# 128 bits. As wtop2's CORE does for a raw stream at byte 0.
import Base
import ./gzw1.bend as Gw1
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dts.bend as Ds
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/cs1.bend as C1
import ../../deflate/proof/cs13.bend as C13
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wmem.bend as Mw
import ../../deflate/proof/enhist.bend as Eh
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# the tail of a member's view: its final pad, the bytes after its stream,
# 8 zero bytes
def TM(+pad: List<&2, Bool>, +after: List<&2, U32>, +z: List<&2, U32>) -> List<&2, Bool>:
  S.app(pad, S.app(S.bbits(after), S.bbits(Rd.seg(8n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))))

def EQR(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      EQR(p)

# L + x >= Pn when L >= Pn
def ex.ge(+L: Nat, +x: Nat, +Pn: Nat, +h: {Nat.is_lt(L, Pn) == False{} : Bool}) -> {Nat.is_lt(Nat.add(L, x), Pn) == False{} : Bool}:
  +a = Equal.trans(Bool, Nat.is_lt(Nat.add(L, x), L), Nat.is_lt(Nat.add(x, L), L), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, L), Nat.add(L, x), Nat.add(x, L), Arr.C4.Nat.add_comm(L, x)), Lk.ge.addl(x, L, L, Pk.lt.irrefl(L)))
  Lk.ge.trans(Nat.add(L, x), L, Pn, a, h)

# Exported: the reader's view from byte Pn: z's bits past the prefix Q (Pn
# bytes), then x zero bytes (deflate's dts VS, any x)
def VSX(+x: Nat, +z: List<&2, U32>, +Pn: Nat, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +Y: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, Y) : List<&2, Bool>}) -> {S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), x), Pn), Lk.rev_onto(z, []), Pn)) == S.app(Y, S.bbits(Rd.seg(x, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))) : List<&2, Bool>}:
  +rs = Lk.rev_onto(z, [])
  +L = Pk.lenn(rs)
  +E = Nat.add(L, x)
  +Tz = S.bbits(Rd.seg(x, rs, Nat.add(L, 0n)))
  +M = Nat.sub(E, Pn)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(E, rs, 0n)), S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(Q, S.app(Y, Tz)), Ta.sg.split(L, x, rs, 0n),
    Equal.trans(List<&2, Bool>, S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(S.bbits(BL.bytes(z)), Tz), S.app(Q, S.app(Y, Tz)),
      Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.app(S.bbits(l), Tz), Rd.seg(L, rs, 0n), BL.bytes(z), Ta.seg.bytes(z)),
      Equal.trans(List<&2, Bool>, S.app(S.bbits(BL.bytes(z)), Tz), S.app(S.bbits(z), Tz), S.app(Q, S.app(Y, Tz)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(BL.bytes(z)), S.bbits(z), Ta.bb.bytes(z)),
        Equal.trans(List<&2, Bool>, S.app(S.bbits(z), Tz), S.app(S.app(Q, Y), Tz), S.app(Q, S.app(Y, Tz)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(z), S.app(Q, Y), hz),
          RB.app.assoc(Q, Y, Tz)))))
  +hpz = Equal.trans(Bool, Nat.is_lt(L, Pn), Nat.is_lt(Pk.lenn(z), Pn), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Pn), L, Pk.lenn(z), Lk.ro.len0(z)), Ds.pn.le(z, Q, Y, hz, Pn, hQ))
  +eE = Z.add.sub(Pn, E, ex.ge(L, x, Pn, hpz))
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

# Exported: the view from the member's data: its blocks' bits, then TM
def MV(+z: List<&2, U32>, +Pn: Nat, +hPz: {Nat.is_lt(Pk.lenn(z), Pn) == False{} : Bool}, +rest: List<&2, U32>, +hr: {List.drop(&2, U32, z, Pn) == rest : List<&2, U32>},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>},
    +after: List<&2, U32>, +ht: {after == List.drop(&2, U32, rest, n0) : List<&2, U32>})
    -> {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0) == S.app(St.encp(fs, ps, 0n), TM(pad, after, z)) : List<&2, Bool>}:
  +rs = Lk.rev_onto(z, [])
  +E = St.encp(fs, ps, 0n)
  +A = S.bbits(after)
  +Tz = S.bbits(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n)))
  +tk = List.take(&2, U32, rest, n0)
  +Qb = S.bbits(List.take(&2, U32, z, Pn))
  +hQ = Equal.trans(Nat, S.blen(Qb), Ta.d8(Pk.lenn(List.take(&2, U32, z, Pn))), Ta.d8(Pn), Ta.blen.bb(List.take(&2, U32, z, Pn)), Equal.cong(Nat, Nat, k => Ta.d8(k), Pk.lenn(List.take(&2, U32, z, Pn)), Pn, Wp.tlen(z, Pn, hPz)))
  +eA = Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), List.drop(&2, U32, rest, n0), after, Equal.sym(List<&2, U32>, after, List.drop(&2, U32, rest, n0), ht))
  +eR = Equal.trans(List<&2, Bool>, S.bbits(rest), S.app(S.bbits(tk), S.bbits(List.drop(&2, U32, rest, n0))), S.app(S.app(E, pad), A), C13.bb.td(rest, n0),
    Equal.trans(List<&2, Bool>, S.app(S.bbits(tk), S.bbits(List.drop(&2, U32, rest, n0))), S.app(S.bbits(tk), A), S.app(S.app(E, pad), A), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bbits(tk), l), S.bbits(List.drop(&2, U32, rest, n0)), A, eA),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, A), S.bbits(tk), S.app(E, pad), Equal.trans(List<&2, Bool>, S.bbits(tk), Sp.bits_of(tk), S.app(E, pad), Equal.sym(List<&2, Bool>, Sp.bits_of(tk), S.bbits(tk), C1.bo.eq(tk)), hz0))))
  +eY = Equal.trans(List<&2, Bool>, S.bbits(List.drop(&2, U32, z, Pn)), S.bbits(rest), S.app(S.app(E, pad), A), Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.bbits(l), List.drop(&2, U32, z, Pn), rest, hr), eR)
  +hz = Equal.trans(List<&2, Bool>, S.bbits(z), S.app(Qb, S.bbits(List.drop(&2, U32, z, Pn))), S.app(Qb, S.app(S.app(E, pad), A)), C13.bb.td(z, Pn),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Qb, l), S.bbits(List.drop(&2, U32, z, Pn)), S.app(S.app(E, pad), A), eY))
  +v1 = VSX(8n, z, Pn, Qb, hQ, S.app(S.app(E, pad), A), hz)
  +v0 = Equal.cong(Nat, List<&2, Bool>, m => S.bbits(Rd.seg(Nat.sub(Nat.add(m, 8n), Pn), rs, Pn)), Pk.lenn(z), Pk.lenn(rs), Equal.sym(Nat, Pk.lenn(rs), Pk.lenn(z), Lk.ro.len0(z)))
  +a1 = Equal.trans(List<&2, Bool>, S.app(S.app(S.app(E, pad), A), Tz), S.app(S.app(E, pad), S.app(A, Tz)), S.app(E, S.app(pad, S.app(A, Tz))), RB.app.assoc(S.app(E, pad), A, Tz), RB.app.assoc(E, pad, S.app(A, Tz)))
  Equal.trans(List<&2, Bool>, Rd.VW(rs, Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0), S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(rs), 8n), Pn), rs, Pn)), S.app(E, TM(pad, after, z)), v0,
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(rs), 8n), Pn), rs, Pn)), S.app(S.app(S.app(E, pad), A), Tz), S.app(E, TM(pad, after, z)), v1, a1))

# Exported: TM has at least 128 bits when the bytes after the stream do
# 64 (its trailer)
def MT(+pad: List<&2, Bool>, +after: List<&2, U32>, +z: List<&2, U32>, +hA64: {Nat.is_lt(S.blen(S.bbits(after)), 64n) == False{} : Bool}) -> {Nat.is_lt(S.blen(TM(pad, after, z)), 128n) == False{} : Bool}:
  +rs = Lk.rev_onto(z, [])
  +A = S.bbits(after)
  +Tz = S.bbits(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n)))
  +eZ = Equal.trans(Nat, S.blen(Tz), Ta.d8(Pk.lenn(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n)))), 64n, Ta.blen.bb(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n))),
    Equal.cong(Nat, Nat, k => Ta.d8(k), Pk.lenn(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n))), 8n, Equal.trans(Nat, Pk.lenn(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n))), St.lenb(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n))), 8n, Equal.sym(Nat, St.lenb(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n))), Pk.lenn(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n))), Ta.lenb.lenn(Rd.seg(8n, rs, Nat.add(Pk.lenn(rs), 0n)))), Dc.seg.len(8n, rs, Nat.add(Pk.lenn(rs), 0n)))))
  +eL = Equal.trans(Nat, S.blen(S.app(A, Tz)), Nat.add(S.blen(A), S.blen(Tz)), Nat.add(64n, S.blen(A)), Ta.blen.app(A, Tz),
    Equal.trans(Nat, Nat.add(S.blen(A), S.blen(Tz)), Nat.add(S.blen(A), 64n), Nat.add(64n, S.blen(A)), Equal.cong(Nat, Nat, k => Nat.add(S.blen(A), k), S.blen(Tz), 64n, eZ), Arr.C4.Nat.add_comm(S.blen(A), 64n)))
  +h1 = Wf.RWL(S.blen(S.app(A, Tz)), Nat.add(64n, S.blen(A)), 128n, False{}, eL, hA64)
  Wf.RWL(S.blen(TM(pad, after, z)), Nat.add(S.blen(pad), S.blen(S.app(A, Tz))), 128n, False{}, Ta.blen.app(pad, S.app(A, Tz)), Lk.ge.addl(S.blen(pad), S.blen(S.app(A, Tz)), 128n, h1))

# Exported: the member's start snapshot has INV, at any floor mfl in the
# window (the member's part: no bytes yet)
def MS(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +Qt: Nat, +q: U32, +hq: {U32.to_nat(q) == Qt : Nat}, +hQN: {Nat.is_lt(N, Qt) == False{} : Bool},
    +hPz: {Nat.is_lt(Pk.lenn(z), Nat.add(I, Qt)) == False{} : Bool}, +rest: List<&2, U32>, +hr: {List.drop(&2, U32, z, Nat.add(I, Qt)) == rest : List<&2, U32>},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>},
    +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hw: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +after: List<&2, U32>, +ht: {after == List.drop(&2, U32, rest, n0) : List<&2, U32>},
    +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool},
    +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +hge: {Nat.is_lt(Pk.lenn(os), U32.to_nat(mfl)) == False{} : Bool})
    -> Ws.INV(mfl, 8n, z, I, N, eof, TM(pad, after, z), Q, F, G, os, pos, Ws.SH{Hb.RS{q, 0, 0, Qt, 0n}, 0n, fs, ps, False{}}):
  +Pn = Nat.add(I, Qt)
  +T = TM(pad, after, z)
  +E = St.encp(fs, ps, 0n)
  +hV = MV(z, Pn, hPz, rest, hr, n0, pad, fs, ps, hz0, after, ht)
  +hi = Equal.cong(Nat, Bool, x => Bool.and(Nat.is_eq(x, Qt), True{}), U32.to_nat(q), Qt, hq)
  +hi2 = Equal.trans(Bool, Bool.and(Nat.is_eq(U32.to_nat(q), Qt), True{}), Bool.and(Nat.is_eq(Qt, Qt), True{}), True{}, hi, Equal.cong(Bool, Bool, b => Bool.and(b, True{}), Nat.is_eq(Qt, Qt), True{}, EQR(Qt)))
  +lV = Hb.vw.len(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0)
  +X8 = Nat.mul(Nat.sub(Nat.add(Pk.lenn(z), 8n), Pn), 8n)
  +hr8 = Equal.trans(Nat, Dc.r8(Nat.add(S.blen(E), S.blen(T))), Dc.r8(S.blen(S.app(E, T))), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), Nat.add(S.blen(E), S.blen(T)), S.blen(S.app(E, T)), Equal.sym(Nat, S.blen(S.app(E, T)), Nat.add(S.blen(E), S.blen(T)), Ta.blen.app(E, T))),
    Equal.trans(Nat, Dc.r8(S.blen(S.app(E, T))), Dc.r8(S.blen(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), S.app(E, T), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0), Equal.sym(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0), S.app(E, T), hV)),
      Equal.trans(Nat, Dc.r8(S.blen(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0))), Dc.r8(X8), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), S.blen(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Pn, 0n, 0)), Nat.add(0n, X8), lV),
        Equal.trans(Nat, Dc.r8(X8), Dc.r8(Nat.add(X8, 0n)), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), X8, Nat.add(X8, 0n), Equal.sym(Nat, Nat.add(X8, 0n), X8, Arr.C4.Nat.add_zero(X8))), Dc.r8.m8(Nat.sub(Nat.add(Pk.lenn(z), 8n), Pn), 0n)))))
  +hwH = Gw1.wfg.mono(fs, [], Lk.lapp(os, G), Q, hw)
  +px = Equal.cong(Bool, Bool, b => Dc.beq(False{}, b), Dc.isnilF(fs), False{}, hne)
  (((hi2, (Wt.ANDF(Bool.not(eof), Nat.is_lt(N, Qt), hQN), (hV, (hat, (hg, (Eh.and.tt(Wm.mwf(Wm.MH{0n, fs, ps}, Lk.lapp(os, G), Q), Mw.mwm(Wm.MH{0n, fs, ps}, os, mfl, Q), hwH, Mw.MWM.nil(Wm.MH{0n, fs, ps}, os, mfl, Q, hw, hge)), hsF)))))), (hps, (hr8, px))))
