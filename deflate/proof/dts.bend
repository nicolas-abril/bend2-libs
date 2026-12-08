# The decoder at size (PROOF-PLAN.md, "Decoder at size"): inflate from a
# start byte over a packed input of any depth d (DTS), and over
# roundtrip.bend's pack_sized (IST: inflate_stream).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./top.bend as Dt
import ./decp.bend as Dp
import ./dsz.bend as Z
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# bytes whose bits are Q, a stream, then anything number at least the
# stream's blocks
def hf.q(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +Q: List<&2, Bool>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.enc(fs, 0n), P)) : List<&2, Bool>}) -> {Nat.is_lt(Pk.lenn(z), Dc.lenF(fs)) == False{} : Bool}:
  +A = S.blen(St.enc(fs, 0n))
  +X = S.blen(P)
  +B = S.blen(Q)
  +Y = S.app(St.enc(fs, 0n), P)
  +F = Ta.d8(Dc.lenF(fs))
  +e = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(B, S.blen(Y)), Equal.sym(Nat, S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(Q, Y)), Nat.add(B, S.blen(Y)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(Q, Y), hz), Ta.blen.app(Q, Y)))
  +eY = Equal.trans(Nat, S.blen(Y), Nat.add(A, X), Nat.add(X, A), Ta.blen.app(St.enc(fs, 0n), P), Arr.C4.Nat.add_comm(A, X))
  +gY = Equal.trans(Bool, Nat.is_lt(S.blen(Y), F), Nat.is_lt(Nat.add(X, A), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), S.blen(Y), Nat.add(X, A), eY), Lk.ge.addl(X, A, F, Dt.encF.ge(fs, 0n)))
  +g = Lk.ge.addl(B, S.blen(Y), F, gY)
  Ta.d8.ge(Pk.lenn(z), Dc.lenF(fs), Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(z)), F), Nat.is_lt(Nat.add(B, S.blen(Y)), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), Ta.d8(Pk.lenn(z)), Nat.add(B, S.blen(Y)), e), g))

# ... and at least the prefix's bytes
def pn.le(+z: List<&2, U32>, +Q: List<&2, Bool>, +Y: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, Y) : List<&2, Bool>}, +Pn: Nat, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}) -> {Nat.is_lt(Pk.lenn(z), Pn) == False{} : Bool}:
  +B = S.blen(Q)
  +e = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(S.blen(Y), B), Equal.sym(Nat, S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(Q, Y)), Nat.add(S.blen(Y), B), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(Q, Y), hz),
      Equal.trans(Nat, S.blen(S.app(Q, Y)), Nat.add(B, S.blen(Y)), Nat.add(S.blen(Y), B), Ta.blen.app(Q, Y), Arr.C4.Nat.add_comm(B, S.blen(Y)))))
  +g = Lk.ge.addl(S.blen(Y), B, Ta.d8(Pn), Equal.trans(Bool, Nat.is_lt(B, Ta.d8(Pn)), Nat.is_lt(Ta.d8(Pn), Ta.d8(Pn)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Ta.d8(Pn)), B, Ta.d8(Pn), hQ), Pk.lt.irrefl(Ta.d8(Pn))))
  Ta.d8.ge(Pk.lenn(z), Pn, Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(z)), Ta.d8(Pn)), Nat.is_lt(Nat.add(S.blen(Y), B), Ta.d8(Pn)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Ta.d8(Pn)), Ta.d8(Pk.lenn(z)), Nat.add(S.blen(Y), B), e), g))

# L + 16 >= Pn when L >= Pn
def e16.ge(+L: Nat, +Pn: Nat, +h: {Nat.is_lt(L, Pn) == False{} : Bool}) -> {Nat.is_lt(Nat.add(L, 16n), Pn) == False{} : Bool}:
  +a = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 16n), L), Nat.is_lt(Nat.add(16n, L), L), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, L), Nat.add(L, 16n), Nat.add(16n, L), Arr.C4.Nat.add_comm(L, 16n)), Lk.ge.addl(16n, L, L, Pk.lt.irrefl(L)))
  Lk.ge.trans(Nat.add(L, 16n), L, Pn, a, h)

# the reader's view from byte Pn: z's bits past the prefix Q (Pn bytes),
# then 16 zero bytes
def VS(+d: Nat, +z: List<&2, U32>, +Pn: Nat, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +Y: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, Y) : List<&2, Bool>}) -> {S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Pn), Lk.rev_onto(z, []), Pn)) == S.app(Y, S.bbits(Rd.seg(16n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))) : List<&2, Bool>}:
  +rs = Lk.rev_onto(z, [])
  +L = Pk.lenn(rs)
  +E = Nat.add(L, 16n)
  +Tz = S.bbits(Rd.seg(16n, rs, Nat.add(L, 0n)))
  +M = Nat.sub(E, Pn)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(E, rs, 0n)), S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(Q, S.app(Y, Tz)), Ta.sg.split(L, 16n, rs, 0n),
    Equal.trans(List<&2, Bool>, S.app(S.bbits(Rd.seg(L, rs, 0n)), Tz), S.app(S.bbits(BL.bytes(z)), Tz), S.app(Q, S.app(Y, Tz)),
      Equal.cong(List<&2, U32>, List<&2, Bool>, l => S.app(S.bbits(l), Tz), Rd.seg(L, rs, 0n), BL.bytes(z), Ta.seg.bytes(z)),
      Equal.trans(List<&2, Bool>, S.app(S.bbits(BL.bytes(z)), Tz), S.app(S.bbits(z), Tz), S.app(Q, S.app(Y, Tz)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(BL.bytes(z)), S.bbits(z), Ta.bb.bytes(z)),
        Equal.trans(List<&2, Bool>, S.app(S.bbits(z), Tz), S.app(S.app(Q, Y), Tz), S.app(Q, S.app(Y, Tz)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Tz), S.bbits(z), S.app(Q, Y), hz),
          RB.app.assoc(Q, Y, Tz)))))
  +hpz = Equal.trans(Bool, Nat.is_lt(L, Pn), Nat.is_lt(Pk.lenn(z), Pn), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Pn), L, Pk.lenn(z), Lk.ro.len0(z)), pn.le(z, Q, Y, hz, Pn, hQ))
  +eE = Z.add.sub(Pn, E, e16.ge(L, Pn, hpz))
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

# The decoder at any depth d from a start byte: z's bits are Q (Pn whole
# bytes, any bits), the stream fs, then anything (P); z and 16 bytes of
# zeros fit 2^d words; n is the output length, n + 1024 <= Bd(K) bytes
def DTS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +pos: U32, +Pn: Nat, +hP: {U32.to_nat(pos) == Pn : Nat}, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.enc(fs, 0n), P)) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), pos, Lk.posn(z, 0), n)) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(z, [])
  +L = Pk.lenn(rs)
  +N = Pk.lenn(St.sem(fs, []))
  +Tz = S.bbits(Rd.seg(16n, rs, Nat.add(L, 0n)))
  +hl = Arr.V.Lt.mono(L, 16n, Lk.Bd(d), hb)
  +hnin = Lk.posn.ok(d, h2, z, [], 0, {==}, hl)
  +hv0 = VS(d, z, Pn, Q, hQ, S.app(St.enc(fs, 0n), P), hz)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(Nat.add(L, 16n), Pn), rs, Pn)), S.app(S.app(St.enc(fs, 0n), P), Tz), S.app(St.enc(fs, 0n), S.app(P, Tz)), hv0, RB.app.assoc(St.enc(fs, 0n), P, Tz))
  +hT = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(P, Tz)), 128n), Nat.is_lt(Nat.add(S.blen(P), S.blen(Tz)), 128n), False{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(w, 128n), S.blen(S.app(P, Tz)), Nat.add(S.blen(P), S.blen(Tz)), Ta.blen.app(P, Tz)),
    Lk.ge.addl(S.blen(P), S.blen(Tz), 128n, {==}))
  +g1 = Nt.ge.lt(Pk.lenn(z), Dc.lenF(fs), hf.q(z, fs, Q, P, hz))
  +g2 = Arr.V.Lt.succ(Dc.lenF(fs), 1n+Pk.lenn(z), g1)
  +eZ = Equal.trans(Nat, U32.to_nat(Lk.posn(z, 0)), L, Pk.lenn(z), hnin, Lk.ro.len0(z))
  +hf = Equal.trans(Bool, Nat.is_lt(Dc.lenF(fs), 2n+U32.to_nat(Lk.posn(z, 0))), Nat.is_lt(Dc.lenF(fs), 2n+Pk.lenn(z)), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Dc.lenF(fs), 2n+w), U32.to_nat(Lk.posn(z, 0)), Pk.lenn(z), eZ), g2)
  Dp.DECp(d, hd, h2, rs, hl, Lk.posn(z, 0), hnin, n, Words.depth_for(((n >> 2n) + 3 : U32)), {==}, Lk.OB.e(n, N, hn, K, hK, hN), Lk.OB.e2(n, N, hn, K, hK, hN), Nat.add(L, 16n), hb, pos, Pn, hP, fs, S.app(P, Tz), hT, hv, hw, hne, Z.OB.O(n, N, hn, K, hK, hN), Z.OB.c(n, N, hn, K, hK, hN), hf)
