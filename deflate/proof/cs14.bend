# The decoder reads SPEC.bend's streams up to 1 GiB (PROOF-PLAN.md,
# "SPEC.bend and the model", law complete_large): dts.bend's DTS (inflate
# from any start byte over a packed input of any depth) with any stored
# padding (encp, decp's DECp.p), at pack_sized's depth (ISTp, as dsi's
# IST), then the law: an Inflate derivation's blocks are a model stream
# (cs11) whose bytes are the derivation's output (cs12), as in cs13's
# complete, with the bounds of 1 GiB (stl4's: d = 29).
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./decp.bend as Dp
import ./topa.bend as Ta
import ./top.bend as Dt
import ./top0.bend as T0
import ./dts.bend as Ds
import ./dsi.bend as Di
import ./dsz.bend as Z
import ./cs1.bend as C1
import ./cs11.bend as C11
import ./cs12.bend as C12
import ./cs13.bend as C13
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# The decoder at size, any padding
# --------------------------------

# bytes whose bits are Q, a stream with paddings ps, then anything number
# at least the stream's blocks (dts's hf.q for encp)
def hf.qp(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: List<&2, Bool>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.encp(fs, ps, 0n), P)) : List<&2, Bool>}) -> {Nat.is_lt(Pk.lenn(z), Dc.lenF(fs)) == False{} : Bool}:
  +A = S.blen(St.encp(fs, ps, 0n))
  +X = S.blen(P)
  +B = S.blen(Q)
  +Y = S.app(St.encp(fs, ps, 0n), P)
  +F = Ta.d8(Dc.lenF(fs))
  +e = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(B, S.blen(Y)), Equal.sym(Nat, S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(Q, Y)), Nat.add(B, S.blen(Y)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(Q, Y), hz), Ta.blen.app(Q, Y)))
  +eY = Equal.trans(Nat, S.blen(Y), Nat.add(A, X), Nat.add(X, A), Ta.blen.app(St.encp(fs, ps, 0n), P), Arr.C4.Nat.add_comm(A, X))
  +gA = Equal.trans(Bool, Nat.is_lt(A, F), Nat.is_lt(S.blen(St.enc(fs, 0n)), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), A, S.blen(St.enc(fs, 0n)), C13.encp.len(fs, ps, 0n, hps)), Dt.encF.ge(fs, 0n))
  +gY = Equal.trans(Bool, Nat.is_lt(S.blen(Y), F), Nat.is_lt(Nat.add(X, A), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), S.blen(Y), Nat.add(X, A), eY), Lk.ge.addl(X, A, F, gA))
  +g = Lk.ge.addl(B, S.blen(Y), F, gY)
  Ta.d8.ge(Pk.lenn(z), Dc.lenF(fs), Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(z)), F), Nat.is_lt(Nat.add(B, S.blen(Y)), F), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, F), Ta.d8(Pk.lenn(z)), Nat.add(B, S.blen(Y)), e), g))

# Exported: dts's DTS with any stored padding: inflate from pos over z
# packed at depth d, z's bits Q (Pn whole bytes), the stream fs with
# paddings ps, then anything (P)
def DTSp(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +pos: U32, +Pn: Nat, +hP: {U32.to_nat(pos) == Pn : Nat}, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.encp(fs, ps, 0n), P)) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), pos, Lk.posn(z, 0), n)) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(z, [])
  +L = Pk.lenn(rs)
  +N = Pk.lenn(St.sem(fs, []))
  +E = St.encp(fs, ps, 0n)
  +Tz = S.bbits(Rd.seg(16n, rs, Nat.add(L, 0n)))
  +hl = Arr.V.Lt.mono(L, 16n, Lk.Bd(d), hb)
  +hnin = Lk.posn.ok(d, h2, z, [], 0, {==}, hl)
  +hv0 = Ds.VS(d, z, Pn, Q, hQ, S.app(E, P), hz)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(Nat.add(L, 16n), Pn), rs, Pn)), S.app(S.app(E, P), Tz), S.app(E, S.app(P, Tz)), hv0, RB.app.assoc(E, P, Tz))
  +hT = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(P, Tz)), 128n), Nat.is_lt(Nat.add(S.blen(P), S.blen(Tz)), 128n), False{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(w, 128n), S.blen(S.app(P, Tz)), Nat.add(S.blen(P), S.blen(Tz)), Ta.blen.app(P, Tz)),
    Lk.ge.addl(S.blen(P), S.blen(Tz), 128n, {==}))
  +g1 = Nt.ge.lt(Pk.lenn(z), Dc.lenF(fs), hf.qp(z, fs, ps, hps, Q, P, hz))
  +g2 = Arr.V.Lt.succ(Dc.lenF(fs), 1n+Pk.lenn(z), g1)
  +eZ = Equal.trans(Nat, U32.to_nat(Lk.posn(z, 0)), L, Pk.lenn(z), hnin, Lk.ro.len0(z))
  +hf = Equal.trans(Bool, Nat.is_lt(Dc.lenF(fs), 2n+U32.to_nat(Lk.posn(z, 0))), Nat.is_lt(Dc.lenF(fs), 2n+Pk.lenn(z)), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Dc.lenF(fs), 2n+w), U32.to_nat(Lk.posn(z, 0)), Pk.lenn(z), eZ), g2)
  Dp.DECp.p(d, hd, h2, rs, hl, Lk.posn(z, 0), hnin, n, Words.depth_for(((n >> 2n) + 3 : U32)), {==}, Lk.OB.e(n, N, hn, K, hK, hN), Lk.OB.e2(n, N, hn, K, hK, hN), Nat.add(L, 16n), hb, pos, Pn, hP, fs, S.app(P, Tz), hT, ps, hps, hv, hw, hne, Z.OB.O(n, N, hn, K, hK, hN), Z.OB.c(n, N, hn, K, hK, hN), hf)

# Exported: inflate_stream (pack_sized) on bytes whose bits are a stream
# with any paddings then anything: z + 20 <= Bd(Ki) bytes, its output
# n + 1024 <= Bd(Ko) bytes (dsi's IST for encp)
def ISTp(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.encp(fs, ps, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {R.inflate_stream(z, n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.inflate_stream(z, n), R.inflate_sink(BL.pack_sized(z), n), Lk.RM(St.sem(fs, []), []), Di.ISs(z, Ki, hKi, hB, n),
    Equal.trans(List<&2, U32>, R.inflate_sink(BL.pack_sized(z), n), R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0)}, n), Lk.RM(St.sem(fs, []), []), Di.ISc(z, Ki, hKi, hB, n),
      Equal.trans(List<&2, U32>, R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0)}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), 0, Lk.posn(z, 0), n)), Lk.RM(St.sem(fs, []), []), Di.isk(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, [])), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0), n),
        DTSp(Lk.DZ(z), Lk.DZ.e(z, Ki, hKi, hB), Lk.DZ.e2(z, Ki, hKi, hB), z, 0, 0n, {==}, [], {==}, fs, ps, hps, P, hz, hne, hw, Lk.DZ.room(z, Ki, hKi, hB), n, hn, Ko, hKo, hN))))

# The law `complete_large`
# ------------------------

# a list of at most 2^30 bytes and 20 (1024) more fit 2^(d + 2) (generic
# in d = 29: a closed 2^31 in a type would be built)
def large.hB(+xs: List<&2, U32>, +ok: {BL.large(xs) == True{} : Bool}, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(xs), 20n), 1n+Lk.Bd(d)) == True{} : Bool}:
  Nt.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(d), {==}, Lk.M1024(d, Pk.lenn(xs), Lk.large.bd(d, hd1, hq, hd2, xs, ok), h1023))

def large.hN(+xs: List<&2, U32>, +ok: {BL.large(xs) == True{} : Bool}, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(xs), 1024n), 1n+Lk.Bd(d)) == True{} : Bool}:
  Lk.M1024(d, Pk.lenn(xs), Lk.large.bd(d, hd1, hq, hd2, xs, ok), h1023)

def CL.go(+z: List<&2, U32>, +n: Nat, +out: List<&2, U32>, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +hob: {Sp.is_bytes(out) == True{} : Bool}, +pad: List<&2, Bool>, +r: C11.BsTy(0n, S.p2(15n), [], Sp.bits_of(List.take(&2, U32, z, n)), out, pad), +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {R.inflate_stream(z, BL.len(out)) == out : List<&2, U32>}:
  match r:
    case (+fs, r1):
      match r1:
        case (+ps, r2):
          match r2:
            case (+hz0, r3):
              match r3:
                case (+hps, r4):
                  match r4:
                    case (+hw, r5):
                      match r5:
                        case (+hne, +hs):
                          +T = List.take(&2, U32, z, n)
                          +D2 = List.drop(&2, U32, z, n)
                          +E = St.encp(fs, ps, 0n)
                          +B2 = S.bbits(D2)
                          +Q = S.app(pad, B2)
                          +hz = Equal.trans(List<&2, Bool>, S.bbits(z), S.app(S.bbits(T), B2), S.app(E, Q), C13.bb.td(z, n),
                            Equal.trans(List<&2, Bool>, S.app(S.bbits(T), B2), S.app(Sp.bits_of(T), B2), S.app(E, Q), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, B2), S.bbits(T), Sp.bits_of(T), Equal.sym(List<&2, Bool>, Sp.bits_of(T), S.bbits(T), C1.bo.eq(T))),
                              Equal.trans(List<&2, Bool>, S.app(Sp.bits_of(T), B2), S.app(S.app(E, pad), B2), S.app(E, Q), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, B2), Sp.bits_of(T), S.app(E, pad), hz0), RB.app.assoc(E, pad, B2))))
                          +M = Pk.lenn(out)
                          +eS = Equal.trans(Nat, Pk.lenn(St.sem(fs, [])), Pk.lenn(St.onto(out, [])), M, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(fs, []), St.onto(out, []), hs),
                            Equal.trans(Nat, Pk.lenn(St.onto(out, [])), Nat.add(St.lenb(out), 0n), M, Ta.onto.len(out, []),
                              Equal.trans(Nat, Nat.add(St.lenb(out), 0n), St.lenb(out), M, Arr.C4.Nat.add_zero(St.lenb(out)), Ta.lenb.lenn(out))))
                          +hn = Equal.trans(Nat, U32.to_nat(BL.len(out)), Pk.lenn(Lk.rev_onto(out, [])), Pk.lenn(St.sem(fs, [])), Lk.len.v(out, d, hd2, large.hB(out, ok, d, hd1, hq, hd2, h1023)),
                            Equal.trans(Nat, Pk.lenn(Lk.rev_onto(out, [])), M, Pk.lenn(St.sem(fs, [])), Lk.ro.len0(out), Equal.sym(Nat, Pk.lenn(St.sem(fs, [])), M, eS)))
                          +hN = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(M, 1024n), 1n+Lk.Bd(d)), True{},
                            Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(w, 1024n), 1n+Lk.Bd(d)), Pk.lenn(St.sem(fs, [])), M, eS), large.hN(out, ok, d, hd1, hq, hd2, h1023))
                          +hw2 = Equal.trans(Bool, Dc.wfg(fs, [], S.p2(15n)), Dc.wfg(fs, St.onto([], []), S.p2(15n)), True{}, Equal.cong(List<&2, U32>, Bool, h => Dc.wfg(fs, h, S.p2(15n)), [], St.onto([], []), {==}), hw)
                          +dt = ISTp(z, fs, ps, hps, Q, hz, hne, hw2, d, hd2, large.hB(z, okz, d, hd1, hq, hd2, h1023), BL.len(out), hn, d, hd2, hN)
                          +B = St.onto(out, [])
                          Equal.trans(List<&2, U32>, R.inflate_stream(z, BL.len(out)), Lk.RM(St.sem(fs, []), []), out, dt,
                            Equal.trans(List<&2, U32>, Lk.RM(St.sem(fs, []), []), Lk.RM(B, []), out, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), St.sem(fs, []), B, hs),
                              Equal.trans(List<&2, U32>, Lk.RM(B, []), Lk.RM(Lk.rev_onto(out, []), []), out, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), B, Lk.rev_onto(out, []), T0.onto.ro(out, [])),
                                Equal.trans(List<&2, U32>, Lk.RM(Lk.rev_onto(out, []), []), Lk.bytes_onto(out, []), out, Lk.RO(out, [], []),
                                  Equal.trans(List<&2, U32>, Lk.bytes_onto(out, []), BL.bytes(out), out, Lk.bo(out), C12.bytes.id(out, hob))))))

# Exported: the law (PROOF.bend's complete_large)
def complete_large(+z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +v: Sp.Inflate<z, out, tail>, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}) -> {R.inflate_stream(z, BL.len(out)) == out : List<&2, U32>}:
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +T = List.take(&2, U32, z, n)
      +bits = Sp.bits_of(T)
      +hal = Equal.trans(Nat, Dc.r8(S.blen(bits)), Dc.r8(S.blen(S.bbits(T))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), bits, S.bbits(T), C1.bo.eq(T)),
        Equal.trans(Nat, Dc.r8(S.blen(S.bbits(T))), Dc.r8(Ta.d8(Pk.lenn(T))), 0n, Equal.cong(Nat, Nat, w => Dc.r8(w), S.blen(S.bbits(T)), Ta.d8(Pk.lenn(T)), Ta.blen.bb(T)), C13.r8.d8(Pk.lenn(T))))
      +r = C11.blocks.ct(1n+C11.bsz([], bits, out, pad, bl), 0n, S.p2(15n), {==}, [], bits, out, pad, hal, bl, Nt.lt.self(C11.bsz([], bits, out, pad, bl)))
      +hob = C12.blocks.ib(1n+C11.bsz([], bits, out, pad, bl), [], bits, out, pad, bl, Nt.lt.self(C11.bsz([], bits, out, pad, bl)), {==})
      CL.go(z, n, out, okz, ok, hob, pad, r, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}))
