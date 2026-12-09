# gzip decode at any depth with room, part 1 (the decoder): DECq is
# decp.bend's DECp concluding the output array itself, (packr(e, sem), K),
# not its list; DTS8 is dts.bend's DTS needing only 8 zero bytes past the
# input when the stream is followed by at least 64 bits (gzip's trailer):
# the reader's 128-bit lookahead is then the trailer and the 8 zero bytes.
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dts.bend as Ds
import ../../deflate/proof/writer.bend as Wr
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def DECq(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +outn: U32, +e: Nat, +heq: {Words.depth_for(((outn >> 2n) + 3 : U32)) == e : Nat}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +pos: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +fs: List<&2, St.Fb>, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hv: {S.bbits(Rd.seg(Nat.sub(E, P), rs, P)) == S.app(St.enc(fs, 0n), T) : List<&2, Bool>}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.sem(fs, [])), Lk.Bd(e)) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(St.sem(fs, [])), U32.to_nat((outn + 1024 : U32))) == True{} : Bool}, +hf: {Nat.is_lt(Dc.lenF(fs), 1n+1n+U32.to_nat(n)) == True{} : Bool}, +K: U32, +hK: {U32.to_nat(K) == Pk.lenn(St.sem(fs, [])) : Nat}) -> {D.inflate(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, outn) == (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K) : Array<U32> & U32}:
  +hv0 = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(E, P), rs, P)), S.app(St.enc(fs, 0n), T), S.app(St.encp(fs, St.zps(fs, 0n), 0n), T), hv, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, T), St.enc(fs, 0n), St.encp(fs, St.zps(fs, 0n), 0n), Dc.enc.zps(fs, 0n)))
  +hos = Dc.run.os(fs, rs, pos, 0, 0, P, 0n, [], 0, False{}, S.p2(15n), hw)
  +hdat = Wr.uinj(Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})), K, Equal.trans(Nat, U32.to_nat(Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), Pk.lenn(Dc.dos(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), U32.to_nat(K), Dc.BL.at(fs, d, hd, h2, rs, hl, n, hn, e, he, h2e, outn, E, hEd, pos, 0, 0, P, 0n, [], 0, hP, {==}, {==}, {==}, {==}, 0n, {==}, T, hT, St.zps(fs, 0n), Dc.zps.ok(fs, 0n), hv0, S.p2(15n), Dc.rflN(S.p2(15n)), hw, hne, hO, hc), Equal.trans(Nat, Pk.lenn(Dc.dos(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), Pk.lenn(St.sem(fs, [])), U32.to_nat(K), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Dc.dos(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})), St.sem(fs, []), hos), Equal.sym(Nat, U32.to_nat(K), Pk.lenn(St.sem(fs, [])), hK))))
  Equal.trans(Array<U32> & U32, D.inflate(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, outn), D.inf_pack(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, 0, 0}, Array.new(U32, Words.depth_for(((outn >> 2n) + 3 : U32)), 0), outn, 0, False{}})), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K), {==},
    Equal.trans(Array<U32> & U32, D.inf_pack(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, 0, 0}, Array.new(U32, Words.depth_for(((outn >> 2n) + 3 : U32)), 0), outn, 0, False{}})), D.inf_pack(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), outn, 0, False{}})), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K), Equal.cong(Array<U32>, Array<U32> & U32, z => D.inf_pack(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, 0, 0}, z, outn, 0, False{}})), Array.new(U32, Words.depth_for(((outn >> 2n) + 3 : U32)), 0), Arr.AR.toArr(Pk.packr(e, [])), Equal.trans(Array<U32>, Array.new(U32, Words.depth_for(((outn >> 2n) + 3 : U32)), 0), Array.new(U32, e, 0), Arr.AR.toArr(Pk.Zt(e)), Equal.cong(Nat, Array<U32>, k => Array.new(U32, k, 0), Words.depth_for(((outn >> 2n) + 3 : U32)), e, heq), Pk.Zt.new(e))),
    Equal.trans(Array<U32> & U32, D.inf_pack(D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), outn, 0, False{}})), D.inf_pack(D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, outn, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K), Equal.cong(D.Inf, Array<U32> & U32, z => D.inf_pack(D.blocks(1n+U32.to_nat(n), z)), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, [])), outn, 0, False{}}, Dc.real(d, rs, n, e, outn, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}), {==}),
    Equal.trans(Array<U32> & U32, D.inf_pack(D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, outn, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), D.inf_pack(Dc.real(d, rs, n, e, outn, Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K), Equal.cong(D.Inf, Array<U32> & U32, z => D.inf_pack(z), D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, outn, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})), Dc.real(d, rs, n, e, outn, Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})), Dc.BL(1n+U32.to_nat(n), fs, d, hd, h2, rs, hl, n, hn, e, he, h2e, outn, E, hEd, pos, 0, 0, P, 0n, [], 0, hP, {==}, {==}, {==}, {==}, 0n, {==}, T, hT, St.zps(fs, 0n), Dc.zps.ok(fs, 0n), hv0, S.p2(15n), Dc.rflN(S.p2(15n)), hw, hne, hO, hc, hf)),
    Equal.trans(Array<U32> & U32, D.inf_pack(Dc.real(d, rs, n, e, outn, Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), (Arr.AR.toArr(Pk.packr(e, Dc.dos(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})))), Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K), Dc.infpack(d, rs, n, e, outn, Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})),
    Equal.trans(Array<U32> & U32, (Arr.AR.toArr(Pk.packr(e, Dc.dos(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})))), Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), K), Equal.cong(List<&2, U32>, Array<U32> & U32, l => (Arr.AR.toArr(Pk.packr(e, l)), Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}}))), Dc.dos(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})), St.sem(fs, []), hos),
    Equal.cong(U32, Array<U32> & U32, k => (Arr.AR.toArr(Pk.packr(e, St.sem(fs, []))), k), Dc.dat(Dc.run(fs, rs, Dc.DS{pos, 0, 0, P, 0n, [], 0, False{}})), K, hdat)))))))

# L + 8 >= Pn when L >= Pn
def e8.ge(+L: Nat, +Pn: Nat, +h: {Nat.is_lt(L, Pn) == False{} : Bool}) -> {Nat.is_lt(Nat.add(L, 8n), Pn) == False{} : Bool}:
  +a = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 8n), L), Nat.is_lt(Nat.add(8n, L), L), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, L), Nat.add(L, 8n), Nat.add(8n, L), Arr.C4.Nat.add_comm(L, 8n)), Lk.ge.addl(8n, L, L, Pk.lt.irrefl(L)))
  Lk.ge.trans(Nat.add(L, 8n), L, Pn, a, h)

# the reader's view from byte Pn: z's bits past the prefix Q (Pn bytes),
# then 8 zero bytes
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

# DTS with 8 zero bytes past the input (tar's -z array has four spare
# words) when at least 64 bits (gzip's trailer) follow the stream, with the
# output array exposed
def DTS8(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +pos: U32, +Pn: Nat, +hP: {U32.to_nat(pos) == Pn : Nat}, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.enc(fs, 0n), P)) : List<&2, Bool>}, +hP8: {Nat.is_lt(S.blen(P), 64n) == False{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), pos, Lk.posn(z, 0), n) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n) : Array<U32> & U32}:
  +rs = Lk.rev_onto(z, [])
  +L = Pk.lenn(rs)
  +N = Pk.lenn(St.sem(fs, []))
  +Tz = S.bbits(Rd.seg(8n, rs, Nat.add(L, 0n)))
  +hl = Arr.V.Lt.mono(L, 8n, Lk.Bd(d), hb)
  +hnin = Lk.posn.ok(d, h2, z, [], 0, {==}, hl)
  +hv0 = VS8(d, z, Pn, Q, hQ, S.app(St.enc(fs, 0n), P), hz)
  +hv = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(Nat.add(L, 8n), Pn), rs, Pn)), S.app(S.app(St.enc(fs, 0n), P), Tz), S.app(St.enc(fs, 0n), S.app(P, Tz)), hv0, RB.app.assoc(St.enc(fs, 0n), P, Tz))
  +hT = Equal.trans(Bool, Nat.is_lt(S.blen(S.app(P, Tz)), 128n), Nat.is_lt(Nat.add(S.blen(P), S.blen(Tz)), 128n), False{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(w, 128n), S.blen(S.app(P, Tz)), Nat.add(S.blen(P), S.blen(Tz)), Ta.blen.app(P, Tz)),
    Lk.ge.add2(S.blen(P), S.blen(Tz), 64n, 64n, hP8, {==}))
  +g1 = Nt.ge.lt(Pk.lenn(z), Dc.lenF(fs), Ds.hf.q(z, fs, Q, P, hz))
  +g2 = Arr.V.Lt.succ(Dc.lenF(fs), 1n+Pk.lenn(z), g1)
  +eZ = Equal.trans(Nat, U32.to_nat(Lk.posn(z, 0)), L, Pk.lenn(z), hnin, Lk.ro.len0(z))
  +hf = Equal.trans(Bool, Nat.is_lt(Dc.lenF(fs), 2n+U32.to_nat(Lk.posn(z, 0))), Nat.is_lt(Dc.lenF(fs), 2n+Pk.lenn(z)), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Dc.lenF(fs), 2n+w), U32.to_nat(Lk.posn(z, 0)), Pk.lenn(z), eZ), g2)
  DECq(d, hd, h2, rs, hl, Lk.posn(z, 0), hnin, n, Words.depth_for(((n >> 2n) + 3 : U32)), {==}, Lk.OB.e(n, N, hn, K, hK, hN), Lk.OB.e2(n, N, hn, K, hK, hN), Nat.add(L, 8n), hb, pos, Pn, hP, fs, S.app(P, Tz), hT, hv, hw, hne, Z.OB.O(n, N, hn, K, hK, hN), Z.OB.c(n, N, hn, K, hK, hN), hf, n, hn)
