# Multi-member gzip, part 5: a member's deflate data inflated over the
# output so far (PROOF-PLAN.md in gralha-deflate, "Multi-member gzip").
# The walk's gz_inf from the stream's byte q into the output array of the
# earlier members' bytes os (reversed, as the decoder's state keeps them)
# at their count at is decoder.bend's run of the model stream fs over os
# (BL; wfg over os by gzw1's wfg.mono); the walk's next step reads its
# Fin (BODY), whose count is os and fs's bytes (KAT) and whose end is the
# stream's end (KEND, BL.end and gzw3's DEND).
import Base
import ../gzip.bend as Gz
import ../../deflate/deflate.bend as D
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/decoder.bend as Dc
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./gzw1.bend as W1
import ./gzw3.bend as W3

def GI(a: Array<U32>, +pos: U32, +n: U32, out: Array<U32>, +at: U32) -> {Gz.gz_inf(a, pos, n, out, at) == D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{a, pos, n, 0, 0}, out, 4294966271, at, False{}}) : D.Inf}:
  {==}

def WB(a: Array<U32>, +q: U32, out: Array<U32>, +at: U32, +n: U32, chk: Bool) -> {Gz.wk_body((a, q), out, at, n, chk) == Gz.wk_fin(Gz.fin(Gz.gz_inf(a, q, n, out, at)), at, chk) : Gz.Wk}:
  {==}

def RUN(+fs: List<&2, St.Fb>, +rs: List<&2, U32>, +q: U32, +Pq: Nat, +os: List<&2, U32>, +at: U32) -> Dc.DS:
  Dc.run(fs, rs, Dc.DS{q, 0, 0, Pq, 0n, os, at, False{}})

def WF(+fs: List<&2, St.Fb>, +os: List<&2, U32>, +Q: Nat, +hw0: {Dc.wfg(fs, [], Q) == True{} : Bool}) -> {Dc.wfg(fs, os, Q) == True{} : Bool}:
  W1.wfg.mono(fs, [], os, Q, hw0)

def INF(+cap: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +q: U32, +Pq: Nat, +hq: {U32.to_nat(q) == Pq : Nat}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hv: {S.bbits(Rd.seg(Nat.sub(E, Pq), rs, Pq)) == S.app(St.encp(fs, ps, 0n), T) : List<&2, Bool>}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hw0: {Dc.wfg(fs, [], Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), Lk.Bd(e)) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), U32.to_nat((cap + 1024 : U32))) == True{} : Bool}, +hf: {Nat.is_lt(Dc.lenF(fs), 1n+1n+U32.to_nat(n)) == True{} : Bool}) -> {D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, cap, Dc.DS{q, 0, 0, Pq, 0n, os, at, False{}})) == Dc.real(d, rs, n, e, cap, RUN(fs, rs, q, Pq, os, at)) : D.Inf}:
  Dc.BL(1n+U32.to_nat(n), fs, d, hd, h2, rs, hl, n, hn, e, he, h2e, cap, E, hEd, q, 0, 0, Pq, 0n, os, at, hq, {==}, {==}, {==}, hat, 0n, {==}, T, hT, ps, hps, hv, Q, hQ, WF(fs, os, Q, hw0), hne, hO, hc, hf)

def GIC(+cap: U32, +hcl: {4294966271 == cap : U32}, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +q: U32, +Pq: Nat, +os: List<&2, U32>, +at: U32) -> {Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at) == D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, cap, Dc.DS{q, 0, 0, Pq, 0n, os, at, False{}})) : D.Inf}:
  +hI = Equal.cong(U32, D.Inf, c => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), c, at, False{}}, 4294966271, cap, hcl)
  +g1 = Equal.cong(D.Inf, D.Inf, x => D.blocks(1n+U32.to_nat(n), x), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), 4294966271, at, False{}}, Dc.real(d, rs, n, e, cap, Dc.DS{q, 0, 0, Pq, 0n, os, at, False{}}), hI)
  Equal.trans(D.Inf, Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at), D.blocks(1n+U32.to_nat(n), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), 4294966271, at, False{}}), D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, cap, Dc.DS{q, 0, 0, Pq, 0n, os, at, False{}})), GI(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at), g1)

# the inflater's end after the member's deflate data
def FB(+cap: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +q: U32, +Pq: Nat, +hq: {U32.to_nat(q) == Pq : Nat}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hv: {S.bbits(Rd.seg(Nat.sub(E, Pq), rs, Pq)) == S.app(St.encp(fs, ps, 0n), T) : List<&2, Bool>}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hw0: {Dc.wfg(fs, [], Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), Lk.Bd(e)) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), U32.to_nat((cap + 1024 : U32))) == True{} : Bool}, +hf: {Nat.is_lt(Dc.lenF(fs), 1n+1n+U32.to_nat(n)) == True{} : Bool}, +hcl: {4294966271 == cap : U32}) -> {Gz.fin(Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at)) == Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, St.sem(fs, os))), Dc.dat(RUN(fs, rs, q, Pq, os, at)), W3.dend(RUN(fs, rs, q, Pq, os, at))} : Gz.Fin}:
  +R = RUN(fs, rs, q, Pq, os, at)
  +gi = Equal.trans(D.Inf, Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at), D.blocks(1n+U32.to_nat(n), Dc.real(d, rs, n, e, cap, Dc.DS{q, 0, 0, Pq, 0n, os, at, False{}})), Dc.real(d, rs, n, e, cap, R), GIC(cap, hcl, d, rs, n, e, q, Pq, os, at), INF(cap, d, hd, h2, rs, hl, n, hn, e, he, h2e, E, hEd, q, Pq, hq, os, at, hat, fs, ps, hps, T, hT, hv, Q, hQ, hw0, hne, hO, hc, hf))
  +e1 = Equal.cong(D.Inf, Gz.Fin, x => Gz.fin(x), Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at), Dc.real(d, rs, n, e, cap, R), gi)
  +e2 = W3.FINe(d, rs, n, e, cap, R)
  +e3 = Equal.cong(List<&2, U32>, Gz.Fin, l => Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, l)), Dc.dat(R), W3.dend(R)}, Dc.dos(R), St.sem(fs, os), Dc.run.os(fs, rs, q, 0, 0, Pq, 0n, os, at, False{}, Q, WF(fs, os, Q, hw0)))
  Equal.trans(Gz.Fin, Gz.fin(Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at)), Gz.fin(Dc.real(d, rs, n, e, cap, R)), Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, St.sem(fs, os))), Dc.dat(RUN(fs, rs, q, Pq, os, at)), W3.dend(RUN(fs, rs, q, Pq, os, at))}, e1,
    Equal.trans(Gz.Fin, Gz.fin(Dc.real(d, rs, n, e, cap, R)), Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, Dc.dos(R))), Dc.dat(R), W3.dend(R)}, Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, St.sem(fs, os))), Dc.dat(RUN(fs, rs, q, Pq, os, at)), W3.dend(RUN(fs, rs, q, Pq, os, at))}, e2, e3))

# Exported: the walk's step after the header
def BODY(+cap: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +q: U32, +Pq: Nat, +hq: {U32.to_nat(q) == Pq : Nat}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hv: {S.bbits(Rd.seg(Nat.sub(E, Pq), rs, Pq)) == S.app(St.encp(fs, ps, 0n), T) : List<&2, Bool>}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hw0: {Dc.wfg(fs, [], Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), Lk.Bd(e)) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), U32.to_nat((cap + 1024 : U32))) == True{} : Bool}, +hf: {Nat.is_lt(Dc.lenF(fs), 1n+1n+U32.to_nat(n)) == True{} : Bool}, +hcl: {4294966271 == cap : U32}, +chk: Bool) -> {Gz.wk_body((Arr.AR.toArr(Pk.packr(d, rs)), q), Arr.AR.toArr(Pk.packr(e, os)), at, n, chk) == Gz.wk_fin(Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, St.sem(fs, os))), Dc.dat(RUN(fs, rs, q, Pq, os, at)), W3.dend(RUN(fs, rs, q, Pq, os, at))}, at, chk) : Gz.Wk}:
  Equal.trans(Gz.Wk, Gz.wk_body((Arr.AR.toArr(Pk.packr(d, rs)), q), Arr.AR.toArr(Pk.packr(e, os)), at, n, chk), Gz.wk_fin(Gz.fin(Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at)), at, chk), Gz.wk_fin(Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, St.sem(fs, os))), Dc.dat(RUN(fs, rs, q, Pq, os, at)), W3.dend(RUN(fs, rs, q, Pq, os, at))}, at, chk), WB(Arr.AR.toArr(Pk.packr(d, rs)), q, Arr.AR.toArr(Pk.packr(e, os)), at, n, chk),
    Equal.cong(Gz.Fin, Gz.Wk, f => Gz.wk_fin(f, at, chk), Gz.fin(Gz.gz_inf(Arr.AR.toArr(Pk.packr(d, rs)), q, n, Arr.AR.toArr(Pk.packr(e, os)), at)), Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, St.sem(fs, os))), Dc.dat(RUN(fs, rs, q, Pq, os, at)), W3.dend(RUN(fs, rs, q, Pq, os, at))}, FB(cap, d, hd, h2, rs, hl, n, hn, e, he, h2e, E, hEd, q, Pq, hq, os, at, hat, fs, ps, hps, T, hT, hv, Q, hQ, hw0, hne, hO, hc, hf, hcl)))

# Exported: the count after the member
def KAT(+cap: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +q: U32, +Pq: Nat, +hq: {U32.to_nat(q) == Pq : Nat}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hv: {S.bbits(Rd.seg(Nat.sub(E, Pq), rs, Pq)) == S.app(St.encp(fs, ps, 0n), T) : List<&2, Bool>}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hw0: {Dc.wfg(fs, [], Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), Lk.Bd(e)) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), U32.to_nat((cap + 1024 : U32))) == True{} : Bool}) -> {U32.to_nat(Dc.dat(RUN(fs, rs, q, Pq, os, at))) == Pk.lenn(St.sem(fs, os)) : Nat}:
  +R = RUN(fs, rs, q, Pq, os, at)
  Equal.trans(Nat, U32.to_nat(Dc.dat(R)), Pk.lenn(Dc.dos(R)), Pk.lenn(St.sem(fs, os)),
    Dc.BL.at(fs, d, hd, h2, rs, hl, n, hn, e, he, h2e, cap, E, hEd, q, 0, 0, Pq, 0n, os, at, hq, {==}, {==}, {==}, hat, 0n, {==}, T, hT, ps, hps, hv, Q, hQ, WF(fs, os, Q, hw0), hne, hO, hc),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Dc.dos(R), St.sem(fs, os), Dc.run.os(fs, rs, q, 0, 0, Pq, 0n, os, at, False{}, Q, WF(fs, os, Q, hw0))))

# Exported: the stream's end B, the view T after it pd < 8 bits of pad
# then K whole bytes, B + K = E
def KEND(+cap: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +q: U32, +Pq: Nat, +hq: {U32.to_nat(q) == Pq : Nat}, +os: List<&2, U32>, +at: U32, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hv: {S.bbits(Rd.seg(Nat.sub(E, Pq), rs, Pq)) == S.app(St.encp(fs, ps, 0n), T) : List<&2, Bool>}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hw0: {Dc.wfg(fs, [], Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), Lk.Bd(e)) == True{} : Bool}, +hc: {Nat.is_lt(Pk.lenn(St.sem(fs, os)), U32.to_nat((cap + 1024 : U32))) == True{} : Bool}, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == E : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}) -> {U32.to_nat(W3.dend(RUN(fs, rs, q, Pq, os, at))) == B : Nat}:
  W3.DEND(rs, E, T, RUN(fs, rs, q, Pq, os, at), Dc.BL.end(fs, d, hd, h2, rs, hl, n, hn, e, he, h2e, cap, E, hEd, q, 0, 0, Pq, 0n, os, at, hq, {==}, {==}, {==}, hat, 0n, {==}, T, hT, ps, hps, hv, Q, hQ, WF(fs, os, Q, hw0), hne, hO, hc), B, K, pd, hpd, hE, hTl, hT)
