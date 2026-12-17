# The reader's step in a member's header scanner, with the invariant
# (law source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). From
# gs4's RS (AScan{flg, h} at window byte P, the header's rest X then the
# member's data R): with X in the window and the input's end there (SC.m)
# or 1024 bytes after X (SC.f), st_scan goes into the member's deflate data
# (gs1's MS.t / MS.f) and the reader is at RM (k = KL, D = [], the trailer
# at B = I + ((P + |X|) + n0); MRM, the measure from 2 + (N - P) to
# 1 + (N - (B - I))); with X in the window but fewer than 1024 bytes after
# it, more input with the scanner at X's end in phase HEnd (SC.r, gsq's
# SQ.r: RS with X = []); with X cut by the window, more input with the
# scanner at N in the phase of X's bytes there (SC.k, gsq's SQ.c and
# SQ.k1-k5: RS with X's rest). SCN: by RS's facts.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gch4.bend as H4
import ./gsj.bend as Gj
import ./gsb.bend as Gb
import ./gsp.bend as Gp
import ./gsq.bend as Gq
import ./gq0.bend as Gq0
import ./gsv.bend as Gv
import ./ghs.bend as Gs
import ./ghw.bend as Gw
import ./gsx.bend as Gx
import ./gzw1.bend as W1
import ./gs1.bend as Gs1
import ./gs4.bend as R4
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/top0.bend as T0
import ../../deflate/proof/cs1.bend as C1
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# A member's data facts into RM
# -----------------------------

# a trailer's 8 bytes then tl have at least 64 bits
def H64(+c: U32, +s: U32, +tl: List<&2, U32>) -> {Nat.is_lt(S.blen(S.bbits(BL.app(Gj.T8(c, s), tl))), 64n) == False{} : Bool}:
  +Y = S.blen(S.bbits(tl))
  +e = Equal.trans(Nat, S.blen(S.bbits(BL.app(Gj.T8(c, s), tl))), S.blen(S.app(S.bbits(Gj.T8(c, s)), S.bbits(tl))), Nat.add(64n, Y),
    Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(BL.app(Gj.T8(c, s), tl)), S.app(S.bbits(Gj.T8(c, s)), S.bbits(tl)), H4.bb.app(Gj.T8(c, s), tl)),
    Ta.blen.app(S.bbits(Gj.T8(c, s)), S.bbits(tl)))
  Wf.RWL(S.blen(S.bbits(BL.app(Gj.T8(c, s), tl))), Nat.add(64n, Y), 64n, False{}, e, Nt.le.nlt(64n, Nat.add(64n, Y), Nt.le.addr(64n, Y)))

# z from B is a trailer and on: B <= |z|
def HBZ(+z: List<&2, U32>, +B: Nat, +c: U32, +s: U32, +tl: List<&2, U32>, +h: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(c, s), tl) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}:
  +h1 = Wf.RWL(Nat.sub(Pk.lenn(z), B), Pk.lenn(BL.app(Gj.T8(c, s), tl)), 1n, False{},
    Equal.trans(Nat, Nat.sub(Pk.lenn(z), B), Pk.lenn(List.drop(&2, U32, z, B)), Pk.lenn(BL.app(Gj.T8(c, s), tl)), Equal.sym(Nat, Pk.lenn(List.drop(&2, U32, z, B)), Nat.sub(Pk.lenn(z), B), Wp.dlen(z, B)),
      Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), List.drop(&2, U32, z, B), BL.app(Gj.T8(c, s), tl), h)), {==})
  Nt.le.nlt(B, Pk.lenn(z), Wh.subM(Pk.lenn(z), B, 1n, h1, {==}))

# z from I + (Qt + n0) is R from n0, when z from I + Qt is R
def DRB(+z: List<&2, U32>, +I: Nat, +Qt: Nat, +n0: Nat, +R: List<&2, U32>, +hr: {List.drop(&2, U32, z, Nat.add(I, Qt)) == R : List<&2, U32>}) -> {List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))) == List.drop(&2, U32, R, n0) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))), List.drop(&2, U32, z, Nat.add(Nat.add(I, Qt), n0)), List.drop(&2, U32, R, n0),
    Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, z, k), Nat.add(I, Nat.add(Qt, n0)), Nat.add(Nat.add(I, Qt), n0), Equal.sym(Nat, Nat.add(Nat.add(I, Qt), n0), Nat.add(I, Nat.add(Qt, n0)), Arr.C4.Nat.add_assoc(I, Qt, n0))),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(Nat.add(I, Qt), n0)), List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, Qt)), n0), List.drop(&2, U32, R, n0),
      Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, Qt)), n0), List.drop(&2, U32, z, Nat.add(Nat.add(I, Qt), n0)), Wp.ddrop(z, Nat.add(I, Qt), n0)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, n0), List.drop(&2, U32, z, Nat.add(I, Qt)), R, hr)))

# INV moved along the bytes after the stream
def INVT(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, -a: List<&2, U32>, -b: List<&2, U32>, +eab: {a == b : List<&2, U32>}, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, h: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, a, z), Q, F, G, os, pos, s)) -> Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, b, z), Q, F, G, os, pos, s):
  %eab : Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, _, z), Q, F, G, os, pos, s)
  h

# Exported: a member's blocks over the output so far (done): o lands on it
def SF(fs: List<&2, St.Fb>, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +o: List<&2, U32>, +hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : List<&2, U32>}, +os: List<&2, U32>, +G: List<&2, U32>, +done: List<&2, U32>, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}) -> {St.sem(fs, Lk.lapp(os, G)) == St.onto(o, St.onto(done, [])) : List<&2, U32>}:
  +H = St.onto(done, [])
  +s1 = Equal.cong(List<&2, U32>, List<&2, U32>, l => St.sem(fs, l), Lk.lapp(os, G), H, hD0)
  +s2 = W1.sem.app(fs, St.onto([], []), H, Q, hwf)
  +s3 = Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, H), St.sem(fs, St.onto([], [])), St.onto(o, []), hsem)
  +s4 = Equal.trans(List<&2, U32>, Lk.lapp(St.onto(o, []), H), St.onto(St.onto(St.onto(o, []), []), H), St.onto(o, H),
    Equal.sym(List<&2, U32>, St.onto(St.onto(St.onto(o, []), []), H), Lk.lapp(St.onto(o, []), H), Gx.OO(St.onto(o, []), [], H)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, H), St.onto(St.onto(o, []), []), o, Gx.REV2(o)))
  Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(os, G)), St.sem(fs, H), St.onto(o, H), s1,
    Equal.trans(List<&2, U32>, St.sem(fs, H), Lk.lapp(St.sem(fs, St.onto([], [])), H), St.onto(o, H), s2,
      Equal.trans(List<&2, U32>, Lk.lapp(St.sem(fs, St.onto([], [])), H), Lk.lapp(St.onto(o, []), H), St.onto(o, H), s3, s4)))

# Exported: N - A <= N - P when P <= A
def ML(+N: Nat, +P: Nat, +A: Nat, +hPA: {Nat.is_lt(A, P) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(N, A), 1n+Nat.sub(N, P)) == True{} : Bool}:
  +K = Nat.sub(A, P)
  +e1 = Equal.trans(Nat, Nat.sub(N, A), Nat.sub(N, Nat.add(P, K)), Nat.sub(Nat.sub(N, P), K),
    Equal.cong(Nat, Nat, v => Nat.sub(N, v), A, Nat.add(P, K), Equal.sym(Nat, Nat.add(P, K), A, Arr.V.Sub.back(A, P, hPA))),
    Equal.sym(Nat, Nat.sub(Nat.sub(N, P), K), Nat.sub(N, Nat.add(P, K)), Dc.sub.sub(N, P, K)))
  Nt.le.rw(Nat.sub(N, A), Nat.sub(Nat.sub(N, P), K), Nat.sub(N, P), e1, Nt.nlt.le(Nat.sub(Nat.sub(N, P), K), Nat.sub(N, P), T0.sub.le(Nat.sub(N, P), K)))

# Exported: a member's deflate data entered (wstep's start snapshot, INV
# over the bytes after its stream R from n0): RM with D = [], the trailer
# at B = I + (Qt + n0)
def MRM(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool},
    +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2),
    +Qt: Nat, +R: List<&2, U32>, +hr: {List.drop(&2, U32, z, Nat.add(I, Qt)) == R : List<&2, U32>}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hob: {Sp.is_bytes(o) == True{} : Bool}, +htl: {List.drop(&2, U32, R, n0) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +q: U32, +total: U32,
    -r0: Rr.Rd, +heq: {r0 == Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Gp.SHM(q, Qt, fs, ps), Ws.KL{}), 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}} : Rr.Rd}, inv: Ws.INV(Rr.mem_floor(pos, 0), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, R, n0), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Gp.SHM(q, Qt, fs, ps)), +m: Nat, +hmk: {Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m) == True{} : Bool})
    -> R4.SR(KM, r0, d, z, I, N, n, eof, e, lim, Q, G, out, m):
  +eA = DRB(z, I, Qt, n0, R, hr)
  +htlB = Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))), List.drop(&2, U32, R, n0), BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl), eA, htl)
  +hA = Equal.trans(Bool, Nat.is_lt(S.blen(S.bbits(List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))))), 64n), Nat.is_lt(S.blen(S.bbits(BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl))), 64n), False{},
    Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(S.blen(S.bbits(l)), 64n), List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))), BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl), htlB), H64(R4.tc(KM, tl, o), R4.ts(KM, tl, o), tl))
  +hpdB = Equal.trans(Bool, Nat.is_lt(S.blen(pad), 8n), Nat.is_lt(List.length(&2, Bool, pad), 8n), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 8n), S.blen(pad), List.length(&2, Bool, pad), Equal.sym(Nat, List.length(&2, Bool, pad), S.blen(pad), C1.len.eq(pad))), hpd)
  +m2 = Nat.add(1n, Nat.sub(N, Nat.sub(Nat.add(I, Nat.add(Qt, n0)), I)))
  +mk = Nt.lt.rw(m2, Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m, Equal.cong(Nat, Nat, v => Nat.add(1n, Nat.sub(N, v)), Nat.sub(Nat.add(I, Nat.add(Qt, n0)), I), Nat.add(Qt, n0), Arr.V.Sub.add(I, Nat.add(Qt, n0))), hmk)
  R4.SRT(KM, Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Gp.SHM(q, Qt, fs, ps), Ws.KL{}), 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}, r0, Equal.sym(Rr.Rd, r0, Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Gp.SHM(q, Qt, fs, ps), Ws.KL{}), 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}, heq), d, z, I, N, n, eof, e, lim, Q, G, out, m,
    (m2, (({==}, ({==}, (os, (pos, (Gp.SHM(q, Qt, fs, ps), (done, ([], (o, (tl, (o2, (pad, (Nat.add(I, Nat.add(Qt, n0)), (Ws.KL{}, ({==}, ({==}, ({==}, ((hat, (hO, hgk)), (INVT(Rr.mem_floor(pos, 0), z, I, N, eof, pad, List.drop(&2, U32, R, n0), List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))), Equal.sym(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))), List.drop(&2, U32, R, n0), eA), Q, St.onto(o, St.onto(done, [])), G, os, pos, Gp.SHM(q, Qt, fs, ps), inv), (hpdB, (Gb.MT(pad, List.drop(&2, U32, z, Nat.add(I, Nat.add(Qt, n0))), z, hA), (HBZ(z, Nat.add(I, Nat.add(Qt, n0)), R4.tc(KM, tl, o), R4.ts(KM, tl, o), tl, htlB), (Nt.le.nlt(I, Nat.add(I, Nat.add(Qt, n0)), Nt.le.addr(I, Nat.add(Qt, n0))), (htlB, (hob, (hD0, ({==}, ({==}, (hout, (gz, {==}))))))))))))))))))))))))))))), mk)))

# gs1's MQS into MRM
def MRS(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +flg: U32, +h: Rr.Hp, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool},
    +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2),
    +Qt: Nat, +R: List<&2, U32>, +hr: {List.drop(&2, U32, z, Nat.add(I, Qt)) == R : List<&2, U32>}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hob: {Sp.is_bytes(o) == True{} : Bool}, +htl: {List.drop(&2, U32, R, n0) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +total: U32, +crc: U32, +cnt: U32,
    +m: Nat, +hmk: {Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m) == True{} : Bool},
    mq: Gs1.MQS(d, z, I, N, n, p, eof, e, os, pos, total, flg, h, crc, cnt, Qt, R, n0, pad, fs, ps, Q, St.onto(o, St.onto(done, [])), G))
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match mq:
    case (+q, r1):
      match r1:
        case (+heq, r2):
          match r2:
            case (+hq, inv):
              MRM(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, Qt, R, hr, n0, pad, hpd, fs, ps, hob, htl, q, total, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), heq, inv, m, hmk)

# the measure from the scanner to the member's data
def MSC(+N: Nat, +P: Nat, +LX: Nat, +n0: Nat, +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}) -> {Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Nat.add(P, LX), n0))), m) == True{} : Bool}:
  +A = Nat.add(Nat.add(P, LX), n0)
  +hPA = Nt.le.nlt(P, A, Nt.le.trans(P, Nat.add(P, LX), A, Nt.le.addr(P, LX), Nt.le.addr(Nat.add(P, LX), n0)))
  Nt.lt.sub2(Nat.add(1n, Nat.sub(N, A)), m, Nat.add(2n, Nat.sub(N, P)), hm, Nt.lt.add2(1n, 2n, Nat.sub(N, A), Nat.sub(N, P), {==}, ML(N, P, A, hPA)))

# The step's cases
# ----------------

# Exported: X in the window, at the input's end
def SC.m(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +htl: {List.drop(&2, U32, R, n0) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, True{}), d, z, I, N, n, True{}, e, lim, Q, G, out, m):
  +hsF = SF(fs, Q, hwf, o, hsem, os, G, done, hD0)
  MRS(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, True{}, hE, e, lim, Q, G, out, flg, h, p, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, Nat.add(P, Pk.lenn(X)), R, Gs1.RSX(z, I, P, X, R, hY), n0, pad, hpd, fs, ps, hob, htl, total, crc, cnt, m, MSC(N, P, Pk.lenn(X), n0, m, hm),
    Gs1.MS.t(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, St.onto(o, St.onto(done, [])), hsF, total, hX))

# Exported: X and 1024 bytes after it in the window, before the input's end
def SC.f(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hE: {Bool.or(Bool.not(False{}), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +htl: {List.drop(&2, U32, R, n0) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, +hf: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)) == False{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, False{}), d, z, I, N, n, False{}, e, lim, Q, G, out, m):
  +hsF = SF(fs, Q, hwf, o, hsem, os, G, done, hD0)
  MRS(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, False{}, hE, e, lim, Q, G, out, flg, h, p, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, Nat.add(P, Pk.lenn(X)), R, Gs1.RSX(z, I, P, X, R, hY), n0, pad, hpd, fs, ps, hob, htl, total, crc, cnt, m, MSC(N, P, Pk.lenn(X), n0, m, hm),
    Gs1.MS.f(d, hd, h2, z, I, N, n, hn, hzI, hW, hNU, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, St.onto(o, St.onto(done, [])), hsF, total, hf))

# Exported: X in the window but fewer than 1024 bytes after it, before the
# input's end: more input, the scanner at X's end (RS with X = [])
def SC.r(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hE: {Bool.or(Bool.not(False{}), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +md: R4.MD<KM, R, o, tl, Q>, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}, +hr: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)) == True{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, False{}), d, z, I, N, n, False{}, e, lim, Q, G, out, m):
  +E = Gq.SQ.r(d, hd, h2, z, I, N, n, hn, hzI, hW, hNU, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, Arr.AR.toArr(Pk.packr(e, os)), pos, total, hX, hr)
  +sk = R4.SNA(KM, False{}, {==}, H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, Arr.AR.toArr(Pk.packr(e, os)), pos, lim, N, Nat.add(P, Pk.lenn(X)), Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX), R4.SUBK(Nat.add(P, Pk.lenn(X)), N, 1024n, {==}, hr))
  R4.SRT(KM, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, False{}, Rr.RIn{}}, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, False{}), Equal.sym(Rr.Rd, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, False{}), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, False{}, Rr.RIn{}}, E), d, z, I, N, n, False{}, e, lim, Q, G, out, m,
    (Nat.add(2n, Nat.sub(N, Nat.add(P, Pk.lenn(X)))), (({==}, (sk, (Nat.add(P, Pk.lenn(X)), (Lk.posn(X, p), (os, (pos, (done, ([], (R, (o, (tl, (o2, ({==}, ({==}, (Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX), (hX, ((hat, (hO, hgk)), (hD0, (hout, (Gs1.RSX(z, I, P, X, R, hY), ({==}, ({==}, ({==}, ({==}, (R4.TGood{{==}, md, gz}, {==}))))))))))))))))))))))))), {==})))

# the RTF of X's rest after its first K bytes (the scan cut there)
def TFK(+KM: R4.Km, +X: List<&2, U32>, +K: Nat, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +Q: Nat, tf: R4.RTF<KM, X, flg, h, crc, cnt, R, o, tl, o2, Q>)
    -> R4.RTF<KM, List.drop(&2, U32, X, K), flg, Gv.hkh(List.take(&2, U32, X, K), flg, h), Gw.hc1(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt))), R, o, tl, o2, Q>:
  match tf:
    case R4.TGood{+hok, md, gz}:
      R4.TGood{Gq.SQ.k7(X, K, flg, h, crc, cnt, hok), md, gz}
    case R4.TBad{+hk, +hbd}:
      R4.TBad{hk, Gq.SQ.k7v(X, K, flg, h, crc, cnt, False{}, hbd)}

# Exported: X cut by the window: more input, the scanner at N in the phase
# of X's bytes before it (RS with X's rest; the window is not the input's
# end there)
def SC.k(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, tf: R4.RTF<KM, X, flg, h, crc, cnt, R, o, tl, o2, Q>, +hcut: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == True{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  +E = Gq.SQ.c(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, hvh, Arr.AR.toArr(Pk.packr(e, os)), pos, total, eof, hcut)
  +ef = Gq0.WF(z, I, N, eof, Lk.lt.ne(Nat.add(I, N), Pk.lenn(z), Gq.SQ.e(z, I, N, P, hzI, hPN, X, R, hY, hcut)), hE)
  +gs = Equal.trans(Bool, R4.sok(KM, Rr.rin(eof), eof, N, lim, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos)), R4.sok(KM, Rr.RIn{}, False{}, N, lim, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos)), True{}, Equal.cong(Bool, Bool, b => R4.sok(KM, Rr.rin(b), b, N, lim, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos)), eof, False{}, ef), R4.SNA(KM, False{}, {==}, H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos, lim, N, N, Gq.SQ.k5(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hcut), R4.SUBN(N)))
  +mk = Equal.cong(Bool, Bool, b => R4.mok(Rr.rin(b), Nat.add(2n, Nat.sub(N, N)), m), eof, False{}, ef)
  R4.SRT(KM, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), Gw.hc1(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), total, pos, Rr.AScan{flg, Gv.hkh(List.take(&2, U32, X, Nat.sub(N, P)), flg, h)}, eof, Rr.rin(eof)}, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), Gw.hc1(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), total, pos, Rr.AScan{flg, Gv.hkh(List.take(&2, U32, X, Nat.sub(N, P)), flg, h)}, eof, Rr.rin(eof)}, E), d, z, I, N, n, eof, e, lim, Q, G, out, m,
    (Nat.add(2n, Nat.sub(N, N)), (({==}, (gs, R4.RSF(KM, eof, ef, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), pos, flg, Gv.hkh(List.take(&2, U32, X, Nat.sub(N, P)), flg, h), Gw.hc1(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), d, z, I, N, n, e, lim, Q, G, out, Nat.add(2n, Nat.sub(N, N)), (N, (Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), (os, (pos, (done, (List.drop(&2, U32, X, Nat.sub(N, P)), (R, (o, (tl, (o2, ({==}, ({==}, (Gq.SQ.k5(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hcut), (Pk.lt.irrefl(N), ((hat, (hO, hgk)), (hD0, (hout, (Gq.SQ.k1(z, I, N, P, hPN, X, R, hY, hcut), (Gq.SQ.k2(X, Nat.sub(N, P), flg, h, hg), (Gq.SQ.k4(X, Nat.sub(N, P), hb), (Gq.SQ.k3(X, Nat.sub(N, P), flg, h, he), (Gq.SQ.k6(X, Nat.sub(N, P), flg, h, hvh), (TFK(KM, X, Nat.sub(N, P), flg, h, crc, cnt, R, o, tl, o2, Q, tf), {==})))))))))))))))))))))))))), mk)))

# before the input's end, X in the window: by the room after it
def SC.b3(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hE: {Bool.or(Bool.not(False{}), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +md: R4.MD<KM, R, o, tl, Q>, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}, c: Bool, +hc: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)) == c : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, False{}), d, z, I, N, n, False{}, e, lim, Q, G, out, m):
  match md:
    case R4.MD{+n0, +pad, +hpd, +fs, +ps, +hz0, +hps, +hwf, +hne, +hsem, +hob, +htl}:
      match c:
        case True{}:
          SC.r(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, R4.MD{n0, pad, hpd, fs, ps, hz0, hps, hwf, hne, hsem, hob, htl}, gz, m, hm, total, crc, cnt, hvh, hok, hX, hc)
        case False{}:
          SC.f(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, n0, pad, hpd, fs, ps, hz0, hps, hwf, hne, hsem, hob, htl, gz, m, hm, total, crc, cnt, hvh, hok, hc)

# X in the window: by the input's end
def SC.b2(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +md: R4.MD<KM, R, o, tl, Q>, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match eof:
    case True{}:
      match md:
        case R4.MD{+n0, +pad, +hpd, +fs, +ps, +hz0, +hps, +hwf, +hne, +hsem, +hob, +htl}:
          SC.m(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, hE, e, lim, Q, G, out, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, n0, pad, hpd, fs, ps, hz0, hps, hwf, hne, hsem, hob, htl, gz, m, hm, total, crc, cnt, hvh, hok, hX)
    case False{}:
      SC.b3(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, md, gz, m, hm, total, crc, cnt, hvh, hok, hX, Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)), {==})

# by whether X is cut by the window
def SC.b1(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +md: R4.MD<KM, R, o, tl, Q>, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == c : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match c:
    case True{}:
      SC.k(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, m, hm, total, crc, cnt, hvh, R4.TGood{hok, md, gz}, hc)
    case False{}:
      SC.b2(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, md, gz, m, hm, total, crc, cnt, hvh, hok, hc)

# Exported: X whole in the window, its CRC16 flagged bad (law
# source_rejected's BadHcrc, KHc): RBadData at X's end; nothing kept
def SC.bw(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hk: {R4.isbh(KM) == True{} : Bool}, +hbd: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == False{} : Bool}, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  +E = Gq.SQ.wb(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hbd, Arr.AR.toArr(Pk.packr(e, os)), pos, total, eof, hX)
  R4.SRT(KM, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RBadData{}}, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, Arr.AR.toArr(Pk.packr(e, os)), pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RBadData{}}, E), d, z, I, N, n, eof, e, lim, Q, G, out, m,
    (m, (({==}, (R4.IBK(KM, hk), {==})), {==})))

# the CRC16 flagged bad: by whether X is cut by the window (the cut keeps
# the flag: SC.k with TBad)
def SC.bb(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +X: List<&2, U32>, +R: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +hD0: {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hk: {R4.isbh(KM) == True{} : Bool}, +hbd: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == False{} : Bool}, c: Bool, +hc: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == c : Bool})
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match c:
    case True{}:
      SC.k(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, m, hm, total, crc, cnt, hvh, R4.TBad{hk, hbd}, hc)
    case False{}:
      SC.bw(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, m, hm, total, crc, cnt, hvh, hk, hbd, hc)

# Exported: the step at AScan{flg, h} from RS
def SCN(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +flg: U32, +h: Rr.Hp, +m: Nat, hrs: R4.RS(KM, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(KM, Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match hrs:
    case (+P, q0):
      match q0:
        case (+p, q1):
          match q1:
            case (+os, q2):
              match q2:
                case (+pos, q3):
                  match q3:
                    case (+done, q4):
                      match q4:
                        case (+X, q5):
                          match q5:
                            case (+R, q6):
                              match q6:
                                case (+o, q7):
                                  match q7:
                                    case (+tl, q8):
                                      match q8:
                                        case (+o2, q9):
                                          match q9:
                                            case (+ez, q10):
                                              match q10:
                                                case (+ef, q11):
                                                  match q11:
                                                    case (+hp, q12):
                                                      match q12:
                                                        case (+hPN, q13):
                                                          match q13:
                                                            case (+ow, q14):
                                                              match ow:
                                                                case (+hat, ow1):
                                                                  match ow1:
                                                                    case (+hO, +hgk):
                                                                      match q14:
                                                                        case (+hD0, q15):
                                                                          match q15:
                                                                            case (+hout, q16):
                                                                              match q16:
                                                                                case (+hY, q17):
                                                                                  match q17:
                                                                                    case (+hg, q18):
                                                                                      match q18:
                                                                                        case (+hb, q19):
                                                                                          match q19:
                                                                                            case (+he, q20):
                                                                                              match q20:
                                                                                                case (+hvh, q20a):
                                                                                                  match q20a:
                                                                                                    case (+tf, +hm):
                                                                                                      match tf:
                                                                                                        case R4.TGood{+hok, +md, +gz}:
                                                                                                          +Ez = Equal.cong(Wn.Wz, Rr.Rd, x => Rr.step(Rr.AScan{flg, h}, x, crc, cnt, total, from, lim, eof), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez)
                                                                                                          +Ef = Equal.cong(U32, Rr.Rd, x => Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, x, lim, eof), from, pos, ef)
                                                                                                          R4.SRT(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.trans(Rr.Rd, Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof), Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Ez, Ef)), d, z, I, N, n, eof, e, lim, Q, G, out, m,
                                                                                                            SC.b1(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, md, gz, m, hm, total, crc, cnt, hvh, hok, Nat.is_lt(N, Nat.add(P, Pk.lenn(X))), {==}))
                                                                                                        case R4.TBad{+hk, +hbd}:
                                                                                                          +Ez = Equal.cong(Wn.Wz, Rr.Rd, x => Rr.step(Rr.AScan{flg, h}, x, crc, cnt, total, from, lim, eof), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez)
                                                                                                          +Ef = Equal.cong(U32, Rr.Rd, x => Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, x, lim, eof), from, pos, ef)
                                                                                                          R4.SRT(KM, Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Equal.trans(Rr.Rd, Rr.step(Rr.AScan{flg, h}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof), Rr.step(Rr.AScan{flg, h}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, pos, lim, eof), Ez, Ef)), d, z, I, N, n, eof, e, lim, Q, G, out, m,
                                                                                                            SC.bb(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, m, hm, total, crc, cnt, hvh, hk, hbd, Nat.is_lt(N, Nat.add(P, Pk.lenn(X))), {==}))
