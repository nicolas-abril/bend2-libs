# The drive's step at a member's trailer cut by the window (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). Generated
# by gen_gd2.py. From gd1's GQ, go stopped (gs0's GOI) with the reader at a
# trailer asking for input (gs4's RT, sok: not the input's end, within
# 1024 bytes of the window's end): gd0's FEQ slides and fills the window;
# the reader is RT again on the new window, at the same input byte, and GQ
# holds with one step less fuel (the input left fell by K >= 1: gsf's G.*).
# Small facts: LT8/SL8 (the measure below n + 8), ORT, EQA, MWC/MWG (the
# fill keeps the window mode: it reaches z's end or fills the window),
# FL2 (the fuel measure falls).
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wdv.bend as Wv
import ../../deflate/proof/stream.bend as St
import ../../u64/u64.bend as U64
import ../../crc32/crc32.bend as Crc32
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsf.bend as Gf
import ./gs4.bend as R4
import ./gd0.bend as Gd
import ./gd1.bend as Gq
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

def LT8(x: Nat) -> {Nat.is_lt(x, Nat.add(x, 8n)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+k:
      LT8(k)

# Exported: N - P is below N + 8
def SL8(A: Nat, B: Nat) -> {Nat.is_lt(Nat.sub(A, B), Nat.add(A, 8n)) == True{} : Bool}:
  match A B:
    case 0n B:
      {==}
    case 1n+(+a) 0n:
      LT8(1n+a)
    case 1n+(+a) 1n+(+b):
      Nt.lt.succ(Nat.sub(a, b), Nat.add(a, 8n), SL8(a, b))

def ORT(+b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# A + K == Z from K == Z - A, A <= Z
def EQA(+A: Nat, +K: Nat, +Z: Nat, +hA: {Nat.is_lt(Z, A) == False{} : Bool}, +h: {Nat.is_eq(K, Nat.sub(Z, A)) == True{} : Bool}) -> {Nat.is_eq(Nat.add(A, K), Z) == True{} : Bool}:
  +eK = Pk.eq.true(K, Nat.sub(Z, A), h)
  Wc.NEQ(Nat.add(A, K), Z, Z, Equal.trans(Nat, Nat.add(A, K), Nat.add(A, Nat.sub(Z, A)), Z, Equal.cong(Nat, Nat, v => Nat.add(A, v), K, Nat.sub(Z, A), eK), DM.add_sub(A, Z, hA)), {==})

def MWC(c: Bool, +a: Nat, +b: Nat, +Z: Nat, +C: Nat, +K: Nat, +hc: {Nat.is_eq(K, Nat.sub(Z, Nat.add(a, b))) == c : Bool}, +h: {Bool.or(c, Nat.is_eq(K, Nat.sub(C, Nat.add(16n, b)))) == True{} : Bool}, +hA: {Nat.is_lt(Z, Nat.add(a, b)) == False{} : Bool}, +hC: {Nat.is_lt(C, Nat.add(16n, b)) == False{} : Bool})
    -> {Bool.or(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C)) == True{} : Bool}:
  match c:
    case True{}:
      +h1 = EQA(Nat.add(a, b), K, Z, hA, hc)
      +h2 = Equal.trans(Bool, Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), Nat.is_eq(Nat.add(Nat.add(a, b), K), Z), True{}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, Z), Nat.add(a, Nat.add(b, K)), Nat.add(Nat.add(a, b), K), Equal.sym(Nat, Nat.add(Nat.add(a, b), K), Nat.add(a, Nat.add(b, K)), Arr.C4.Nat.add_assoc(a, b, K))), h1)
      %Equal.sym(Bool, Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), True{}, h2) : {Bool.or(_, Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C)) == True{} : Bool}
      {==}
    case False{}:
      +h1 = EQA(Nat.add(16n, b), K, C, hC, h)
      +h2 = Equal.trans(Bool, Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C), Nat.is_eq(Nat.add(Nat.add(16n, b), K), C), True{}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, C), Nat.add(16n, Nat.add(b, K)), Nat.add(Nat.add(16n, b), K), Equal.sym(Nat, Nat.add(Nat.add(16n, b), K), Nat.add(16n, Nat.add(b, K)), Arr.C4.Nat.add_assoc(16n, b, K))), h1)
      %Equal.sym(Bool, Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C), True{}, h2) : {Bool.or(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), _) == True{} : Bool}
      ORT(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z))

# Exported: a fill of K = min(input left, room) reaches z's end or fills
# the window
def MWG(+a: Nat, +b: Nat, +Z: Nat, +C: Nat, +K: Nat, +hK: {K == Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))) : Nat}, +hA: {Nat.is_lt(Z, Nat.add(a, b)) == False{} : Bool}, +hC: {Nat.is_lt(C, Nat.add(16n, b)) == False{} : Bool})
    -> {Bool.or(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C)) == True{} : Bool}:
  +m = Gq.MIN2(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b)))
  +h = Equal.trans(Bool, Bool.or(Nat.is_eq(K, Nat.sub(Z, Nat.add(a, b))), Nat.is_eq(K, Nat.sub(C, Nat.add(16n, b)))), Bool.or(Nat.is_eq(Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))), Nat.sub(Z, Nat.add(a, b))), Nat.is_eq(Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))), Nat.sub(C, Nat.add(16n, b)))), True{}, Equal.cong(Nat, Bool, v => Bool.or(Nat.is_eq(v, Nat.sub(Z, Nat.add(a, b))), Nat.is_eq(v, Nat.sub(C, Nat.add(16n, b)))), K, Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))), hK), m)
  MWC(Nat.is_eq(K, Nat.sub(Z, Nat.add(a, b))), a, b, Z, C, K, {==}, h, hA, hC)

# Exported: the fuel measure falls by a fill of K >= 1
def FL2(+Q: Nat, +Z: Nat, +A: Nat, +K: Nat, +Y: Nat, +p: Nat, +hK1: {Nat.is_lt(0n, K) == True{} : Bool}, +hz2: {Nat.is_lt(Z, Nat.add(A, K)) == False{} : Bool}, +hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Z, A)), Y), Wc.qm(Q, 1n+p)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Z, Nat.add(A, K))), Y), Wc.qm(Q, p)) == True{} : Bool}:
  Wc.FUELA(Q, Wc.qm(Q, Nat.sub(Z, A)), Wc.qm(Q, Nat.sub(Z, Nat.add(A, K))), Y, Wc.qm(Q, p), Wc.QML(Q, Nat.sub(Z, Nat.add(A, K)), Nat.sub(Z, A), Wv.SUBLT2(Z, A, K, hK1, hz2)), hf)


# The trailer's step, its facts taken apart (eof False, the window mode w)
def DRT.b(+KM: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +w: Bool, +p0: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +G: List<&2, U32>, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mw: Gq.MW(w, eof, N, cin, d), +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hacc: {Gq.aokD(acc, out) == True{} : Bool}, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, 1n+p0)) == True{} : Bool}, +hcB: {U32.to_nat(cin) == Lk.Bd(d) : Nat}, +h4k: {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool}, +hE0: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool},
    +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +crc: U32, +cnt: U32, +total: U32, +from: U32,
    +hfrom: {from == pos : U32}, +hp: {U32.to_nat(p) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hnear: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool})
    -> Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, Rr.ATrl{}, False{}, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, True{}):
  +hu = Gd.U0(p, P, hp)
  +hR = Gq.HRL(d, N, p, P, hp, hP, h4k, hnear)
  +E = Gd.FEQ(d, hd, hd2, z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, p, P, hp, hP, cin, hcB, hN, Arr.AR.toArr(Pk.packr(e, os)), pos, crc, cnt, total, from, Rr.ATrl{}, ss, base, acc, lim, hR)
  +hn2 = Gf.G.n2(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR)
  +hm2 = Equal.trans(Bool, Nat.is_lt(Nat.sub(Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32)))), Nat.add(U32.to_nat((Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32)), 8n)), Nat.is_lt(Nat.sub(Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32)))), Nat.add(Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), 8n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.sub(Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32)))), Nat.add(v, 8n)), U32.to_nat((Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32)), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), hn2), SL8(Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32)))))
  +hp2 = Gf.RPU(p, P, hp, 0, P, hu, Pk.lt.irrefl(P))
  +hPN2 = Gf.P2U(N, p, P, hp, 0, P, hu, Pk.lt.irrefl(P), hP, Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))
  +hY2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32))))), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl), Equal.cong(Nat, List<&2, U32>, v => List.drop(&2, U32, z, v), Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32)))), Nat.add(I, P), Gf.EVU(I, p, P, hp, 0, P, hu, Pk.lt.irrefl(P))), hY)
  +hsum = Gf.G.sum(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR)
  +hz2 = Wf.RWR(Pk.lenn(z), Nat.add(Nat.add(I, N), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), False{}, Equal.sym(Nat, Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Nat.add(Nat.add(I, N), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), hsum), Gf.G.zI2(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR))
  +hf2 = FL2(Q, Pk.lenn(z), Nat.add(I, N), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin), Nat.sub(Pk.lenn(out), Pk.lenn(G)), p0, Gf.G.K1(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR), hz2, hf)
  +hf3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, p0)), Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, N), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, p0)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), v)), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, p0)), Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Nat.add(Nat.add(I, N), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), hsum), hf2)
  +hA = Nt.le.nlt(Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32)))), Pk.lenn(z), Nt.lt.succ(Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32)))), Pk.lenn(z), Gf.G.lt0(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP)))
  +hC = Nt.le.nlt(Nat.add(16n, Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32)))), Lk.Bd(d), Nt.lt.succ(Nat.add(16n, Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32)))), Lk.Bd(d), hR))
  +hor = MWG(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Pk.lenn(z), Lk.Bd(d), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin), Gf.G.eK(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR), hA, hC)
  +he2 = Gf.G.eof(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR)
  +hor2 = Equal.trans(Bool, Bool.or(U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn), Nat.is_eq(Nat.add(16n, Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Lk.Bd(d))), Bool.or(Nat.is_eq(Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Pk.lenn(z)), Nat.is_eq(Nat.add(16n, Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Lk.Bd(d))), True{}, Equal.cong(Bool, Bool, v => Bool.or(v, Nat.is_eq(Nat.add(16n, Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Lk.Bd(d))), U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn), Nat.is_eq(Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Pk.lenn(z)), he2), hor)
  Gq.GQT(KM, Dr.DQ{Rr.gs_after(Rr.go(Nat.add(U32.to_nat((Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32)), 8n), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)))), (p - Wf.fsw((p - (0 >> 3n) : U32)) : U32), (Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32), Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, Rr.ATrl{}, U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn), Rr.RGo{}}, lim), Rr.Gi{Wf.gi1(inb, (p - (0 >> 3n) : U32)), zn, cin}), ss, base, acc}, Dr.dstep(lim, Rr.gs_after(Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, Rr.ATrl{}, False{}, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), Equal.sym(Dr.Ds, Dr.dstep(lim, Rr.gs_after(Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, Rr.ATrl{}, False{}, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), Dr.DQ{Rr.gs_after(Rr.go(Nat.add(U32.to_nat((Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32)), 8n), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)))), (p - Wf.fsw((p - (0 >> 3n) : U32)) : U32), (Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32), Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, Rr.ATrl{}, U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn), Rr.RGo{}}, lim), Rr.Gi{Wf.gi1(inb, (p - (0 >> 3n) : U32)), zn, cin}), ss, base, acc}, E), p0, z, out, zn, cin, d, e, lim, Q, True{},
    (Nat.add(U32.to_nat((Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32)), 8n), (Gq.XB{(p - Wf.fsw((p - (0 >> 3n) : U32)) : U32), os, pos, crc, cnt, total, from, Gq.KT{}, U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn)}, (Nat.sub(Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32)))), (Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), (Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin)), ((Wf.fn1(n, (p - (0 >> 3n) : U32)) + Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin) : U32), (U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn), (Wf.gi1(inb, (p - (0 >> 3n) : U32)), (G, ({==}, (({==}, ({==}, (Nat.sub(P, Wf.bS((p - (0 >> 3n) : U32))), ((p - Wf.fsw((p - (0 >> 3n) : U32)) : U32), (os, (pos, (done, (o, (tl, (o2, ({==}, (hfrom, (hp2, (hPN2, (ow, (hD, (hc, (hk, (hY2, (hob, (hout, (gz, {==})))))))))))))))))))))), (hm2, (hn2, (Gf.G.gi1(z, I, N, hzI, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP), (Gf.G.zI2(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR), (Equal.sym(Bool, U64.eq(U64.add_u32(Wf.goff(inb, n, (p - (0 >> 3n) : U32)), Gf.gk(zn, inb, n, (p - (0 >> 3n) : U32), cin)), zn), Nat.is_eq(Nat.add(Nat.add(I, Wf.bS((p - (0 >> 3n) : U32))), Nat.add(Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32))), Gf.gK(zn, inb, n, (p - (0 >> 3n) : U32), cin))), Pk.lenn(z)), he2), (Gf.G.C2(z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, (p - (0 >> 3n) : U32), P, hu, hP, cin, Lk.Bd(d), hcB, hR), ((hcB, (h4k, hor2)), (hb, (hacc, (hss, hf3))))))))))))))))))))))

# Exported: a stop's facts about the reader moved along zz == A
def SOKR(+KM: R4.Km, -st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: Wn.Wz, -A: Wn.Wz, +hzz: {zz == A : Wn.Wz}, +hs: {R4.sok(KM, st, eof, N, lim, zz) == True{} : Bool}) -> {R4.sok(KM, st, eof, N, lim, A) == True{} : Bool}:
  %hzz : {R4.sok(KM, st, eof, N, lim, _) == True{} : Bool}
  hs

# the step with the stop's facts (window mode)
def DRT.v(+KM: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +p0: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +G: List<&2, U32>, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mw: Gq.MW(True{},  eof, N, cin, d), +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hacc: {Gq.aokD(acc, out) == True{} : Bool}, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, 1n+p0)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32,
    +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hzz: {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz},
    +hfrom: {from == pos : U32}, +hp: {U32.to_nat(p) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hcB: {U32.to_nat(cin) == Lk.Bd(d) : Nat}, +h4k: {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool},
    sx: Sigma<&2, &2, {eof == False{} : Bool}, _ => {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}>)
    -> Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, Rr.ATrl{}, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, True{}):
  match sx:
    case (+hef, +hnear):
      +hE0 = Equal.trans(Bool, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), eof, False{}, hE, hef)
      %Equal.sym(Wn.Wz, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), hzz) : Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{_, crc, cnt, total, from, Rr.ATrl{}, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, True{})
      %Equal.sym(Bool, eof, False{}, hef) : Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, Rr.ATrl{}, _, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, True{})
      DRT.b(KM, z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q, True{}, p0, ss, base, acc, I, N, n, eof, inb, G, hn, hi, hzI, hE, hN, mw, hb, hacc, hss, hf, hcB, h4k, hE0, P, p, os, pos, done, o, tl, o2, crc, cnt, total, from, hfrom, hp, hP, ow, hD, hc, hk, hY, hob, hout, gz, hnear)

# the step by the window mode
def DRT.w(+KM: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +w: Bool, +p0: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +G: List<&2, U32>, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mw: Gq.MW(w, eof, N, cin, d), +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hacc: {Gq.aokD(acc, out) == True{} : Bool}, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, 1n+p0)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hs: {R4.sok(KM, Rr.RIn{}, eof, N, lim, zz) == True{} : Bool},
    +P: Nat, +p: U32, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hzz: {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz},
    +hfrom: {from == pos : U32}, +hp: {U32.to_nat(p) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2))
    -> Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, Rr.ATrl{}, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, w):
  match w:
    case False{}:
      +h1 = Equal.trans(Bool, R4.sok(KM, Rr.RIn{}, True{}, N, lim, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos)), R4.sok(KM, Rr.RIn{}, eof, N, lim, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos)), True{}, Equal.cong(Bool, Bool, b => R4.sok(KM, Rr.RIn{}, b, N, lim, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos)), True{}, eof, Equal.sym(Bool, eof, True{}, mw)), SOKR(KM, Rr.RIn{}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), hzz, hs))
      Arr.C1.Bool.clash.ft(Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, Rr.ATrl{}, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, False{}), h1)
    case True{}:
      match mw:
        case (+hcB, +m1):
          match m1:
            case (+h4k, +hor):
              DRT.v(KM, z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q, p0, ss, base, acc, I, N, n, eof, inb, G, hn, hi, hzI, hE, hN, mw, hb, hacc, hss, hf, zz, crc, cnt, total, from, P, p, os, pos, done, o, tl, o2, hzz, hfrom, hp, hP, ow, hD, hc, hk, hY, hob, hout, gz, hcB, h4k, Gq.SNX(KM, eof, N, lim, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos, P, hp, SOKR(KM, Rr.RIn{}, eof, N, lim, zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), hzz, hs)))

# Exported: the drive's step from go stopped at a trailer asking for input
def DRT(+KM: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +w: Bool, +p0: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +G: List<&2, U32>, +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mw: Gq.MW(w, eof, N, cin, d), +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hacc: {Gq.aokD(acc, out) == True{} : Bool}, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, 1n+p0)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, +h: R4.RT(KM, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m), +hs: {R4.sok(KM, Rr.RIn{}, eof, N, lim, zz) == True{} : Bool})
    -> Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, Rr.ATrl{}, eof, Rr.RIn{}}, Rr.Gi{inb, zn, cin}), z, ss, base, acc), p0, z, out, zn, cin, d, e, lim, Q, w):
  match h:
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
                        case (+o, q5):
                          match q5:
                            case (+tl, q6):
                              match q6:
                                case (+o2, q7):
                                  match q7:
                                    case (+hzz, q8):
                                      match q8:
                                        case (+hfrom, q9):
                                          match q9:
                                            case (+hp, q10):
                                              match q10:
                                                case (+hP, q11):
                                                  match q11:
                                                    case (+ow, q12):
                                                      match q12:
                                                        case (+hD, q13):
                                                          match q13:
                                                            case (+hc, q14):
                                                              match q14:
                                                                case (+hk, q15):
                                                                  match q15:
                                                                    case (+hY, q16):
                                                                      match q16:
                                                                        case (+hob, q17):
                                                                          match q17:
                                                                            case (+hout, q18):
                                                                              match q18:
                                                                                case (+gz, +hm):
                                                                                  DRT.w(KM, z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q, w, p0, ss, base, acc, I, N, n, eof, inb, G, hn, hi, hzI, hE, hN, mw, hb, hacc, hss, hf, zz, crc, cnt, total, from, hs, P, p, os, pos, done, o, tl, o2, hzz, hfrom, hp, hP, ow, hD, hc, hk, hY, hob, hout, gz)
