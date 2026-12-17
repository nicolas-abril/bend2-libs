# The drive's invariant (law source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"; deflate's wdv.bend is the model). Between
# requests the drive is DQ{q, ss, base, acc} with q the request after go
# runs k steps from a reader r with gs4's RI at a measure m below k (GOI
# then gives a stopped reader with RI and its stop's facts), the input
# window z's N bytes from I (n, inb), the history G (the bytes of the
# windows shown, newest first; base its length), the windows shown so far
# out's (aokD), the requests at least 32768, and the fuel measure (wacc's
# qm over the input left, plus the output not yet shown) below qm(Q, f);
# or DEnd, and then the drive is ok.
# MW: the input comes in windows of cin = Bd(d) >= 4096 bytes, full unless
# they reach z's end; or all of z is in the first window.
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/window.bend as W
import ../../deflate/proof/wacc.bend as Wc
import ../../u64/u64.bend as U64
import ./gs4.bend as R4
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ./gsf.bend as Gf
import ./gd0.bend as Gd
import ../../deflate/proof/wfill.bend as Wf
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# every window shown holds out's bytes from its base on
def aokD(ws: List<&2, Dr.Wv>, +out: List<&2, U32>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{+w, +t}:
      Bool.and(Dr.win_ok(out, w), aokD(t, out))

# the input windows' mode
def MW(w: Bool, +eof: Bool, +N: Nat, +cin: U32, +d: Nat) -> Data:
  match w:
    case True{}:
      Sigma<&2, &2, {U32.to_nat(cin) == Lk.Bd(d) : Nat}, _ =>
      Sigma<&2, &2, {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool}, _ =>
      {Bool.or(eof, Nat.is_eq(Nat.add(16n, N), Lk.Bd(d))) == True{} : Bool}>>
    case False{}:
      {eof == True{} : Bool}

# a live reader, described by Data: at a byte (a member boundary, the
# header scanner, a trailer) or in a member's data (wstep's snapshot)
type AK is Data:
  KT{}
  KH{}
  KF{}
  KS{flg: U32, hp: Rr.Hp}

def akat(+ak: AK) -> Rr.At:
  match ak:
    case KT{}:
      Rr.ATrl{}
    case KH{}:
      Rr.AHdr{}
    case KF{}:
      Rr.AFirst{}
    case KS{+flg, +hp}:
      Rr.AScan{flg, hp}

type RX is Data:
  XB{p: U32, os: List<&2, U32>, pos: U32, crc: U32, cnt: U32, total: U32, from: U32, ak: AK, eof: Bool}
  XM{os: List<&2, U32>, pos: U32, s: Ws.Sp, crc: U32, cnt: U32, total: U32, from: U32, eof: Bool, seen: U32}

# Exported: the reader x describes, on the input window z's N bytes from I
def mk(+x: RX, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> Rr.Rd:
  match x:
    case XB{+p, +os, +pos, +crc, +cnt, +total, +from, +ak, +eof}:
      Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, akat(ak), eof, Rr.RGo{}}
    case XM{+os, +pos, +s, +crc, +cnt, +total, +from, +eof, +seen}:
      Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RGo{}}

# what the drive ends with, by the run's mode: read out (KOk), damage
def fin(+KM: R4.Km, +out: List<&2, U32>, v: Dr.Dv) -> Bool:
  match KM:
    case R4.KOk{}:
      Dr.ok(out, v)
    case R4.KNo{}:
      Dr.bad(v)
    case R4.KDm{}:
      Dr.bad(v)
    case R4.KBad{+n0, +c, +s}:
      Dr.bad(v)
    case R4.KHc{}:
      Dr.bad(v)

# Exported: the drive's invariant with f steps of fuel
def GQ(+KM: R4.Km, ds: Dr.Ds, +f: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +cin: U32, +d: Nat, +e: Nat, +lim: U32, +Q: Nat, +w: Bool) -> Data:
  match ds:
    case Dr.DEnd{+acc, st}:
      {fin(KM, out, Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}) == True{} : Bool}
    case Dr.DQ{q, +ss, +base, +acc}:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, RX, x => Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, I => Sigma<&2, &2, Nat, N => Sigma<&2, &2, U32, n => Sigma<&2, &2, Bool, eof => Sigma<&2, &2, U64.U64, inb => Sigma<&2, &2, List<&2, U32>, G =>
      Sigma<&2, &2, {q == Rr.gs_after(Rr.go(k, mk(x, d, z, I, N, n, e), lim), Rr.Gi{inb, zn, cin}) : Rr.Gq}, _ =>
      Sigma<&2, &2, R4.RI(KM, mk(x, d, z, I, N, n, e), d, z, I, N, n, eof, e, lim, Q, G, out, m), _ =>
      Sigma<&2, &2, {Nat.is_lt(m, k) == True{} : Bool}, _ =>
      Sigma<&2, &2, {U32.to_nat(n) == N : Nat}, _ =>
      Sigma<&2, &2, {U64.to_nat(inb) == I : Nat}, _ =>
      Sigma<&2, &2, {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, _ =>
      Sigma<&2, &2, {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, _ =>
      Sigma<&2, &2, {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, _ =>
      Sigma<&2, &2, MW(w, eof, N, cin, d), _ =>
      Sigma<&2, &2, {U64.to_nat(base) == Pk.lenn(G) : Nat}, _ =>
      Sigma<&2, &2, {aokD(acc, out) == True{} : Bool}, _ =>
      Sigma<&2, &2, {Dr.all_ge(ss, 32768) == True{} : Bool}, _ =>
      {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, f)) == True{} : Bool}>>>>>>>>>>>>>>>>>>>>>

# Exported: moved along an equation of drive states
def GQT(+KM: R4.Km, -a: Dr.Ds, -b: Dr.Ds, +eab: {a == b : Dr.Ds}, +f: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +zn: U64.U64, +cin: U32, +d: Nat, +e: Nat, +lim: U32, +Q: Nat, +w: Bool, h: GQ(KM, a, f, z, out, zn, cin, d, e, lim, Q, w)) -> GQ(KM, b, f, z, out, zn, cin, d, e, lim, Q, w):
  %eab : GQ(KM, _, f, z, out, zn, cin, d, e, lim, Q, w)
  h

# Exported: RIn at a byte p: not at the input's end, p within 1024 bytes
# of the window's end
def SNX(+KM: R4.Km, +eof: Bool, +N: Nat, +lim: U32, -A: Array<U32>, +p: U32, +n: U32, -OA: Array<U32>, +pos: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hs: {R4.sok(KM, Rr.RIn{}, eof, N, lim, Rr.at_byte(A, p, n, OA, pos)) == True{} : Bool})
    -> Sigma<&2, &2, {eof == False{} : Bool}, _ => {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}>:
  match eof:
    case True{}:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, {True{} == False{} : Bool}, _ => {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}>, hs)
    case False{}:
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P), 1024n), Nat.is_lt(Nat.sub(N, U32.to_nat(p)), 1024n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.sub(N, v), 1024n), P, U32.to_nat(p), Equal.sym(Nat, U32.to_nat(p), P, hp)), hs)
      ({==}, h1)

# Exported: the room the feed needs (gsf's hR) at a reader byte p within
# 1024 bytes of the window's end, the window at least 4096 bytes
def HRL(+d: Nat, +N: Nat, +p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +h4k: {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool}, +hnear: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(16n, Nat.sub(N, Wf.bS((p - (0 >> 3n) : U32)))), Lk.Bd(d)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(20n, Nat.sub(N, P)), Nat.add(20n, 1024n)), Nat.is_lt(Nat.sub(N, P), 1024n), True{}, Wc.ADDLT(20n, Nat.sub(N, P), 1024n), hnear)
  +h2 = Nt.lelt(Nat.add(20n, Nat.sub(N, P)), 1043n, Lk.Bd(d), h1, Nt.lelt(1043n, 4095n, Lk.Bd(d), {==}, h4k))
  Gf.FN.R(N, p, 0, P, Gd.U0(p, P, hp), hP, Lk.Bd(d), Nt.lt.succ(Nat.add(20n, Nat.sub(N, P)), Lk.Bd(d), h2))

# Exported: the minimum is one of the two
def MIN2(+a: Nat, +b: Nat) -> {Bool.or(Nat.is_eq(Nat.min(a, b), a), Nat.is_eq(Nat.min(a, b), b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      MIN2(x, y)
