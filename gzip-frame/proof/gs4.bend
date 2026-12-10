# The reader's invariant between go's steps (law source_complete;
# gralha-deflate's PROOF-PLAN.md, "Streaming"). Per go run the input window
# (z's N bytes from I, packed at depth d, eof), the output window's depth e
# and limit lim, the history G (the bytes of the windows handed out, newest
# first) and the whole output out are fixed. A live reader (status RGo) is
# at one of five places, each with its facts:
# - RH (AFirst / AHdr): at window byte P, a member boundary: z from I + P
#   is Y, the members still to come (CH: a Gzip, or for AHdr also none,
#   Gz0), out == done ++ orest, the output so far done (os ++ G == done);
# - RS (AScan{flg, h}): the header's rest X then R, the member's data and
#   on (MD<R, o, tl, Q>: gsn's MX's data facts), out == done ++ (o ++ o2),
#   tl's members Gz0<tl, o2>, nothing of o out yet;
# - RM (AMem): wstep's snapshot s with INV over the tail TM(pad, z from B,
#   z) (B the trailer's absolute byte), the member's output so far D (os
#   ++ G == D over done), the CRC register and count D's;
# - RT (ATrl): at window byte P, the trailer of o then tl, the CRC register
#   and count o's, os ++ G == o over done.
# m is the go measure: 3 + (N - P) at a boundary, 2 + (N - P) in the
# scanner, 1 + (N - (B - I)) in a member's data, N - P at its trailer: each
# go step that stays live takes it down.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsn.bend as Gn
import ./gsb.bend as Gb
import ./gsv.bend as Gv
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# the members after one: none (the input's end), or a Gzip
type Gz0<-bytes: List<&2, U32>, -out: List<&2, U32>> is Data:
  GEnd{hb: {bytes == [] : List<&2, U32>}, ho: {out == [] : List<&2, U32>}}
  GMore{g: G.Gzip<bytes, out>}

# the members from a boundary: at the first, a Gzip; later, Gz0
def CH(+first: Bool, +Y: List<&2, U32>, +o: List<&2, U32>) -> Data:
  match first:
    case True{}:
      G.Gzip<Y, o>
    case False{}:
      Gz0<Y, o>

# a member's data and trailer: R's first n0 bytes are its blocks fs (with
# paddings ps) and pad (< 8 bits), decoding to o (bytes); then o's trailer,
# then tl (gsn's MX's last fields)
type MD<-R: List<&2, U32>, -o: List<&2, U32>, -tl: List<&2, U32>, -Q: Nat> is Data:
  MD{n0: Nat, pad: List<&2, Bool>, hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, hne: {Dc.isnilF(fs) == False{} : Bool}, hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : List<&2, U32>}, hob: {Sp.is_bytes(o) == True{} : Bool}, htl: {List.drop(&2, U32, R, n0) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}}

# the output window: os (newest first) of pos bytes, at most lim, holding
# the history's last Q bytes once there is history
def OW(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +Q: Nat) -> Data:
  Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, _ =>
  {Wh.gok(os, G, Q) == False{} : Bool}>>

# AFirst / AHdr
def RH(-zz: Wn.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, P => Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, List<&2, U32>, done => Sigma<&2, &2, List<&2, U32>, Y => Sigma<&2, &2, List<&2, U32>, orest =>
  Sigma<&2, &2, {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz}, _ =>
  Sigma<&2, &2, {from == pos : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(p) == P : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(N, P) == False{} : Bool}, _ =>
  Sigma<&2, &2, OW(os, pos, G, lim, Q), _ =>
  Sigma<&2, &2, {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, orest) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {List.drop(&2, U32, z, Nat.add(I, P)) == Y : List<&2, U32>}, _ =>
  Sigma<&2, &2, CH(first, Y, orest), _ =>
  {m == Nat.add(3n, Nat.sub(N, P)) : Nat}>>>>>>>>>>>>>>>>

# AScan{flg, h}
def RS(-zz: Wn.Wz, +from: U32, +flg: U32, +h: Rr.Hp, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, P => Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, List<&2, U32>, done =>
  Sigma<&2, &2, List<&2, U32>, X => Sigma<&2, &2, List<&2, U32>, R => Sigma<&2, &2, List<&2, U32>, o => Sigma<&2, &2, List<&2, U32>, tl => Sigma<&2, &2, List<&2, U32>, o2 =>
  Sigma<&2, &2, {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz}, _ =>
  Sigma<&2, &2, {from == pos : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(p) == P : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(N, P) == False{} : Bool}, _ =>
  Sigma<&2, &2, OW(os, pos, G, lim, Q), _ =>
  Sigma<&2, &2, {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Sp.is_bytes(X) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, _ =>
  Sigma<&2, &2, MD<R, o, tl, Q>, _ =>
  Sigma<&2, &2, Gz0<tl, o2>, _ =>
  {m == Nat.add(2n, Nat.sub(N, P)) : Nat}>>>>>>>>>>>>>>>>>>>>>>>

# the status a run's stop gives
def ks(+k: Ws.Sk) -> Rr.Rs:
  match k:
    case Ws.KL{}:
      Rr.RGo{}
    case Ws.KF{}:
      Rr.RFull{}
    case Ws.KI{}:
      Rr.RIn{}

# not damage
def gst(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case Rr.RFull{}:
      True{}
    case Rr.RIn{}:
      True{}
    case Rr.RDone{}:
      True{}
    case Rr.RBadCrc{}:
      False{}
    case Rr.RBadSize{}:
      False{}
    case Rr.RBadData{}:
      False{}

# AMem (the snapshot's stop k: KL live, KF the window full, KI the input
# short)
def RM(-zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, Ws.Sp, s => Sigma<&2, &2, List<&2, U32>, done => Sigma<&2, &2, List<&2, U32>, D =>
  Sigma<&2, &2, List<&2, U32>, o => Sigma<&2, &2, List<&2, U32>, tl => Sigma<&2, &2, List<&2, U32>, o2 => Sigma<&2, &2, List<&2, Bool>, pad => Sigma<&2, &2, Nat, B =>
  Sigma<&2, &2, Ws.Sk, k =>
  Sigma<&2, &2, {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k) : Wn.Wz}, _ =>
  Sigma<&2, &2, {ks(k) == st : Rr.Rs}, _ =>
  Sigma<&2, &2, {from == pos : U32}, _ =>
  Sigma<&2, &2, OW(os, pos, G, lim, Q), _ =>
  Sigma<&2, &2, Ws.INV(8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), _ =>
  Sigma<&2, &2, {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(B, I) == False{} : Bool}, _ =>
  Sigma<&2, &2, {List.drop(&2, U32, z, B) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Sp.is_bytes(o) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {crc == Crc32.list(0, D) : U32}, _ =>
  Sigma<&2, &2, {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, Gz0<tl, o2>, _ =>
  {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}>>>>>>>>>>>>>>>>>>>>>>>>>>>

# ATrl
def RT(-zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, P => Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, List<&2, U32>, done =>
  Sigma<&2, &2, List<&2, U32>, o => Sigma<&2, &2, List<&2, U32>, tl => Sigma<&2, &2, List<&2, U32>, o2 =>
  Sigma<&2, &2, {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz}, _ =>
  Sigma<&2, &2, {from == pos : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(p) == P : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(N, P) == False{} : Bool}, _ =>
  Sigma<&2, &2, OW(os, pos, G, lim, Q), _ =>
  Sigma<&2, &2, {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {crc == Crc32.list(0, o) : U32}, _ =>
  Sigma<&2, &2, {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, _ =>
  Sigma<&2, &2, {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Sp.is_bytes(o) == True{} : Bool}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, Gz0<tl, o2>, _ =>
  {m == Nat.sub(N, P) : Nat}>>>>>>>>>>>>>>>>>>>>

# by the reader's place
def RA(at: Rr.At, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match at:
    case Rr.AMem{}:
      RM(zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.ATrl{}:
      RT(zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.AHdr{}:
      RH(zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.AFirst{}:
      RH(zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.AScan{+flg, +hp}:
      RS(zz, from, flg, hp, d, z, I, N, n, e, lim, Q, G, out, m)

# Exported: the reader's invariant in the window (any status but damage;
# go steps while it is RGo)
def RI(r: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      Sigma<&2, &2, {eof2 == eof : Bool}, _ =>
      Sigma<&2, &2, {gst(st) == True{} : Bool}, _ =>
      RA(at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)>>

# a live step takes the measure down
def mok(st: Rr.Rs, +m2: Nat, +m: Nat) -> Bool:
  match st:
    case Rr.RGo{}:
      Nat.is_lt(m2, m)
    case _:
      True{}

# Exported: what a step gives: the invariant, the measure down if live
def SR(r: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      Sigma<&2, &2, Nat, m2 =>
      Sigma<&2, &2, RI(Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m2), _ =>
      {mok(st, m2, m) == True{} : Bool}>>

# moved along an equation of readers
def SRT(-a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: SR(a, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SR(b, d, z, I, N, n, eof, e, lim, Q, G, out, m):
  %eab : SR(_, d, z, I, N, n, eof, e, lim, Q, G, out, m)
  h
