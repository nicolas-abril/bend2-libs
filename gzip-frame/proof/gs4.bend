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
#   tl's members Gz0<tl, o2>, nothing of o out yet; h a valid phase and
#   the header CRC16's check, carried from crc and cnt over X (ghs's hcs),
#   flags nothing (RTF's TGood; or, in a run whose damage that is, it
#   flags the member, TBad); a dead status keeps nothing (RSS);
# - RM (AMem{seen}): wstep's snapshot s with INV over the tail TM(pad, z
#   from B, z), at the floor mem_floor(pos, seen) (gmf.bend) (B the trailer's absolute byte), the member's output so far D (os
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
import ./ghs.bend as Gs
import ./ghw.bend as Gw
import ./gzwf.bend as Wf
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/deflate.bend as D
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/weof.bend as We
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# the members after one: none (the input's end), or a Gzip
type Gz0<-bytes: List<&2, U32>, -out: List<&2, U32>> is Data:
  GEnd{hb: {bytes == [] : List<&2, U32>}, ho: {out == [] : List<&2, U32>}}
  GMore{g: G.Gzip<bytes, out>}

# The run's mode K (law source_complete: KOk; law source_rejected: the
# input's damage, G.Damaged's case): KOk, a gzip file; KNo, no bytes; KDm,
# members then stray bytes; KHc, members then a header whose CRC16 is not
# its own; KBad, members then one whose trailer says c, s
# (CRC32, ISIZE) where tail, n bytes long, follows it. The damage is a fact
# of the input, so the mode is one parameter of the whole run: the only
# member whose trailer is not its data's is the one followed by n bytes
type Km is Data:
  KOk{}
  KNo{}
  KDm{}
  KBad{n: Nat, c: U32, s: U32}
  KHc{}

def isok(+K: Km) -> Bool:
  match K:
    case KOk{}:
      True{}
    case KNo{}:
      False{}
    case KDm{}:
      False{}
    case KBad{+n, +c, +s}:
      False{}
    case KHc{}:
      False{}

# whether the member followed by tl is the one with the bad trailer
def tg(+K: Km, +tl: List<&2, U32>) -> Bool:
  match K:
    case KOk{}:
      False{}
    case KNo{}:
      False{}
    case KDm{}:
      False{}
    case KBad{+n, +c, +s}:
      Nat.is_eq(Pk.lenn(tl), n)
    case KHc{}:
      False{}

# the trailer's CRC32 and ISIZE for a member of data o followed by tl
def tc(+K: Km, +tl: List<&2, U32>, +o: List<&2, U32>) -> U32:
  match K:
    case KOk{}:
      G.crc32(o)
    case KNo{}:
      G.crc32(o)
    case KDm{}:
      G.crc32(o)
    case KBad{+n, +c, +s}:
      Rr.pick(Nat.is_eq(Pk.lenn(tl), n), c, G.crc32(o))
    case KHc{}:
      G.crc32(o)

def ts(+K: Km, +tl: List<&2, U32>, +o: List<&2, U32>) -> U32:
  match K:
    case KOk{}:
      U32.from_nat(List.length(&2, U32, o))
    case KNo{}:
      U32.from_nat(List.length(&2, U32, o))
    case KDm{}:
      U32.from_nat(List.length(&2, U32, o))
    case KBad{+n, +c, +s}:
      Rr.pick(Nat.is_eq(Pk.lenn(tl), n), s, U32.from_nat(List.length(&2, U32, o)))
    case KHc{}:
      U32.from_nat(List.length(&2, U32, o))

# Y from a boundary (KDm): members, then t, not a member's start (gzwf's
# hd_ok false: G.Damaged's Stray or BadHeader)
type SY<-Y: List<&2, U32>, -o: List<&2, U32>> is Data:
  SY{t: List<&2, U32>, k: G.Members<Y, o, t>, hne: {List.is_empty(&2, U32, t) == False{} : Bool}, hid: {Wf.hd_ok(t) == False{} : Bool}, hbt: {Sp.is_bytes(t) == True{} : Bool}}

# Y from a boundary (KBad{n, c, s}): members, then the bad member (as
# G.Damaged's BadCheck, its trailer c, s, its tail n bytes long)
type BC<-n: Nat, -c: U32, -s: U32, -Y: List<&2, U32>, -o: List<&2, U32>> is Data:
  BC{o1: List<&2, U32>, rest: List<&2, U32>, k: G.Members<Y, o1, rest>, body: List<&2, U32>, o2: List<&2, U32>, tail: List<&2, U32>, good: G.Member<List.append(&2, U32, body, List.append(&2, U32, G.le32(G.crc32(o2)), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, o2))), tail))), o2, tail>, hr: {rest == List.append(&2, U32, body, List.append(&2, U32, G.le32(c), List.append(&2, U32, G.le32(s), tail))) : List<&2, U32>}, bad: {Bool.and(U32.is_eq(c, G.crc32(o2)), U32.is_eq(s, U32.from_nat(List.length(&2, U32, o2)))) == False{} : Bool}, ho: {o == List.append(&2, U32, o1, o2) : List<&2, U32>}, hn: {Pk.lenn(tail) == n : Nat}}

# Y from a boundary (KHc): members, then t, a header as Member has it
# (its bytes split as gsn's MX splits a member's), FHCRC set, but its CRC16
# c0 c1 not its own (G.Damaged's BadHcrc), then rest
type HB<-Y: List<&2, U32>, -o: List<&2, U32>> is Data:
  HB{t: List<&2, U32>, k: G.Members<Y, o, t>, flg: U32, hfb: {U32.is_lt(flg, 32) == True{} : Bool}, m0: U32, m1: U32, m2: U32, m3: U32, xfl: U32, osb: U32, ex: List<&2, U32>, nm: List<&2, U32>, cm: List<&2, U32>, hbm: {Sp.is_bytes([m0, m1, m2, m3, xfl, osb]) == True{} : Bool}, hbx: {Sp.is_bytes(ex) == True{} : Bool}, hbn: {Sp.is_bytes(nm) == True{} : Bool}, hbc: {Sp.is_bytes(cm) == True{} : Bool}, hx: {G.extra_ok(flg, ex) == True{} : Bool}, hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, hs: {G.flag(flg, 1n) == True{} : Bool}, c0: U32, c1: U32, hb0: {U32.is_lt(c0, 256) == True{} : Bool}, hb1: {U32.is_lt(c1, 256) == True{} : Bool}, hbad: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]) == False{} : Bool}, rest: List<&2, U32>, ht: {t == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))) : List<&2, U32>}}

# the members from a boundary: KOk: at the first, a Gzip; later, Gz0. KNo:
# no bytes (only at the first). KDm, KBad: the damage ahead
def CH(+K: Km, +first: Bool, +Y: List<&2, U32>, +o: List<&2, U32>) -> Data:
  match K:
    case KOk{}:
      match first:
        case True{}:
          G.Gzip<Y, o>
        case False{}:
          Gz0<Y, o>
    case KNo{}:
      match first:
        case True{}:
          {Y == [] : List<&2, U32>}
        case False{}:
          {False{} == True{} : Bool}
    case KDm{}:
      SY<Y, o>
    case KBad{+n, +c, +s}:
      BC<n, c, s, Y, o>
    case KHc{}:
      HB<Y, o>

# after a member of data o: the bad trailer's facts (b: the bad member),
# else the members from the next boundary
def NXB(b: Bool, +n: Nat, +c: U32, +s: U32, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>) -> Data:
  match b:
    case True{}:
      {Bool.and(U32.is_eq(c, G.crc32(o)), U32.is_eq(s, U32.from_nat(List.length(&2, U32, o)))) == False{} : Bool}
    case False{}:
      CH(KBad{n, c, s}, False{}, tl, o2)

def NX(+K: Km, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>) -> Data:
  match K:
    case KOk{}:
      CH(KOk{}, False{}, tl, o2)
    case KNo{}:
      CH(KNo{}, False{}, tl, o2)
    case KDm{}:
      CH(KDm{}, False{}, tl, o2)
    case KBad{+n, +c, +s}:
      NXB(Nat.is_eq(Pk.lenn(tl), n), n, c, s, o, tl, o2)
    case KHc{}:
      CH(KHc{}, False{}, tl, o2)

def TCB(b: Bool, +c: U32, +s: U32, +o: List<&2, U32>, +hb: {b == False{} : Bool}) -> {Gj.T8(Rr.pick(b, c, G.crc32(o)), Rr.pick(b, s, U32.from_nat(List.length(&2, U32, o)))) == Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))) : List<&2, U32>}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({Gj.T8(c, s) == Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))) : List<&2, U32>}, Equal.sym(Bool, True{}, False{}, hb))
    case False{}:
      {==}

# Exported: a good member's trailer is its data's
def TCG(+K: Km, +tl: List<&2, U32>, +o: List<&2, U32>, +h: {tg(K, tl) == False{} : Bool}) -> {Gj.T8(tc(K, tl, o), ts(K, tl, o)) == Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))) : List<&2, U32>}:
  match K:
    case KOk{}:
      {==}
    case KNo{}:
      {==}
    case KDm{}:
      {==}
    case KBad{+n, +c, +s}:
      TCB(Nat.is_eq(Pk.lenn(tl), n), c, s, o, h)
    case KHc{}:
      {==}

def NXGB(b: Bool, +n: Nat, +c: U32, +s: U32, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hb: {b == False{} : Bool}, x: NXB(b, n, c, s, o, tl, o2)) -> CH(KBad{n, c, s}, False{}, tl, o2):
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft(CH(KBad{n, c, s}, False{}, tl, o2), Equal.sym(Bool, True{}, False{}, hb))
    case False{}:
      x

# Exported: after a good member, the members from the next boundary
def NXG(+K: Km, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hg: {tg(K, tl) == False{} : Bool}, x: NX(K, o, tl, o2)) -> CH(K, False{}, tl, o2):
  match K:
    case KOk{}:
      x
    case KNo{}:
      x
    case KDm{}:
      x
    case KBad{+n, +c, +s}:
      NXGB(Nat.is_eq(Pk.lenn(tl), n), n, c, s, o, tl, o2, hg, x)
    case KHc{}:
      x

# Exported: a good member's trailer bytes are SPEC's
def TY(+K: Km, -X: List<&2, U32>, +tl: List<&2, U32>, +o: List<&2, U32>, +hg: {tg(K, tl) == False{} : Bool}, +h: {X == BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl) : List<&2, U32>}) -> {X == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, X, BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl), BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl), h, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, tl), Gj.T8(tc(K, tl, o), ts(K, tl, o)), Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), TCG(K, tl, o, hg)))

# and back
def TYK(+K: Km, -X: List<&2, U32>, +tl: List<&2, U32>, +o: List<&2, U32>, +hg: {tg(K, tl) == False{} : Bool}, +h: {X == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}) -> {X == BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, X, BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl), BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl), h, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, tl), Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), Gj.T8(tc(K, tl, o), ts(K, tl, o)), Equal.sym(List<&2, U32>, Gj.T8(tc(K, tl, o), ts(K, tl, o)), Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), TCG(K, tl, o, hg))))

# a member's data and trailer: R's first n0 bytes are its blocks fs (with
# paddings ps) and pad (< 8 bits), decoding to o (bytes); then o's trailer,
# then tl (gsn's MX's last fields)
type MD<-K: Km, -R: List<&2, U32>, -o: List<&2, U32>, -tl: List<&2, U32>, -Q: Nat> is Data:
  MD{n0: Nat, pad: List<&2, Bool>, hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, hne: {Dc.isnilF(fs) == False{} : Bool}, hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : List<&2, U32>}, hob: {Sp.is_bytes(o) == True{} : Bool}, htl: {List.drop(&2, U32, R, n0) == BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl) : List<&2, U32>}}

# the output window: os (newest first) of pos bytes, at most lim, holding
# the history's last Q bytes once there is history
def OW(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +Q: Nat) -> Data:
  Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, _ =>
  {Wh.gok(os, G, Q) == False{} : Bool}>>

# AFirst / AHdr
def RH(+K: Km, -zz: Wn.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, P => Sigma<&2, &2, U32, p => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, List<&2, U32>, done => Sigma<&2, &2, List<&2, U32>, Y => Sigma<&2, &2, List<&2, U32>, orest =>
  Sigma<&2, &2, {zz == Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos) : Wn.Wz}, _ =>
  Sigma<&2, &2, {from == pos : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(p) == P : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(N, P) == False{} : Bool}, _ =>
  Sigma<&2, &2, OW(os, pos, G, lim, Q), _ =>
  Sigma<&2, &2, {Lk.lapp(os, G) == St.onto(done, []) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, orest) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {List.drop(&2, U32, z, Nat.add(I, P)) == Y : List<&2, U32>}, _ =>
  Sigma<&2, &2, CH(K, first, Y, orest), _ =>
  {m == Nat.add(3n, Nat.sub(N, P)) : Nat}>>>>>>>>>>>>>>>>

# whether the run's damage is a member header's bad CRC16
def isbh(+K: Km) -> Bool:
  match K:
    case KOk{}:
      False{}
    case KNo{}:
      False{}
    case KDm{}:
      False{}
    case KBad{+n, +c, +s}:
      False{}
    case KHc{}:
      True{}

# the scanned header's CRC16 and what follows: a good member (the CRC16
# checks; the data's facts, the members after), or a member whose CRC16
# does not check (only in a run whose damage that is: nothing after it is
# read)
type RTF<-K: Km, -X: List<&2, U32>, -flg: U32, -h: Rr.Hp, -crc: U32, -cnt: U32, -R: List<&2, U32>, -o: List<&2, U32>, -tl: List<&2, U32>, -o2: List<&2, U32>, -Q: Nat> is Data:
  TGood{hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, md: MD<K, R, o, tl, Q>, gz: NX(K, o, tl, o2)}
  TBad{hk: {isbh(K) == True{} : Bool}, hbd: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == False{} : Bool}}

# AScan{flg, h}
def RS(+K: Km, -zz: Wn.Wz, +from: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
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
  Sigma<&2, &2, {Gs.hv(flg, h) == True{} : Bool}, _ =>
  Sigma<&2, &2, RTF<K, X, flg, h, crc, cnt, R, o, tl, o2, Q>, _ =>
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

# What a stop says about the reader (Wz): the output window full (RFull:
# the decoder stopped for room, phase PFull, within 258 bytes of lim), more
# input wanted (RIn: not at the input's end, the reader's byte within 1024
# of the window's end, its bit count below 33), the input read (RDone: at
# the input's end, the reader at the window's end). The drive needs them to
# slide and fill (gsf, gsg)
def isfull(ph: Wn.Ph) -> Bool:
  match ph:
    case Wn.PHead{}:
      False{}
    case Wn.PHuf{hs}:
      False{}
    case Wn.PSto{left}:
      False{}
    case Wn.PEnd{}:
      False{}
    case Wn.PFull{q}:
      True{}
    case Wn.PIn{q}:
      False{}

def wfull(+lim: U32, zz: Wn.Wz) -> Bool:
  match zz:
    case Wn.Wz{br, out, +pos, ph, last}:
      Bool.and(isfull(ph), Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)))

def wnear(+N: Nat, zz: Wn.Wz) -> Bool:
  match zz:
    case Wn.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, +b, n, buf, +bc}:
          Bool.and(Nat.is_lt(U32.to_nat(bc), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat(b)), 1024n))

def wend(+N: Nat, zz: Wn.Wz) -> Bool:
  match zz:
    case Wn.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, +b, n, buf, bc}:
          Nat.is_eq(U32.to_nat(b), N)

# Exported: a status the invariant allows, with its stop's facts
def sok(+K: Km, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, zz: Wn.Wz) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case Rr.RFull{}:
      wfull(lim, zz)
    case Rr.RIn{}:
      Bool.and(Bool.not(eof), wnear(N, zz))
    case Rr.RDone{}:
      Bool.and(isok(K), Bool.and(eof, wend(N, zz)))
    case Rr.RBadCrc{}:
      Bool.not(isok(K))
    case Rr.RBadSize{}:
      Bool.not(isok(K))
    case Rr.RBadData{}:
      Bool.not(isok(K))

# a - b < c from a < b + c
def SUBK(+b: Nat, +a: Nat, +c: Nat, +hc: {Nat.is_lt(0n, c) == True{} : Bool}, +h: {Nat.is_lt(a, Nat.add(b, c)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), c) == True{} : Bool}:
  match b a:
    case 0n 0n:
      h
    case 0n 1n+(+x):
      h
    case 1n+(+y) 0n:
      hc
    case 1n+(+y) 1n+(+x):
      SUBK(y, x, c, hc, h)

# Exported: N - N is small
def SUBN(N: Nat) -> {Nat.is_lt(Nat.sub(N, N), 1024n) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n+k:
      SUBN(k)

# Exported: RIn at a byte p (the reader's bit buffer empty) within 1024
# bytes of the window's end, before the input's end
def SNA(+K: Km, +eof: Bool, +hef: {eof == False{} : Bool}, -A: Array<U32>, +p: U32, +n: U32, -OA: Array<U32>, +pos: U32, +lim: U32, +N: Nat, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +h: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {sok(K, Rr.RIn{}, eof, N, lim, Rr.at_byte(A, p, n, OA, pos)) == True{} : Bool}:
  %Equal.sym(Bool, eof, False{}, hef) : {sok(K, Rr.RIn{}, _, N, lim, Rr.at_byte(A, p, n, OA, pos)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(p), P, hp) : {Nat.is_lt(Nat.sub(N, _), 1024n) == True{} : Bool}
  h

# Exported: RDone at a byte p at the window's end, at the input's end
def SND(+K: Km, +hk: {isok(K) == True{} : Bool}, +eof: Bool, +hef: {eof == True{} : Bool}, -A: Array<U32>, +p: U32, +n: U32, -OA: Array<U32>, +pos: U32, +lim: U32, +N: Nat, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +h: {Nat.is_eq(P, N) == True{} : Bool}) -> {sok(K, Rr.RDone{}, eof, N, lim, Rr.at_byte(A, p, n, OA, pos)) == True{} : Bool}:
  %Equal.sym(Bool, isok(K), True{}, hk) : {Bool.and(_, Bool.and(eof, wend(N, Rr.at_byte(A, p, n, OA, pos)))) == True{} : Bool}
  %Equal.sym(Bool, eof, True{}, hef) : {Bool.and(True{}, Bool.and(_, wend(N, Rr.at_byte(A, p, n, OA, pos)))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(p), P, hp) : {Nat.is_eq(_, N) == True{} : Bool}
  h

# Exported: INV's reader is well formed
def IRI(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +h: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {Hb.rinv(Ws.srd(s)) == True{} : Bool}:
  match h:
    case (+g, +q):
      match g:
        case (+x, +y):
          x

# Exported: RIn in a member's data (wstep's KI stop: kin), the reader's
# facts from rinv
def SKI(+eof: Bool, +N: Nat, +r: Hb.RS, +hri: {Hb.rinv(r) == True{} : Bool}, +kf: {We.kin(eof, N, Hb.rP(r)) == True{} : Bool}) -> {Bool.and(Bool.not(eof), Bool.and(Nat.is_lt(U32.to_nat(Hb.rcnt(r)), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat(Hb.rpos(r))), 1024n))) == True{} : Bool}:
  match eof:
    case True{}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(True{}), Bool.and(Nat.is_lt(U32.to_nat(Hb.rcnt(r)), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat(Hb.rpos(r))), 1024n))) == True{} : Bool}, kf)
    case False{}:
      %Equal.sym(Nat, U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Hb.ri.C(r, hri)) : {Bool.and(Bool.not(False{}), Bool.and(Nat.is_lt(_, 33n), Nat.is_lt(Nat.sub(N, U32.to_nat(Hb.rpos(r))), 1024n))) == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(Hb.rpos(r)), Hb.rP(r), Hb.ri.P(r, hri)) : {Bool.and(Bool.not(False{}), Bool.and(Nat.is_lt(Hb.rC(r), 33n), Nat.is_lt(Nat.sub(N, _), 1024n))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_lt(Hb.rC(r), 33n), True{}, Hb.ri.c33(r, hri)) : {Bool.and(Bool.not(False{}), Bool.and(_, Nat.is_lt(Nat.sub(N, Hb.rP(r)), 1024n))) == True{} : Bool}
      kf

# AMem (the snapshot's stop k: KL live, KF the window full, KI the input
# short)
def RM(+K: Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, U32, pos => Sigma<&2, &2, Ws.Sp, s => Sigma<&2, &2, List<&2, U32>, done => Sigma<&2, &2, List<&2, U32>, D =>
  Sigma<&2, &2, List<&2, U32>, o => Sigma<&2, &2, List<&2, U32>, tl => Sigma<&2, &2, List<&2, U32>, o2 => Sigma<&2, &2, List<&2, Bool>, pad => Sigma<&2, &2, Nat, B =>
  Sigma<&2, &2, Ws.Sk, k =>
  Sigma<&2, &2, {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k) : Wn.Wz}, _ =>
  Sigma<&2, &2, {ks(k) == st : Rr.Rs}, _ =>
  Sigma<&2, &2, {from == pos : U32}, _ =>
  Sigma<&2, &2, OW(os, pos, G, lim, Q), _ =>
  Sigma<&2, &2, Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), _ =>
  Sigma<&2, &2, {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(B, I) == False{} : Bool}, _ =>
  Sigma<&2, &2, {List.drop(&2, U32, z, B) == BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Sp.is_bytes(o) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {crc == Crc32.list(0, D) : U32}, _ =>
  Sigma<&2, &2, {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, NX(K, o, tl, o2), _ =>
  {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}>>>>>>>>>>>>>>>>>>>>>>>>>>>

# ATrl
def RT(+K: Km, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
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
  Sigma<&2, &2, {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(tc(K, tl, o), ts(K, tl, o)), tl) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Sp.is_bytes(o) == True{} : Bool}, _ =>
  Sigma<&2, &2, {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, _ =>
  Sigma<&2, &2, NX(K, o, tl, o2), _ =>
  {m == Nat.sub(N, P) : Nat}>>>>>>>>>>>>>>>>>>>>

# ATrl by the status: the trailer found bad (KBad's member) leaves the
# reader there with its CRC register and count cleared; nothing is kept
def RTS(+K: Km, st: Rr.Rs, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match st:
    case Rr.RGo{}:
      RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RFull{}:
      RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RIn{}:
      RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RDone{}:
      RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RBadCrc{}:
      {True{} == True{} : Bool}
    case Rr.RBadSize{}:
      {True{} == True{} : Bool}
    case Rr.RBadData{}:
      {True{} == True{} : Bool}

# AScan{flg, h} by the status: the scan found the CRC16 bad leaves the
# reader there with its CRC and check cleared; nothing is kept
def RSS(+K: Km, st: Rr.Rs, -zz: Wn.Wz, +from: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match st:
    case Rr.RGo{}:
      RS(K, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RFull{}:
      RS(K, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RIn{}:
      RS(K, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RDone{}:
      RS(K, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.RBadCrc{}:
      {True{} == True{} : Bool}
    case Rr.RBadSize{}:
      {True{} == True{} : Bool}
    case Rr.RBadData{}:
      {True{} == True{} : Bool}

# Exported: RS where the status is RIn before the input's end
def RSF(+K: Km, +eof: Bool, +hef: {eof == False{} : Bool}, -zz: Wn.Wz, +from: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, r: RS(K, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m))
    -> RSS(K, Rr.rin(eof), zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m):
  %Equal.sym(Bool, eof, False{}, hef) : RSS(K, Rr.rin(_), zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)
  r

# Exported: a run whose damage is a bad CRC16 is not a gzip file's
def IBK(+K: Km, +hk: {isbh(K) == True{} : Bool}) -> {Bool.not(isok(K)) == True{} : Bool}:
  match K:
    case KOk{}:
      hk
    case KNo{}:
      {==}
    case KDm{}:
      {==}
    case KBad{+n, +c, +s}:
      {==}
    case KHc{}:
      {==}

# by the reader's place
def RA(+K: Km, at: Rr.At, -zz: Wn.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match at:
    case Rr.AMem{+seen}:
      RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.ATrl{}:
      RTS(K, st, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.AHdr{}:
      RH(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.AFirst{}:
      RH(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m)
    case Rr.AScan{+flg, +hp}:
      RSS(K, st, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)

# Exported: the reader's invariant in the window (any status but damage;
# go steps while it is RGo)
def RI(+K: Km, r: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      Sigma<&2, &2, {eof2 == eof : Bool}, _ =>
      Sigma<&2, &2, {sok(K, st, eof, N, lim, zz) == True{} : Bool}, _ =>
      RA(K, at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)>>

# a live step takes the measure down
def mok(st: Rr.Rs, +m2: Nat, +m: Nat) -> Bool:
  match st:
    case Rr.RGo{}:
      Nat.is_lt(m2, m)
    case _:
      True{}

# Exported: what a step gives: the invariant, the measure down if live
def SR(+K: Km, r: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat) -> Data:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      Sigma<&2, &2, Nat, m2 =>
      Sigma<&2, &2, RI(K, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m2), _ =>
      {mok(st, m2, m) == True{} : Bool}>>

# moved along an equation of readers
def SRT(+K: Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: SR(K, a, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SR(K, b, d, z, I, N, n, eof, e, lim, Q, G, out, m):
  %eab : SR(K, _, d, z, I, N, n, eof, e, lim, Q, G, out, m)
  h
