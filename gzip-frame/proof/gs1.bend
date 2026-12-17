# The header scanner's end into a member's data (laws source_complete /
# source_rejected; gralha-deflate's PROOF-PLAN.md, "Streaming"). The reader
# at AScan{flg, h}, byte P of the input window, where z's bytes from I + P
# are the header's rest X (gsq's hyps: gor, is_bytes, hkh X == HEnd) then
# the member's data and on (R, a Member's rest: gsn's MX). When X is in the
# window and either the window ends the input (MS.t) or holds 1024 bytes
# past it (MS.f), st_scan goes on into the member's deflate data at Qt =
# P + |X| (gsq's SQ.t / SQ.f), and that reader is wstep's snapshot
# SH{RS{q, 0, 0, Qt, 0}, 0, fs, ps, False} with INV (gsb's MS): gsp's MQ
# for st_scan.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../reader.bend as Rr
import ./gmf.bend as Mf
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsn.bend as Gn
import ./gsb.bend as Gb
import ./gsp.bend as Gp
import ./ghs.bend as Gs
import ./ghw.bend as Gw
import ./gsq.bend as Gq
import ./gsv.bend as Gv
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# z's bytes past X: R
def RSX(+z: List<&2, U32>, +I: Nat, +P: Nat, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}) -> {List.drop(&2, U32, z, Nat.add(I, Nat.add(P, Pk.lenn(X)))) == R : List<&2, U32>}:
  +H = Pk.lenn(X)
  +Y = List.drop(&2, U32, z, Nat.add(I, P))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(P, H))), List.drop(&2, U32, Y, H), R,
    Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(P, H))), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), H)), List.drop(&2, U32, Y, H),
      Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, z, k), Nat.add(I, Nat.add(P, H)), Nat.add(Nat.add(I, P), H), Equal.sym(Nat, Nat.add(Nat.add(I, P), H), Nat.add(I, Nat.add(P, H)), Arr.C4.Nat.add_assoc(I, P, H))),
      Equal.sym(List<&2, U32>, List.drop(&2, U32, Y, H), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), H)), Wp.ddrop(z, Nat.add(I, P), H))),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, Y, H), List.drop(&2, U32, BL.app(X, R), H), R, Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, H), Y, BL.app(X, R), hY), Gn.DA(X, R)))

# Exported: gsp's MQ with st_scan for st_hdr
def MQS(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +p: U32, +eof: Bool, +e: Nat, +os: List<&2, U32>, +pos: U32, +total: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +Qt: Nat, +rest: List<&2, U32>, +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, q =>
  Sigma<&2, &2, {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), flg, h, crc, cnt, total, eof) == Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Gp.SHM(q, Qt, fs, ps), Ws.KL{}), 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}} : Rr.Rd}, _ =>
  Sigma<&2, &2, {U32.to_nat(q) == Qt : Nat}, _ =>
  Ws.INV(Rr.mem_floor(pos, 0), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, rest, n0), z), Q, F, G, os, pos, Gp.SHM(q, Qt, fs, ps))>>>

# gsp's MPK for st_scan
def MPS(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +p: U32, +eof: Bool, +Qt: Nat, +gQ: {Nat.is_lt(N, Qt) == False{} : Bool}, +hPz: {Nat.is_lt(Pk.lenn(z), Nat.add(I, Qt)) == False{} : Bool}, +rest: List<&2, U32>, +hr: {List.drop(&2, U32, z, Nat.add(I, Qt)) == rest : List<&2, U32>}, +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +e: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +total: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32,
    r: Sigma<&2, &2, U32, q => Sigma<&2, &2, {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), flg, h, crc, cnt, total, eof) == Rr.Rd{Wn.Wz{D.Br{H2.AZ(d, Gj.ZW(z, I, N)), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, Wn.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}} : Rr.Rd}, _ => {U32.to_nat(q) == Qt : Nat}>>)
    -> MQS(d, z, I, N, n, p, eof, e, os, pos, total, flg, h, crc, cnt, Qt, rest, n0, pad, fs, ps, Q, F, G):
  match r:
    case (+q, r1):
      match r1:
        case (+heq, +hq):
          (q, (heq, (hq, Gb.MS(Rr.mem_floor(pos, 0), z, I, N, eof, Qt, q, hq, gQ, hPz, rest, hr, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, List.drop(&2, U32, rest, n0), {==}, os, G, pos, hat, hgk, F, hsF, Mf.FL.ge(os, pos, 0, hat)))))

# Exported: at the input's end, the header's rest in the window
def MS.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool},
    +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +e: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +total: U32,
    +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool})
    -> MQS(d, z, I, N, n, p, True{}, e, os, pos, total, flg, h, crc, cnt, Nat.add(P, Pk.lenn(X)), R, n0, pad, fs, ps, Q, F, G):
  +Qt = Nat.add(P, Pk.lenn(X))
  MPS(d, z, I, N, n, p, True{}, Qt, hX, Gp.QZ(z, I, N, Qt, hzI, hX), R, RSX(z, I, P, X, R, hY), n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, F, hsF, total, flg, h, crc, cnt,
    (Lk.posn(X, p), (Gq.SQ.t(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, Arr.AR.toArr(Pk.packr(e, os)), pos, total, hX), Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX))))

# Exported: before the input's end, the header's rest and 1024 bytes after
# it in the window
def MS.f(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool},
    +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +e: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}, +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +total: U32,
    +hf: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)) == False{} : Bool})
    -> MQS(d, z, I, N, n, p, False{}, e, os, pos, total, flg, h, crc, cnt, Nat.add(P, Pk.lenn(X)), R, n0, pad, fs, ps, Q, F, G):
  +Qt = Nat.add(P, Pk.lenn(X))
  +gQ = Gp.QF(N, Qt, hf)
  MPS(d, z, I, N, n, p, False{}, Qt, gQ, Gp.QZ(z, I, N, Qt, hzI, gQ), R, RSX(z, I, P, X, R, hY), n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, F, hsF, total, flg, h, crc, cnt,
    (Lk.posn(X, p), (Gq.SQ.f(d, hd, h2, z, I, N, n, hn, hzI, hW, hNU, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, Arr.AR.toArr(Pk.packr(e, os)), pos, total, hf), Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, gQ))))
