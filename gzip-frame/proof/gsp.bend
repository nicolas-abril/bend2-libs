# A member's start over the file (law source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"): the reader at a member boundary, byte P of
# the input window (z's N bytes from I), where z's bytes from I + P are a
# Member (gsn's MX: the header's parts, then rest). When the header is in
# the window and either the window ends the input (MP.t) or holds 1024
# bytes past the header (MP.f), st_hdr goes on into the member's deflate
# data (gsl's HL.t / HL.f) at Qt = P + |HDB| (QTP), and that reader is
# wstep's snapshot SH{RS{q, 0, 0, Qt, 0}, 0, fs, ps, False} with INV (gsb's
# MS: xb = 8, the member's blocks over the history os ++ G, the tail
# TM(pad, after, z)). Bounds are the window's only: N + 1536 < 2^32 (from
# N + 15 < 2^(d+2)); nothing about z's absolute size beyond |z| >= I + N.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gmf.bend as Mf
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsl.bend as Gl
import ./gsn.bend as Gn
import ./gsb.bend as Gb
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

# Small facts
# -----------

# the header's end in the window: P then the header's bytes
def QTP(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>) -> {Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(Gj.WP(z, I, P), [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) == Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))) : Nat}:
  +H = Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))
  Equal.trans(Nat, Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(Gj.WP(z, I, P), [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)), Nat.add(Pk.lenn(Gj.WP(z, I, P)), H), Nat.add(P, H),
    Gn.HL(Gj.WP(z, I, P), flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16),
    Equal.cong(Nat, Nat, k => Nat.add(k, H), Pk.lenn(Gj.WP(z, I, P)), P, Gj.WPL(z, I, N, P, hzI, hPN)))

# z's bytes past the header: rest
def RST(+z: List<&2, U32>, +I: Nat, +P: Nat, +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}) -> {List.drop(&2, U32, z, Nat.add(I, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))))) == rest : List<&2, U32>}:
  +H = Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))
  +Y = List.drop(&2, U32, z, Nat.add(I, P))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(P, H))), List.drop(&2, U32, Y, H), rest,
    Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(P, H))), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), H)), List.drop(&2, U32, Y, H),
      Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, z, k), Nat.add(I, Nat.add(P, H)), Nat.add(Nat.add(I, P), H), Equal.sym(Nat, Nat.add(Nat.add(I, P), H), Nat.add(I, Nat.add(P, H)), Arr.C4.Nat.add_assoc(I, P, H))),
      Equal.sym(List<&2, U32>, List.drop(&2, U32, Y, H), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), H)), Wp.ddrop(z, Nat.add(I, P), H))),
    Gn.DRS(Y, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY))

# Qt <= N: Qt + 1536 below 2^32 (the window's bound)
def QU(+N: Nat, +Qt: Nat, +gQ: {Nat.is_lt(N, Qt) == False{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Qt, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(Nat.add(Qt, 1536n), Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(Qt, N, 1536n, Nt.nlt.le(Qt, N, gQ)), hNU)

# Qt <= N: |z| >= I + Qt
def QZ(+z: List<&2, U32>, +I: Nat, +N: Nat, +Qt: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +gQ: {Nat.is_lt(N, Qt) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(z), Nat.add(I, Qt)) == False{} : Bool}:
  Lk.ge.trans(Pk.lenn(z), Nat.add(I, N), Nat.add(I, Qt), hzI, Nt.le.flip(Nat.add(I, Qt), Nat.add(I, N), Nt.add.le.r(I, Qt, N, Nt.nlt.le(Qt, N, gQ))))

# N >= Qt + 1024: N >= Qt
def QF(+N: Nat, +Qt: Nat, +hf: {Nat.is_lt(N, Nat.add(Qt, 1024n)) == False{} : Bool}) -> {Nat.is_lt(N, Qt) == False{} : Bool}:
  Lk.ge.trans(N, Nat.add(Qt, 1024n), Qt, hf, Gj.EXGE(Qt, 1024n))

# The member's start
# ------------------

# the snapshot at the member's data
def SHM(+q: U32, +Qt: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> Ws.Sp:
  Ws.SH{Hb.RS{q, 0, 0, Qt, 0n}, 0n, fs, ps, False{}}

# Exported: what the member's start gives: st_hdr's result is the snapshot
# at q (the header's end Qt), and it has INV
def MQ(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +p: U32, +eof: Bool, +e: Nat, +os: List<&2, U32>, +pos: U32, +total: U32, -at: Rr.At, -ok: Rr.Rs, +Qt: Nat, +rest: List<&2, U32>, +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, U32, q =>
  Sigma<&2, &2, {Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, at, ok) == Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, SHM(q, Qt, fs, ps), Ws.KL{}), 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}} : Rr.Rd}, _ =>
  Sigma<&2, &2, {U32.to_nat(q) == Qt : Nat}, _ =>
  Ws.INV(Rr.mem_floor(pos, 0), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, rest, n0), z), Q, F, G, os, pos, SHM(q, Qt, fs, ps))>>>

# HL.t / HL.f's result, with gsb's MS: MQ
def MPK(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +p: U32, +eof: Bool, +Qt: Nat, +gQ: {Nat.is_lt(N, Qt) == False{} : Bool}, +hPz: {Nat.is_lt(Pk.lenn(z), Nat.add(I, Qt)) == False{} : Bool}, +rest: List<&2, U32>, +hr: {List.drop(&2, U32, z, Nat.add(I, Qt)) == rest : List<&2, U32>}, +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +e: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +total: U32, -at: Rr.At, -ok: Rr.Rs,
    r: Sigma<&2, &2, U32, q => Sigma<&2, &2, {Rr.st_hdr(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, at, ok) == Rr.Rd{Wn.Wz{D.Br{H2.AZ(d, Gj.ZW(z, I, N)), q, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, Wn.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}} : Rr.Rd}, _ => {U32.to_nat(q) == Qt : Nat}>>)
    -> MQ(d, z, I, N, n, p, eof, e, os, pos, total, at, ok, Qt, rest, n0, pad, fs, ps, Q, F, G):
  match r:
    case (+q, r1):
      match r1:
        case (+heq, +hq):
          (q, (heq, (hq, Gb.MS(Rr.mem_floor(pos, 0), z, I, N, eof, Qt, q, hq, gQ, hPz, rest, hr, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, List.drop(&2, U32, rest, n0), {==}, os, G, pos, hat, hg, F, hsF, Mf.FL.ge(os, pos, 0, hat)))))

# Exported: at the input's end, the header in the window
def MP.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool},
    +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hfb: {U32.is_lt(flg, 32) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +h16: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16) == True{} : Bool},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +e: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +total: U32, -at: Rr.At, -ok: Rr.Rs,
    +gQ: {Nat.is_lt(N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16)))) == False{} : Bool})
    -> MQ(d, z, I, N, n, p, True{}, e, os, pos, total, at, ok, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), rest, n0, pad, fs, ps, Q, F, G):
  MPK(d, z, I, N, n, p, True{}, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), gQ, QZ(z, I, N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), hzI, gQ), rest, RST(z, I, P, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY), n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hg, F, hsF, total, at, ok,
    Gl.HL.t(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), QU(N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), gQ, hNU), flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, QTP(z, I, N, P, hzI, hPN, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), hfb, hbx, hbn, hbc, hx, hnm, hcm, hby, H2.C2.of(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16, G.flag(flg, 1n), h16), Arr.AR.toArr(Pk.packr(e, os)), pos, total, at, ok, h16, gQ))

# Exported: before the input's end, the header and 1024 bytes after it in
# the window
def MP.f(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool},
    +flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hfb: {U32.is_lt(flg, 32) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, +hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +h16: {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16) == True{} : Bool},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, +Q: Nat, +hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +e: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +F: List<&2, U32>, +hsF: {St.sem(fs, Lk.lapp(os, G)) == F : List<&2, U32>}, +total: U32, -at: Rr.At, -ok: Rr.Rs,
    +hf: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), 1024n)) == False{} : Bool})
    -> MQ(d, z, I, N, n, p, False{}, e, os, pos, total, at, ok, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), rest, n0, pad, fs, ps, Q, F, G):
  MPK(d, z, I, N, n, p, False{}, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), QF(N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), hf), QZ(z, I, N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), hzI, QF(N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), hf)), rest, RST(z, I, P, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY), n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hg, F, hsF, total, at, ok,
    Gl.HL.f(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), QU(N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), QF(N, Nat.add(P, Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))), hf), hNU), flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, QTP(z, I, N, P, hzI, hPN, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), hfb, hbx, hbn, hbc, hx, hnm, hcm, hby, H2.C2.of(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16, G.flag(flg, 1n), h16), Arr.AR.toArr(Pk.packr(e, os)), pos, total, at, ok, h16, hf))
