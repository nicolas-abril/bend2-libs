# The reader never moves back (PAR-PLAN.md 5, step 10's gap), the chain's
# step: if the reader's bit position is in its view (8 bp >= bc: lplace's
# stk is false), so it is after a step of stepj from a live reader with its
# invariant (NSTK). A member's data: lmseg's segment does not move it back,
# and mem_new and alive keep the reader or put it at a byte (MCS); headers
# and trailers leave it at a byte (bc = 0). Also: rebase keeps it (RBK).
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/head.bend as Gzh
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../byte-words/words.bend as Words
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/wdrive.bend as Wd
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/rbits.bend as RB
import ../../../deflate/proof/fview.bend as Fv
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wvb.bend as Wv
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../seg.bend as SG
import ../../proof/accs.bend as As2
import ../chain.bend as C
import ./lmseg.bend as Lms
import ./lplace.bend as Lp
import ./lround.bend as Lr

# Numbers
# -------

def E8A(a: Nat, +b: Nat) -> {Rd.e8(Nat.add(a, b)) == Nat.add(Rd.e8(a), Rd.e8(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => Nat.add(8n, k), Rd.e8(Nat.add(p, b)), Nat.add(Rd.e8(p), Rd.e8(b)), E8A(p, b))

def DE(x: Nat) -> {Ta.d8(x) == Rd.e8(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => Nat.add(8n, k), Ta.d8(p), Rd.e8(p), DE(p))

def E8M(a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(a), 1n+Rd.e8(b)) == True{} : Bool}:
  match a, b:
    case 0n, y:
      {==}
    case 1n+x, 0n:
      Nt.nolt0({Nat.is_lt(Rd.e8(1n+x), 1n+Rd.e8(0n)) == True{} : Bool}, x, h)
    case 1n+x, 1n+y:
      E8M(x, y, h)

def SUBGE(E: Nat, P: Nat) -> {Nat.is_lt(E, 1n+Nat.add(P, Nat.sub(E, P))) == True{} : Bool}:
  match E, P:
    case 0n, p:
      {==}
    case 1n+x, 0n:
      Nt.le.refl(1n+x)
    case 1n+x, 1n+p:
      SUBGE(x, p)

def LEC(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(k, a), 1n+Nat.add(k, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+j:
      LEC(j, a, b, h)

# the bits a reader has left in its view
def RVL(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS) -> {S.blen(Hb.rview(rs, E, r)) == Nat.add(Hb.rC(r), Rd.e8(Nat.sub(E, Hb.rP(r)))) : Nat}:
  +X = S.bitsn(Hb.rC(r), Hb.rbuf(r))
  +Y = S.bbits(Rd.seg(Nat.sub(E, Hb.rP(r)), rs, Hb.rP(r)))
  Equal.trans(Nat, S.blen(S.app(X, Y)), Nat.add(S.blen(X), S.blen(Y)), Nat.add(Hb.rC(r), Rd.e8(Nat.sub(E, Hb.rP(r)))), RB.app.len(X, Y),
    Equal.trans(Nat, Nat.add(S.blen(X), S.blen(Y)), Nat.add(Hb.rC(r), S.blen(Y)), Nat.add(Hb.rC(r), Rd.e8(Nat.sub(E, Hb.rP(r)))),
      Equal.cong(Nat, Nat, k => Nat.add(k, S.blen(Y)), S.blen(X), Hb.rC(r), RB.bits.len(Hb.rC(r), Hb.rbuf(r))),
      Equal.cong(Nat, Nat, k => Nat.add(Hb.rC(r), k), S.blen(Y), Rd.e8(Nat.sub(E, Hb.rP(r))), Fv.seg.len(Nat.sub(E, Hb.rP(r)), rs, Hb.rP(r)))))

# Exported: fewer bits left in the view, from a place in it: a place in it
def MONO(+P1: Nat, +C1: Nat, +P2: Nat, +C2: Nat, +E: Nat, +h1: {Nat.is_lt(Nat.add(C2, Rd.e8(Nat.sub(E, P2))), 1n+Nat.add(C1, Rd.e8(Nat.sub(E, P1)))) == True{} : Bool}, +h2: {Nat.is_lt(Ta.d8(P1), C1) == False{} : Bool}, +h3: {Nat.is_lt(P1, 1n+E) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(P2), C2) == False{} : Bool}:
  +A = Rd.e8(Nat.sub(E, P1))
  +Bq = Rd.e8(Nat.sub(E, P2))
  +g2 = Nt.le.rwb(C1, Ta.d8(P1), Rd.e8(P1), DE(P1), Nt.nlt.le(C1, Ta.d8(P1), h2))
  +s1 = Nt.add.le.l(C1, Rd.e8(P1), A, g2)
  +s2 = Equal.trans(Nat, Nat.add(Rd.e8(P1), A), Rd.e8(Nat.add(P1, Nat.sub(E, P1))), Rd.e8(E), Equal.sym(Nat, Rd.e8(Nat.add(P1, Nat.sub(E, P1))), Nat.add(Rd.e8(P1), A), E8A(P1, Nat.sub(E, P1))),
    Equal.cong(Nat, Nat, k => Rd.e8(k), Nat.add(P1, Nat.sub(E, P1)), E, Arr.V.Sub.back(E, P1, Nt.le.flip(P1, E, h3))))
  +s3 = Nt.le.rwb(Rd.e8(E), Rd.e8(Nat.add(P2, Nat.sub(E, P2))), Nat.add(Rd.e8(P2), Bq), E8A(P2, Nat.sub(E, P2)), E8M(E, Nat.add(P2, Nat.sub(E, P2)), SUBGE(E, P2)))
  +c1 = Nt.le.trans(Nat.add(C2, Bq), Nat.add(C1, A), Nat.add(Rd.e8(P1), A), h1, s1)
  +c2 = Nt.le.rwb(Nat.add(C2, Bq), Nat.add(Rd.e8(P1), A), Rd.e8(E), s2, c1)
  +c3 = Nt.le.trans(Nat.add(C2, Bq), Rd.e8(E), Nat.add(Rd.e8(P2), Bq), c2, s3)
  +c4 = Nt.le.rw(Nat.add(Bq, C2), Nat.add(C2, Bq), Nat.add(Bq, Rd.e8(P2)), Arr.C4.Nat.add_comm(Bq, C2), Nt.le.rwb(Nat.add(C2, Bq), Nat.add(Rd.e8(P2), Bq), Nat.add(Bq, Rd.e8(P2)), Arr.C4.Nat.add_comm(Rd.e8(P2), Bq), c3))
  +c5 = LEC(Bq, C2, Rd.e8(P2), c4)
  Nt.le.flip(C2, Ta.d8(P2), Nt.le.rwb(C2, Rd.e8(P2), Ta.d8(P2), Equal.sym(Nat, Ta.d8(P2), Rd.e8(P2), DE(P2)), c5))

# stk's numbers for a reader with its invariant
def STKC(+r: Hb.RS, +h: {Hb.rinv(r) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(r))), U32.to_nat(Hb.rcnt(r))) == Nat.is_lt(Ta.d8(Hb.rP(r)), Hb.rC(r)) : Bool}:
  Equal.trans(Bool, Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(r))), U32.to_nat(Hb.rcnt(r))), Nat.is_lt(Ta.d8(Hb.rP(r)), U32.to_nat(Hb.rcnt(r))), Nat.is_lt(Ta.d8(Hb.rP(r)), Hb.rC(r)),
    Equal.cong(Nat, Bool, k => Nat.is_lt(Ta.d8(k), U32.to_nat(Hb.rcnt(r))), U32.to_nat(Hb.rpos(r)), Hb.rP(r), Hb.ri.P(r, h)),
    Equal.cong(Nat, Bool, k => Nat.is_lt(Ta.d8(Hb.rP(r)), k), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Hb.ri.C(r, h)))

def NEW(eof: Bool, +N: Nat) -> {Nat.is_lt(N, 1n+Wr.ew(8n, eof, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, 8n)
    case False{}:
      Nt.le.refl(N)

# Headers and trailers: the reader at a byte
# ------------------------------------------

def TC.K(ok: Bool, -a: Array<U32>, -o: Array<U32>, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.tr_crc_ok(ok, a, o, b, pos, nn, total, ef), em, oc}) == False{} : Bool}:
  match ok:
    case True{}:
      Nt.lt0(Ta.d8(U32.to_nat((b + 8 : U32))))
    case False{}:
      Nt.lt0(Ta.d8(U32.to_nat(b)))

def TR.K(r: Array<U32> & U32, -o: Array<U32>, +crc: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.tr_crc(r, o, crc, b, pos, nn, total, ef), em, oc}) == False{} : Bool}:
  match r:
    case (a, +c):
      TC.K(U32.is_eq(c, crc), a, o, b, pos, nn, total, ef, em, oc)

def TS.K(ok: Bool, a: Array<U32>, -o: Array<U32>, +crc: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.tr_size_ok(ok, a, o, crc, b, pos, nn, total, ef), em, oc}) == False{} : Bool}:
  match ok:
    case True{}:
      TR.K(Words.le32_at(a, b), o, crc, b, pos, nn, total, ef, em, oc)
    case False{}:
      Nt.lt0(Ta.d8(U32.to_nat(b)))

def TZ.K(r: Array<U32> & U32, -o: Array<U32>, +crc: U32, +cnt: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.tr_size(r, o, crc, cnt, b, pos, nn, total, ef), em, oc}) == False{} : Bool}:
  match r:
    case (a, +c):
      TS.K(U32.is_eq(c, cnt), a, o, crc, b, pos, nn, total, ef, em, oc)

def TA.K(ok: Bool, a: Array<U32>, -o: Array<U32>, +crc: U32, +cnt: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.tr_at(ok, a, o, crc, cnt, b, pos, nn, total, ef), em, oc}) == False{} : Bool}:
  match ok:
    case True{}:
      TZ.K(Words.le32_at(a, (b + 4 : U32)), o, crc, cnt, b, pos, nn, total, ef, em, oc)
    case False{}:
      Nt.lt0(Ta.d8(U32.to_nat(b)))

def HC.K(r: Array<U32> & Bool, -o: Array<U32>, +p: U32, +q: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, -at: Rr.At, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.hd_hc(r, o, p, q, pos, nn, total, ef, at), em, oc}) == False{} : Bool}:
  match r:
    case (a, ok):
      match ok:
        case True{}:
          Nt.lt0(Ta.d8(U32.to_nat(q)))
        case False{}:
          Nt.lt0(Ta.d8(U32.to_nat(p)))

def HS.K(r: Array<U32> & U32, -o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.hd_scan(r, o, p, pos, nn, total, ef), em, oc}) == False{} : Bool}:
  match r:
    case (a, +flg):
      Nt.lt0(Ta.d8(U32.to_nat(p)))

def HO.K(ok: Bool, a: Array<U32>, -o: Array<U32>, +p: U32, +q: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, -at: Rr.At, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.hd_ok(ok, a, o, p, q, pos, nn, total, ef, at), em, oc}) == False{} : Bool}:
  match ok:
    case True{}:
      HC.K(Gzh.hcrc_at(a, p, q), o, p, q, pos, nn, total, ef, at, em, oc)
    case False{}:
      HS.K(Words.byte_at(a, (p + 3 : U32)), o, p, pos, nn, total, ef, em, oc)

def HF.K(r: Array<U32> & U32, -o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, -at: Rr.At, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.hd_fits(r, o, p, pos, nn, total, ef, at), em, oc}) == False{} : Bool}:
  match r:
    case (a, +q):
      HO.K((ef || U32.is_le((q + 1024 : U32), nn) && U32.is_le(p, q)), a, o, p, q, pos, nn, total, ef, at, em, oc)

def HM.K(r: Array<U32> & Bool, -o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, -at: Rr.At, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.hd_magic(r, o, p, pos, nn, total, ef, at), em, oc}) == False{} : Bool}:
  match r:
    case (a, ok):
      match ok:
        case True{}:
          HF.K(Gzh.gz_body_at(a, p, nn), o, p, pos, nn, total, ef, at, em, oc)
        case False{}:
          Nt.lt0(Ta.d8(U32.to_nat(p)))

def HA.K(end: Bool, room: Bool, a: Array<U32>, -o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, -at: Rr.At, -ok: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.hd_at(end, room, a, o, p, pos, nn, total, ef, at, ok), em, oc}) == False{} : Bool}:
  match end:
    case True{}:
      Nt.lt0(Ta.d8(U32.to_nat(p)))
    case False{}:
      match room:
        case True{}:
          HM.K(Gzh.magic_at(a, p), o, p, pos, nn, total, ef, at, em, oc)
        case False{}:
          Nt.lt0(Ta.d8(U32.to_nat(p)))

def SO.K(ok: Bool, -a: Array<U32>, -o: Array<U32>, +q: U32, +flg: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.sc_ok(ok, a, o, q, pos, nn, flg, total, ef), em, oc}) == False{} : Bool}:
  match ok:
    case True{}:
      Nt.lt0(Ta.d8(U32.to_nat(q)))
    case False{}:
      Nt.lt0(Ta.d8(U32.to_nat(q)))

def SA.K(open: Bool, good: Bool, -a: Array<U32>, -o: Array<U32>, +q: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +bad: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.sc_at(open, good, a, o, q, pos, nn, flg, hp, crc, bad, total, ef), em, oc}) == False{} : Bool}:
  match open:
    case False{}:
      match good:
        case True{}:
          SO.K((ef || U32.is_le((q + 1024 : U32), nn) && U32.is_le(q, (q + 1024 : U32))), a, o, q, flg, pos, nn, total, ef, em, oc)
        case False{}:
          Nt.lt0(Ta.d8(U32.to_nat(q)))
    case True{}:
      Nt.lt0(Ta.d8(U32.to_nat(q)))

def SC.K(c: Gzh.Hc, -o: Array<U32>, +q: U32, +flg: U32, +hp: Rr.Hp, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.sc_hc(c, o, q, hp, pos, nn, flg, total, ef), em, oc}) == False{} : Bool}:
  match c:
    case Gzh.Hc{a, +crc, +bad}:
      SA.K(Rr.hs_open(hp), U32.is_eq(bad, 0), a, o, q, flg, hp, crc, bad, pos, nn, total, ef, em, oc)

def SE.K(hz: Rr.Hz, -o: Array<U32>, +p0: U32, +h0: Rr.Hp, +crc: U32, +bad: U32, +flg: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.sc_end(hz, o, p0, h0, crc, bad, pos, nn, flg, total, ef), em, oc}) == False{} : Bool}:
  match hz:
    case Rr.Hz{a, +q, +h1, go}:
      +g0 = Rr.hc_got(flg, h0)
      +g1 = Rr.hc_got(flg, h1)
      SC.K(Gzh.hc_run(a, p0, ((q - p0 : U32) - (g1 - g0 : U32) : U32), g0, g1, crc, bad), o, q, flg, h1, pos, nn, total, ef, em, oc)

def ST.K(zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.st_trl(zz, crc, cnt, total, ef), em, oc}) == False{} : Bool}:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          TA.K((ef || U32.is_le((p + 8 : U32), nn) && U32.is_le(p, (p + 8 : U32))), a, o, crc, cnt, p, pos, nn, total, ef, em, oc)

def SH.K(zz: W.Wz, +total: U32, +ef: Bool, -at: Rr.At, -ok: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.st_hdr(zz, total, ef, at, ok), em, oc}) == False{} : Bool}:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          HA.K((ef && U32.is_eq(p, nn)), (ef || U32.is_le((p + 4 : U32), nn) && U32.is_le(p, (p + 4 : U32))), a, o, p, pos, nn, total, ef, at, ok, em, oc)

def SN.K(zz: W.Wz, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +ef: Bool, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.Ch{Rr.st_scan(zz, flg, hp, crc, cnt, total, ef), em, oc}) == False{} : Bool}:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          SE.K(Rr.hs_loop(U32.to_nat((nn - p : U32)), Rr.Hz{a, p, hp, (U32.is_lt(p, nn) && Rr.hs_open(hp))}, nn, flg), o, p, hp, crc, cnt, flg, pos, nn, total, ef, em, oc)

# A member's data
# ---------------

# the reader's stk
def bstk(br: D.Br) -> Bool:
  match br:
    case D.Br{a, +bp, +n, +buf, +bc}:
      Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc))

# mem_new's end: the reader as it was, or at a byte
def MCS(r: Array<U32> & U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, ph: W.Ph, +pos: U32, +last: Bool, +cnt: U32, +total: U32, eof: Bool, +sn: U32, +em: U32, -oc: List<&1, C.Oc>, +h: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}) -> {Lp.stk(C.Ch{C.alive(Rr.mem_crc(r, D.Br{a, bp, n, buf, bc}, ph, pos, last, cnt, total, eof, sn)), em, oc}) == False{} : Bool}:
  match r:
    case (o, +crc):
      match ph:
        case W.PFull{q}:
          h
        case W.PIn{q}:
          match eof:
            case True{}:
              h
            case False{}:
              h
        case W.PEnd{}:
          match last:
            case True{}:
              Nt.lt0(Ta.d8(U32.to_nat((bp - (bc >> 3n) : U32))))
            case False{}:
              h
        case W.PHead{}:
          h
        case W.PHuf{hs}:
          h
        case W.PSto{left}:
          h

def AN.K(+seen: U32, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +h: {bstk(br) == False{} : Bool}) -> {Lp.stk(C.Ch{C.alive(Rr.mem_new(W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, eof, seen)), em, oc}) == False{} : Bool}:
  match br:
    case D.Br{a, +bp, +n, +buf, +bc}:
      MCS(Crc32.fast(o, from, (pos - from : U32), crc), a, bp, n, buf, bc, ph, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), eof, Rr.mem_seen(seen, (pos - from : U32)), em, oc, h)

def SEGAM(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +inv: Ws.INV(mfl, 8n, z, I, N, eof, T, Q, F, G, os, pos, s))
    -> Sigma<&2, &2, Ws.Rr, y => Lms.RQM(mfl, 8n, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, mfl), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, s, y)>:
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          match q9:
                                            case (+dF1, +q10):
                                              match q10:
                                                case (+FL, +q11):
                                                  match q11:
                                                    case (+lf, +q12):
                                                      match q12:
                                                        case (+ef, +q13):
                                                          match q13:
                                                            case (+dF2, +q14):
                                                              match q14:
                                                                case (+FD, +q15):
                                                                  match q15:
                                                                    case (+ld, +q16):
                                                                      match q16:
                                                                        case (+ed, +q17):
                                                                          match q17:
                                                                            case (+hh, +q18):
                                                                              match q18:
                                                                                case (+hF1, +q19):
                                                                                  match q19:
                                                                                    case (+hF2, +hN64):
                                                                                      Lms.SEG(mfl, Wd.wfuel(n, lim), 8n, {==}, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, s, inv, hO, Wv.VB(8n, {==}, z, I, N, eof, n, hn, lim, Ws.srd(s), Ws.INV.R(mfl, 8n, z, I, N, eof, T, Q, F, os, G, pos, s, inv)))


def K2(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, -oc: List<&1, C.Oc>, -eof2: Bool, +h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}) == False{} : Bool}, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +ez: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}) : W.Wz}, +inv: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s))) == False{} : Bool}:
  +hk1 = Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}), Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}), False{},
    Equal.sym(Bool, Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}), Lp.stk(C.Ch{Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}), Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{Rr.Rd{w, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), ez)), hk)
  +ri = Ws.INV.R(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, s, inv)
  +hk2 = Equal.trans(Bool, Nat.is_lt(Ta.d8(Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s))), Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(Ws.srd(s)))), U32.to_nat(Hb.rcnt(Ws.srd(s)))), False{}, Equal.sym(Bool, Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(Ws.srd(s)))), U32.to_nat(Hb.rcnt(Ws.srd(s)))), Nat.is_lt(Ta.d8(Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s))), STKC(Ws.srd(s), ri)), hk1)
  hk2

def B2(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, -oc: List<&1, C.Oc>, -eof2: Bool, +h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}) == False{} : Bool}, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +ez: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}) : W.Wz}, +inv: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}) -> {Nat.is_lt(Hb.rP(Ws.srd(s)), 1n+Wr.ew(8n, eof, N)) == True{} : Bool}:
  +ri = Ws.INV.R(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, s, inv)
  +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, env)
  +hb0 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Lp.zbp(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}))), 1n+N), Nat.is_lt(U32.to_nat(Lp.zbp(zz)), 1n+N), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(Lp.zbp(zz)), 1n+N), Nat.is_lt(U32.to_nat(Lp.zbp(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}))), 1n+N), Equal.cong(W.Wz, Bool, w => Nat.is_lt(U32.to_nat(Lp.zbp(w)), 1n+N), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), ez)), Lp.AF.RM(KM, zz, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, hE, h))
  +hb1 = Nt.le.rw(Hb.rP(Ws.srd(s)), U32.to_nat(Hb.rpos(Ws.srd(s))), N, Equal.sym(Nat, U32.to_nat(Hb.rpos(Ws.srd(s))), Hb.rP(Ws.srd(s)), Hb.ri.P(Ws.srd(s), ri)), hb0)
  +hb2 = Nt.le.trans(Hb.rP(Ws.srd(s)), N, Wr.ew(8n, eof, N), hb1, NEW(eof, N))
  hb2

def NSM3(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, -oc: List<&1, C.Oc>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +ez: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}) : W.Wz}, +hk2: {Nat.is_lt(Ta.d8(Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s))) == False{} : Bool}, +hb2: {Nat.is_lt(Hb.rP(Ws.srd(s)), 1n+Wr.ew(8n, eof, N)) == True{} : Bool}, +T: List<&2, Bool>, +F: List<&2, U32>, ry: Sigma<&2, &2, Ws.Rr, y => Lms.RQM(Rr.mem_floor(from, seen), 8n, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, s, y)>) -> {Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}) == False{} : Bool}:
  match ry:
    case (+y, +r0):
      match y:
        case Ws.Rr{+os2, +pos2, +s2, +k2}:
          match r0:
            case (+rq, +hle):
              match rq:
                case (+e2, +t0):
                  match t0:
                    case (+inv2, +t1):
                      +ri2 = Ws.INV.R(Rr.mem_floor(from, seen), 8n, z, I, N, eof, T, Q, F, os2, G, pos2, s2, inv2)
                      +h1 = Nt.le.rw(Nat.add(Hb.rC(Ws.srd(s2)), Rd.e8(Nat.sub(Wr.ew(8n, eof, N), Hb.rP(Ws.srd(s2))))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(8n, eof, N), Ws.srd(s2))), Nat.add(Hb.rC(Ws.srd(s)), Rd.e8(Nat.sub(Wr.ew(8n, eof, N), Hb.rP(Ws.srd(s))))), Equal.sym(Nat, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(8n, eof, N), Ws.srd(s2))), Nat.add(Hb.rC(Ws.srd(s2)), Rd.e8(Nat.sub(Wr.ew(8n, eof, N), Hb.rP(Ws.srd(s2))))), RVL(Wp.win(z, I, N), Wr.ew(8n, eof, N), Ws.srd(s2))),
                        Nt.le.rwb(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(8n, eof, N), Ws.srd(s2))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(8n, eof, N), Ws.srd(s))), Nat.add(Hb.rC(Ws.srd(s)), Rd.e8(Nat.sub(Wr.ew(8n, eof, N), Hb.rP(Ws.srd(s))))), RVL(Wp.win(z, I, N), Wr.ew(8n, eof, N), Ws.srd(s)), hle))
                      +hm = MONO(Hb.rP(Ws.srd(s)), Hb.rC(Ws.srd(s)), Hb.rP(Ws.srd(s2)), Hb.rC(Ws.srd(s2)), Wr.ew(8n, eof, N), h1, hk2, hb2)
                      +hp = Equal.trans(Bool, Nat.is_lt(Ta.d8(U32.to_nat(Hb.rpos(Ws.srd(s2)))), U32.to_nat(Hb.rcnt(Ws.srd(s2)))), Nat.is_lt(Ta.d8(Hb.rP(Ws.srd(s2))), Hb.rC(Ws.srd(s2))), False{}, STKC(Ws.srd(s2), ri2), hm)
                      Equal.trans(Bool, Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}), Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof, stop), em, oc}), False{}, Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, w, crc, cnt, total, from, lim, eof, stop), em, oc}), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), ez),
                        Equal.trans(Bool, Lp.stk(C.Ch{C.alive(Rr.mem_new(SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), crc, cnt, total, from, eof, seen)), em, oc}), Lp.stk(C.Ch{C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), crc, cnt, total, from, eof, seen)), em, oc}), False{}, Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{C.alive(Rr.mem_new(w, crc, cnt, total, from, eof, seen)), em, oc}), SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), e2),
                          AN.K(seen, Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.wrap(k2, Ws.sph(s2)), Ws.slast(s2), crc, cnt, total, from, eof, em, oc, hp)))

def NSM2(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, -oc: List<&1, C.Oc>, -eof2: Bool, +h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}) == False{} : Bool}, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +ez: {zz == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}) : W.Wz}, +inv: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}) -> {Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}) == False{} : Bool}:
  +hk2 = K2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, em, oc, eof2, h, hk, os, pos, s, done, D, o, pad, B, ez, inv, hO, hT)
  +hb2 = B2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, em, oc, eof2, h, hk, os, pos, s, done, D, o, pad, B, ez, inv, hO, hT)
  +ry = SEGAM(Rr.mem_floor(from, seen), z, I, N, n, d, eof, e, lim, Q, stop, env, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, os, pos, s, hT, hO, inv)
  NSM3(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, em, oc, os, pos, s, ez, hk2, hb2, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), ry)

# a member's data from its invariant
def NSM(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, -oc: List<&1, C.Oc>, -eof2: Bool, +h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, Rr.AMem{seen}, eof2, Rr.RGo{}}, em, oc}) == False{} : Bool}) -> {Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}) == False{} : Bool}:
  match h:
    case (+os, +q0):
      match q0:
        case (+pos, +q1):
          match q1:
            case (+s, +q2):
              match q2:
                case (+done, +q3):
                  match q3:
                    case (+D, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+pad, +q8):
                                      match q8:
                                        case (+B, +q9):
                                          match q9:
                                            case (+k, +g0):
                                              match k:
                                                case Ws.KF{}:
                                                  match g0:
                                                    case (+ez, g1):
                                                      match g1:
                                                        case (+hks, g2):
                                                          Nt.clash.ft({Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}) == False{} : Bool}, Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), R4.ks(Ws.KF{}), Rr.RGo{}, hks))
                                                case Ws.KI{}:
                                                  match g0:
                                                    case (+ez, g1):
                                                      match g1:
                                                        case (+hks, g2):
                                                          Nt.clash.ft({Lp.stk(C.Ch{C.stepj(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}) == False{} : Bool}, Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), R4.ks(Ws.KI{}), Rr.RGo{}, hks))
                                                case Ws.KL{}:
                                                  match g0:
                                                    case (+ez, +p0):
                                                      match p0:
                                                        case (+hks, +p1):
                                                          match p1:
                                                            case (+efr, +p2):
                                                              match p2:
                                                                case (+ow, +p3):
                                                                  match ow:
                                                                    case (+hat, +ow1):
                                                                      match ow1:
                                                                        case (+hO, +hgk):
                                                                          match p3:
                                                                            case (+inv, +p4):
                                                                              match p4:
                                                                                case (+hpd, +p5):
                                                                                  match p5:
                                                                                    case (+hT, +p6):
                                                                                      +inv1 : Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s) = (%Equal.sym(U32, from, pos, efr) : Ws.INV(Rr.mem_floor(_, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s); inv)
                                                                                      NSM2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, em, oc, eof2, h, hk, os, pos, s, done, D, o, pad, B, ez, inv1, hO, hT)

# Exported: a live step from a reader with its invariant, at a place in its
# view, leaves it at a place in its view
def NSTK(+KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +em: U32, -oc: List<&1, C.Oc>, -eof2: Bool, +h: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, em, oc}) == False{} : Bool}) -> {Lp.stk(C.Ch{C.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), em, oc}) == False{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      NSM(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, em, oc, eof2, h, hk)
    case Rr.ATrl{}:
      match h:
        case (+P, +u0):
          match u0:
            case (+p, +u1):
              match u1:
                case (+os, +u2):
                  match u2:
                    case (+pos, +u3):
                      match u3:
                        case (+done, +u4):
                          match u4:
                            case (+o, +u5):
                              match u5:
                                case (+tl, +u6):
                                  match u6:
                                    case (+o2, +u7):
                                      match u7:
                                        case (+ez, +u8):
                                          Equal.trans(Bool, Lp.stk(C.Ch{C.stepj(Rr.ATrl{}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}), Lp.stk(C.Ch{C.stepj(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof, stop), em, oc}), False{}, Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{C.stepj(Rr.ATrl{}, w, crc, cnt, total, from, lim, eof, stop), em, oc}), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez), ST.K(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, eof, em, oc))
    case Rr.AHdr{}:
      match h:
        case (+P, +u0):
          match u0:
            case (+p, +u1):
              match u1:
                case (+os, +u2):
                  match u2:
                    case (+pos, +u3):
                      match u3:
                        case (+done, +u4):
                          match u4:
                            case (+Y, +u5):
                              match u5:
                                case (+orest, +u6):
                                  match u6:
                                    case (+ez, +u7):
                                      Equal.trans(Bool, Lp.stk(C.Ch{C.stepj(Rr.AHdr{}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}), Lp.stk(C.Ch{C.stepj(Rr.AHdr{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof, stop), em, oc}), False{}, Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{C.stepj(Rr.AHdr{}, w, crc, cnt, total, from, lim, eof, stop), em, oc}), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez), SH.K(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, Rr.AHdr{}, Rr.RDone{}, em, oc))
    case Rr.AFirst{}:
      match h:
        case (+P, +u0):
          match u0:
            case (+p, +u1):
              match u1:
                case (+os, +u2):
                  match u2:
                    case (+pos, +u3):
                      match u3:
                        case (+done, +u4):
                          match u4:
                            case (+Y, +u5):
                              match u5:
                                case (+orest, +u6):
                                  match u6:
                                    case (+ez, +u7):
                                      Equal.trans(Bool, Lp.stk(C.Ch{C.stepj(Rr.AFirst{}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}), Lp.stk(C.Ch{C.stepj(Rr.AFirst{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof, stop), em, oc}), False{}, Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{C.stepj(Rr.AFirst{}, w, crc, cnt, total, from, lim, eof, stop), em, oc}), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez), SH.K(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), total, eof, Rr.AFirst{}, Rr.RBadData{}, em, oc))
    case Rr.AScan{+flg, +hp}:
      match h:
        case (+P, +u0):
          match u0:
            case (+p, +u1):
              match u1:
                case (+os, +u2):
                  match u2:
                    case (+pos, +u3):
                      match u3:
                        case (+done, +u4):
                          match u4:
                            case (+X, +u5):
                              match u5:
                                case (+R, +u6):
                                  match u6:
                                    case (+o, +u7):
                                      match u7:
                                        case (+tl, +u8):
                                          match u8:
                                            case (+o2, +u9):
                                              match u9:
                                                case (+ez, +u10):
                                                  Equal.trans(Bool, Lp.stk(C.Ch{C.stepj(Rr.AScan{flg, hp}, zz, crc, cnt, total, from, lim, eof, stop), em, oc}), Lp.stk(C.Ch{C.stepj(Rr.AScan{flg, hp}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), crc, cnt, total, from, lim, eof, stop), em, oc}), False{}, Equal.cong(W.Wz, Bool, w => Lp.stk(C.Ch{C.stepj(Rr.AScan{flg, hp}, w, crc, cnt, total, from, lim, eof, stop), em, oc}), zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), ez), SN.K(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), flg, hp, crc, cnt, total, eof, em, oc))

# Exported: a live chain with its invariant, at a place in its view: so it
# is after a step
def NSTK.C(+KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +Wb: List<&2, U32>, c: C.Ch, +hc: Lr.CI.r(c, KM, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hg: {Lr.cgo(c) == True{} : Bool}, +hk: {Lp.stk(c) == False{} : Bool}) -> {Lp.stk(C.on(c, lim, stop)) == False{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
          match st:
            case Rr.RGo{}:
              match hc:
                case (+he, +h1):
                  match h1:
                    case (+hs, +ra):
                      %Equal.sym(Bool, eof2, eof, he) : {Lp.stk(C.Ch{C.stepj(at, zz, crc, cnt, total, from, lim, _, stop), em, oc}) == False{} : Bool}
                      NSTK(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, G, out, m, zz, crc, cnt, total, from, at, em, oc, eof2, ra, hk)
            case Rr.RFull{}:
              Nt.clash.ft({Lp.stk(C.on(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, em, oc}, lim, stop)) == False{} : Bool}, hg)
            case Rr.RIn{}:
              Nt.clash.ft({Lp.stk(C.on(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, em, oc}, lim, stop)) == False{} : Bool}, hg)
            case Rr.RDone{}:
              Nt.clash.ft({Lp.stk(C.on(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, em, oc}, lim, stop)) == False{} : Bool}, hg)
            case Rr.RBadCrc{}:
              Nt.clash.ft({Lp.stk(C.on(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, em, oc}, lim, stop)) == False{} : Bool}, hg)
            case Rr.RBadSize{}:
              Nt.clash.ft({Lp.stk(C.on(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, em, oc}, lim, stop)) == False{} : Bool}, hg)
            case Rr.RBadData{}:
              Nt.clash.ft({Lp.stk(C.on(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, em, oc}, lim, stop)) == False{} : Bool}, hg)

# the cut keeps the reader
def RBF(cw: W.Cw, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {Lp.stk(C.rb_fin(cw, D.Br{a, bp, n, buf, bc}, pos, ph, last, crc, cnt, total, at, eof, st, em, oc)) == Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) : Bool}:
  match cw:
    case W.Cw{src, dst}:
      {==}

def RBG(big: Bool, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +e: Nat) -> {Lp.stk(C.rb_go(big, D.Br{a, bp, n, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)) == Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) : Bool}:
  match big:
    case True{}:
      RBF(C.lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, (pos - C.hist() : U32), 0), a, bp, n, buf, bc, pos, ph, last, crc, cnt, total, at, eof, st, em, oc)
    case False{}:
      {==}

# Exported: rebase keeps stk
def RBK(c: C.Ch, +e: Nat) -> {Lp.stk(C.rebase(c, e)) == Lp.stk(c) : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, eof, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              match br:
                case D.Br{a, +bp, +n, +buf, +bc}:
                  RBG(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)

def OR3(a: Bool, b: Bool, c: Bool, +h: {Bool.or(a, Bool.or(b, c)) == True{} : Bool}, +hc: {c == False{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match c:
            case True{}:
              Nt.clash.ft({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hc))
            case False{}:
              h

# Exported: ONG's outcome without stk: progress or done
def ONQ(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c6: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +L: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Lr.CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m2), _ => {Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(Lr.cps(c6), Pk.lenn(G)))), Lp.dn(C.place(c4, base), stop)) == True{} : Bool}>>

def ONN(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c5: C.Ch, c6: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +L: Nat, +m: Nat, h: Lp.ONR(c, c2, c3, c4, c5, c6, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, L, m), +hs: {Lp.stk(c5) == False{} : Bool}) -> ONQ(c, c2, c3, c4, c6, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, L, m):
  match h:
    case (+m2, +h1):
      match h1:
        case (+ci, +hor):
          (m2, (ci, OR3(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(Lr.cps(c6), Pk.lenn(G)))), Lp.dn(C.place(c4, base), stop), Lp.stk(c5), hor, hs)))
