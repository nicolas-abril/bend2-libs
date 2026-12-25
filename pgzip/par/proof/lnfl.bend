# No step of the chain leaves it at RFull (PAR-PLAN.md 10): the chain's
# reader stops for room only inside a step (chain.bend's alive makes it live
# again), so a round never ends at RFull, where the next view's swap could
# not say where its bits are. Written by gen_lnfl.py.
# NFA: one adv step from a chain not at RFull is not at RFull. NFS: swap
# keeps it.
import Base
import ../../../byte-words/words.bend as Words
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/head.bend as Gzh
import ../../../proof-kit/nat.bend as Nt
import ../../seg.bend as SG
import ../chain.bend as C
import ./lplace.bend as Lp

def nf(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RFull{}:
      False{}
    case r:
      True{}

def nfr(rd: Rr.Rd) -> Bool:
  match rd:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      nf(st)

# Exported: the chain's reader is not at RFull
def nfc(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      nfr(rd)

def sn(s: Rr.Rs & Bool) -> Bool:
  match s:
    case (st, +go):
      nf(st)

def RIN(+eof: Bool) -> {nf(Rr.rin(eof)) == True{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      {==}

# The place after no step
# -----------------------

def NP3.K0(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32, +h: {sn(s) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.pp3(s, a, p, br, o, pos, last, crc, cnt, total, from, eof, em, oc, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match s:
    case (st, +go):
      match p:
        case (ph, +hd):
          match br:
            case D.Br{i, +bp, n, buf, +bc}:
              h

def NP2.K0(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32, +h: {sn(s) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.pp2(a, s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match a:
    case (at, +m):
      NP3.K0(s, at, C.in_mem(m, ph), br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, h)

def NPRD0(rd: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32, +h: {nfr(rd) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{rd, em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match rd:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      match zz:
        case W.Wz{br, o, +pos, ph, +last}:
          match st:
            case Rr.RGo{}:
              NP2.K0(C.is_mem(at), C.live(Rr.RGo{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
            case Rr.RFull{}:
              Nt.clash.ft({nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}, h)
            case Rr.RIn{}:
              NP2.K0(C.is_mem(at), C.live(Rr.RIn{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
            case Rr.RDone{}:
              NP2.K0(C.is_mem(at), C.live(Rr.RDone{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
            case Rr.RBadCrc{}:
              NP2.K0(C.is_mem(at), C.live(Rr.RBadCrc{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
            case Rr.RBadSize{}:
              NP2.K0(C.is_mem(at), C.live(Rr.RBadSize{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
            case Rr.RBadData{}:
              NP2.K0(C.is_mem(at), C.live(Rr.RBadData{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})

# The steps
# ---------

def NPA(r: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{C.alive(r), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
      match st:
        case Rr.RGo{}:
          NPRD0(Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RGo{}}, em, oc, lim, e, stop, base, {==})
        case Rr.RFull{}:
          NPRD0(Rr.Rd{W.resume(zz), crc, cnt, total, from, at, eof, Rr.RGo{}}, em, oc, lim, e, stop, base, {==})
        case Rr.RIn{}:
          NPRD0(Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RIn{}}, em, oc, lim, e, stop, base, {==})
        case Rr.RDone{}:
          NPRD0(Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RDone{}}, em, oc, lim, e, stop, base, {==})
        case Rr.RBadCrc{}:
          NPRD0(Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}, em, oc, lim, e, stop, base, {==})
        case Rr.RBadSize{}:
          NPRD0(Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadSize{}}, em, oc, lim, e, stop, base, {==})
        case Rr.RBadData{}:
          NPRD0(Rr.Rd{zz, crc, cnt, total, from, at, eof, Rr.RBadData{}}, em, oc, lim, e, stop, base, {==})

def NPSM(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +sj: U32, +seen: U32, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{C.seg_mem(z, crc, cnt, total, from, lim, eof, sj, seen), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match z:
    case W.Wz{br, out, +pos, ph, last}:
      match br:
        case D.Br{a, +bp, +n, buf, +bc}:
          NPA(Rr.mem_new(SG.seg(Rr.fuel(n, lim), W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}, lim, eof, sj, Rr.mem_floor(from, seen)), crc, cnt, total, from, eof, seen), em, oc, lim, e, stop, base)

def TRCO(ok: Bool, a: Array<U32>, out: Array<U32>, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.tr_crc_ok(ok, a, out, x, pos, n, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match ok:
    case True{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, (x + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}}, em, oc, lim, e, stop, base, {==})
    case False{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, x, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}}, em, oc, lim, e, stop, base, {==})

def TRC(r: Array<U32> & U32, out: Array<U32>, +crc: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.tr_crc(r, out, crc, x, pos, n, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case (a, +c):
      TRCO(U32.is_eq(c, crc), a, out, x, pos, n, total, eof, em, oc, lim, e, stop, base)

def TRSO(ok: Bool, a: Array<U32>, out: Array<U32>, +crc: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.tr_size_ok(ok, a, out, crc, x, pos, n, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match ok:
    case True{}:
      TRC(Words.le32_at(a, x), out, crc, x, pos, n, total, eof, em, oc, lim, e, stop, base)
    case False{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, x, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadSize{}}, em, oc, lim, e, stop, base, {==})

def TRSZ(r: Array<U32> & U32, out: Array<U32>, +crc: U32, +cnt: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.tr_size(r, out, crc, cnt, x, pos, n, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case (a, +s):
      TRSO(U32.is_eq(s, cnt), a, out, crc, x, pos, n, total, eof, em, oc, lim, e, stop, base)

def TRA(ok: Bool, a: Array<U32>, out: Array<U32>, +crc: U32, +cnt: U32, +x: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.tr_at(ok, a, out, crc, cnt, x, pos, n, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match ok:
    case True{}:
      TRSZ(Words.le32_at(a, (x + 4 : U32)), out, crc, cnt, x, pos, n, total, eof, em, oc, lim, e, stop, base)
    case False{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, x, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}}, em, oc, lim, e, stop, base, {==})

def STL(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.st_trl(z, crc, cnt, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match z:
    case W.Wz{br, out, +pos, ph, last}:
      match br:
        case D.Br{a, +bp, +n, buf, +bc}:
          TRA(eof || U32.is_le((bp + 8 : U32), n) && U32.is_le(bp, (bp + 8 : U32)), a, out, crc, cnt, bp, pos, n, total, eof, em, oc, lim, e, stop, base)

def HDHC(r: Array<U32> & Bool, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.hd_hc(r, out, p, q, pos, n, total, eof, at), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case (a, ok):
      match ok:
        case True{}:
          NPRD0(Rr.Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}, em, oc, lim, e, stop, base, {==})
        case False{}:
          NPRD0(Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, Rr.RBadData{}}, em, oc, lim, e, stop, base, {==})

def HDS(r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.hd_scan(r, out, p, pos, n, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case (a, +flg):
      NPRD0(Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, eof, Rr.RGo{}}, em, oc, lim, e, stop, base, {==})

def HDOK(ok: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.hd_ok(ok, a, out, p, q, pos, n, total, eof, at), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match ok:
    case True{}:
      HDHC(Gzh.hcrc_at(a, p, q), out, p, q, pos, n, total, eof, at, em, oc, lim, e, stop, base)
    case False{}:
      HDS(Words.byte_at(a, (p + 3 : U32)), out, p, pos, n, total, eof, em, oc, lim, e, stop, base)

def HDF(r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.hd_fits(r, out, p, pos, n, total, eof, at), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case (a, +q):
      HDOK(eof || U32.is_le((q + 1024 : U32), n) && U32.is_le(p, q), a, out, p, q, pos, n, total, eof, at, em, oc, lim, e, stop, base)

def HDM(r: Array<U32> & Bool, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.hd_magic(r, out, p, pos, n, total, eof, at), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match r:
    case (a, ok):
      match ok:
        case True{}:
          HDF(Gzh.gz_body_at(a, p, n), out, p, pos, n, total, eof, at, em, oc, lim, e, stop, base)
        case False{}:
          NPRD0(Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RBadData{}}, em, oc, lim, e, stop, base, {==})

def HDA(end: Bool, room: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs, +hok: {nf(ok) == True{} : Bool}, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.hd_at(end, room, a, out, p, pos, n, total, eof, at, ok), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match end:
    case True{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, ok}, em, oc, lim, e, stop, base, hok)
    case False{}:
      match room:
        case True{}:
          HDM(Gzh.magic_at(a, p), out, p, pos, n, total, eof, at, em, oc, lim, e, stop, base)
        case False{}:
          NPRD0(Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, Rr.RIn{}}, em, oc, lim, e, stop, base, {==})

def STH(z: W.Wz, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs, +hok: {nf(ok) == True{} : Bool}, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.st_hdr(z, total, eof, at, ok), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match z:
    case W.Wz{br, out, +pos, ph, last}:
      match br:
        case D.Br{a, +bp, +n, buf, +bc}:
          HDA(eof && U32.is_eq(bp, n), eof || U32.is_le((bp + 4 : U32), n) && U32.is_le(bp, (bp + 4 : U32)), a, out, bp, pos, n, total, eof, at, ok, hok, em, oc, lim, e, stop, base)

def SCO(ok: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.sc_ok(ok, a, out, q, pos, n, flg, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match ok:
    case True{}:
      NPRD0(Rr.Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}, em, oc, lim, e, stop, base, {==})
    case False{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, q, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RIn{}}, em, oc, lim, e, stop, base, {==})

def SCA(open: Bool, good: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +bad: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.sc_at(open, good, a, out, q, pos, n, flg, hp, crc, bad, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match open:
    case False{}:
      match good:
        case True{}:
          SCO(eof || U32.is_le((q + 1024 : U32), n) && U32.is_le(q, (q + 1024 : U32)), a, out, q, pos, n, flg, total, eof, em, oc, lim, e, stop, base)
        case False{}:
          NPRD0(Rr.Rd{Rr.at_byte(a, q, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, hp}, eof, Rr.RBadData{}}, em, oc, lim, e, stop, base, {==})
    case True{}:
      NPRD0(Rr.Rd{Rr.at_byte(a, q, n, out, pos), crc, bad, total, pos, Rr.AScan{flg, hp}, eof, Rr.rin(eof)}, em, oc, lim, e, stop, base, RIN(eof))

def SCH(c: Gzh.Hc, out: Array<U32>, +q: U32, +hp: Rr.Hp, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.sc_hc(c, out, q, hp, pos, n, flg, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match c:
    case Gzh.Hc{a, +crc, +bad}:
      SCA(Rr.hs_open(hp), U32.is_eq(bad, 0), a, out, q, pos, n, flg, hp, crc, bad, total, eof, em, oc, lim, e, stop, base)

def SCE(h: Rr.Hz, out: Array<U32>, +p0: U32, +h0: Rr.Hp, +crc: U32, +bad: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.sc_end(h, out, p0, h0, crc, bad, pos, n, flg, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match h:
    case Rr.Hz{a, +q, +hp, go}:
      SCH(Gzh.hc_run(a, p0, ((q - p0 : U32) - (Rr.hc_got(flg, hp) - Rr.hc_got(flg, h0) : U32) : U32), Rr.hc_got(flg, h0), Rr.hc_got(flg, hp), crc, bad), out, q, hp, pos, n, flg, total, eof, em, oc, lim, e, stop, base)

def STS(z: W.Wz, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{Rr.st_scan(z, flg, hp, crc, cnt, total, eof), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match z:
    case W.Wz{br, out, +pos, ph, last}:
      match br:
        case D.Br{a, +bp, +n, buf, +bc}:
          SCE(Rr.hs_loop(U32.to_nat((n - bp : U32)), Rr.Hz{a, bp, hp, U32.is_lt(bp, n) && Rr.hs_open(hp)}, n, flg), out, bp, hp, crc, cnt, pos, n, flg, total, eof, em, oc, lim, e, stop, base)

def NPJ(at: Rr.At, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +sj: U32, +em: U32, -oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.Ch{C.stepj(at, z, crc, cnt, total, from, lim, eof, sj), em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      NPSM(z, crc, cnt, total, from, eof, sj, seen, em, oc, lim, e, stop, base)
    case Rr.ATrl{}:
      STL(z, crc, cnt, total, eof, em, oc, lim, e, stop, base)
    case Rr.AHdr{}:
      STH(z, total, eof, Rr.AHdr{}, Rr.RDone{}, {==}, em, oc, lim, e, stop, base)
    case Rr.AFirst{}:
      STH(z, total, eof, Rr.AFirst{}, Rr.RBadData{}, {==}, em, oc, lim, e, stop, base)
    case Rr.AScan{+flg, +hp}:
      STS(z, flg, hp, crc, cnt, total, eof, em, oc, lim, e, stop, base)

def NPON(c: C.Ch, +lim: U32, +sj: U32, +e: Nat, +stop: U32, +base: U32) -> {nfc(Lp.pc(C.adv(0n, C.adv_go(C.place(C.on(c, lim, sj), base), stop), lim, e, stop, base))) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
          NPJ(at, zz, crc, cnt, total, from, eof, sj, em, oc, lim, e, stop, base)

# One adv step
# ------------

def NFD(done: Bool, c: C.Ch, +q: U32, +at: Bool, +go: Bool, +lim: U32, +e: Nat, +stop: U32, +base: U32, +hn: {nfc(c) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(1n, C.Av{c, q, at, go, done}, lim, e, stop, base))) == True{} : Bool}:
  match done:
    case True{}:
      hn
    case False{}:
      NPON(C.rebase(c, e), lim, (stop - (base << 3n) : U32), e, stop, base)

def NFG(p: C.Pp, +lim: U32, +e: Nat, +stop: U32, +base: U32, +hn: {nfc(Lp.pc(p)) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(1n, C.adv_go(p, stop), lim, e, stop, base))) == True{} : Bool}:
  match p:
    case C.Pp{c, +q, +at, +go}:
      NFD(Bool.not(go) || at && U32.is_le(stop, q), c, q, at, go, lim, e, stop, base, hn)

def NP3.K1(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +em: U32, oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32, +h: {sn(s) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(1n, C.adv_go(C.pp3(s, a, p, br, o, pos, last, crc, cnt, total, from, eof, em, oc, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match s:
    case (st, +go):
      match p:
        case (ph, +hd):
          match br:
            case D.Br{i, +bp, n, buf, +bc}:
              NFG(C.Pp{C.Ch{Rr.Rd{W.Wz{D.Br{i, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, a, eof, st}, em, oc}, (((bp + base) << 3n) - bc : U32), hd && Bool.not(last), go}, lim, e, stop, base, h)

def NP2.K1(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +em: U32, oc: List<&1, C.Oc>, +lim: U32, +e: Nat, +stop: U32, +base: U32, +h: {sn(s) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(1n, C.adv_go(C.pp2(a, s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match a:
    case (at, +m):
      NP3.K1(s, at, C.in_mem(m, ph), br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, h)

# Exported: one adv step from a chain not at RFull is not at RFull
def NFA(c: C.Ch, +lim: U32, +e: Nat, +stop: U32, +base: U32, +hn: {nfc(c) == True{} : Bool}) -> {nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base))) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match st:
                case Rr.RGo{}:
                  NP2.K1(C.is_mem(at), C.live(Rr.RGo{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
                case Rr.RFull{}:
                  Nt.clash.ft({nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, Rr.RFull{}}, em, oc}, base), stop), lim, e, stop, base))) == True{} : Bool}, hn)
                case Rr.RIn{}:
                  NP2.K1(C.is_mem(at), C.live(Rr.RIn{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
                case Rr.RDone{}:
                  NP2.K1(C.is_mem(at), C.live(Rr.RDone{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
                case Rr.RBadCrc{}:
                  NP2.K1(C.is_mem(at), C.live(Rr.RBadCrc{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
                case Rr.RBadSize{}:
                  NP2.K1(C.is_mem(at), C.live(Rr.RBadSize{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})
                case Rr.RBadData{}:
                  NP2.K1(C.is_mem(at), C.live(Rr.RBadData{}), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, lim, e, stop, base, {==})

# Exported: swap keeps the chain off RFull
def NFS(c: C.Ch, -a: Array<U32>, +n: U32, +d: U32, +eof: Bool, +hn: {nfc(c) == True{} : Bool}) -> {nfc(C.swap(c, a, n, d, eof)) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof0, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a0, +bp, +n0, buf, +bc}:
                  match st:
                    case Rr.RGo{}:
                      {==}
                    case Rr.RFull{}:
                      Nt.clash.ft({nfc(C.swap(C.Ch{Rr.Rd{W.Wz{D.Br{a0, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RFull{}}, em, oc}, a, n, d, eof)) == True{} : Bool}, hn)
                    case Rr.RIn{}:
                      {==}
                    case Rr.RDone{}:
                      {==}
                    case Rr.RBadCrc{}:
                      {==}
                    case Rr.RBadSize{}:
                      {==}
                    case Rr.RBadData{}:
                      {==}
