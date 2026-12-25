# The chain's step at any place (PAR-PLAN.md 3, C): stepj keeps the
# reader's invariant and, while live, goes on (chstep.bend's STJ in a
# member's data, gs0's STEP elsewhere); it never stops for room (nf: only
# a member's data does, and alive makes that live).
import Base
import ../../gzip-frame/SPEC.bend as G
import ../../gzip-frame/reader.bend as Rr
import ../../gzip-frame/proof/gsa.bend as Ga
import ../../gzip-frame/proof/gsb.bend as Gb
import ../../gzip-frame/proof/gsj.bend as Gj
import ../../gzip-frame/proof/gs4.bend as R4
import ../../gzip-frame/proof/gs7.bend as R7
import ../../gzip-frame/proof/gs0.bend as R0
import ../../crc32/crc32.bend as Crc32
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/weof.bend as We
import ../../deflate/proof/wstep.bend as Ws
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ../seg.bend as SG
import ./accs.bend as As2
import ./rest.bend as Rs
import ./seg.bend as Sg
import ./segm.bend as Sm
import ../../deflate/proof/wvb.bend as Wv
import ../../gzip-frame/head.bend as Gzh
import ../../byte-words/words.bend as Words
import ./chstep.bend as Cs

# not a stop for room
def nf(r: Rr.Rd) -> Bool:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match st:
        case Rr.RFull{}:
          False{}
        case _:
          True{}

# a live reader went on (segm.bend's PG)
def gp(r: Rr.Rd, +lim: U32, +stop: U32, +m2: Nat, +m: Nat) -> Bool:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match st:
        case Rr.RGo{}:
          Sm.PG(Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, lim, stop, m2, m)
        case _:
          True{}

# Exported: what a step of the chain gives
def CSR(+KM: R4.Km, r: Rr.Rd, r2: Rr.Rd, r3: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, R4.RI(KM, r, d, z, I, N, n, eof, e, lim, Q, G, out, m2), _ => Sigma<&2, &2, {nf(r2) == True{} : Bool}, _ => {gp(r3, lim, stop, m2, m) == True{} : Bool}>>>

def ORE(a: Bool, -b: Bool, +h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.or(False{}, b) == True{} : Bool}, h)

# a leaf: a reader given by its fields, not full
def LGO(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof2: Bool, h: R4.SR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match h:
    case (+m2, q):
      match q:
        case (+ri, +hm):
          (m2, (ri, ({==}, ORE(Nat.is_lt(m2, m), Bool.and(Nat.is_eq(m2, m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(from), 258n)), Sm.atb(zz, stop))), hm))))

def isg(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case Rr.RFull{}:
      True{}
    case _:
      False{}

def LST(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof2: Bool, st: Rr.Rs, +hs: {isg(st) == False{} : Bool}, h: R4.SR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match st:
    case Rr.RGo{}:
      Arr.C1.Bool.clash.tf(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), hs)
    case Rr.RFull{}:
      Arr.C1.Bool.clash.tf(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), hs)
    case Rr.RIn{}:
      match h:
        case (+m2, q):
          match q:
            case (+ri, +hm):
              (m2, (ri, ({==}, {==})))
    case Rr.RDone{}:
      match h:
        case (+m2, q):
          match q:
            case (+ri, +hm):
              (m2, (ri, ({==}, {==})))
    case Rr.RBadCrc{}:
      match h:
        case (+m2, q):
          match q:
            case (+ri, +hm):
              (m2, (ri, ({==}, {==})))
    case Rr.RBadSize{}:
      match h:
        case (+m2, q):
          match q:
            case (+ri, +hm):
              (m2, (ri, ({==}, {==})))
    case Rr.RBadData{}:
      match h:
        case (+m2, q):
          match q:
            case (+ri, +hm):
              (m2, (ri, ({==}, {==})))

def TC(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, ok: Bool, a: Array<U32>, o: Array<U32>, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.tr_crc_ok(ok, a, o, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.tr_crc_ok(ok, a, o, b, pos, nn, total, ef), Rr.tr_crc_ok(ok, a, o, b, pos, nn, total, ef), Rr.tr_crc_ok(ok, a, o, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match ok:
    case True{}:
      LGO(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, (b + 8 : U32), nn, o, pos), 0, 0, total, pos, Rr.AHdr{}, ef, h)
    case False{}:
      LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, b, nn, o, pos), 0, 0, total, pos, Rr.ATrl{}, ef, Rr.RBadCrc{}, {==}, h)

def TR(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Array<U32> & U32, o: Array<U32>, +crc: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.tr_crc(r, o, crc, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.tr_crc(r, o, crc, b, pos, nn, total, ef), Rr.tr_crc(r, o, crc, b, pos, nn, total, ef), Rr.tr_crc(r, o, crc, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case (a, +c):
      TC(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, U32.is_eq(c, crc), a, o, b, pos, nn, total, ef, h)

def TS(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, ok: Bool, a: Array<U32>, o: Array<U32>, +crc: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.tr_size_ok(ok, a, o, crc, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.tr_size_ok(ok, a, o, crc, b, pos, nn, total, ef), Rr.tr_size_ok(ok, a, o, crc, b, pos, nn, total, ef), Rr.tr_size_ok(ok, a, o, crc, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match ok:
    case True{}:
      TR(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Words.le32_at(a, b), o, crc, b, pos, nn, total, ef, h)
    case False{}:
      LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, b, nn, o, pos), 0, 0, total, pos, Rr.ATrl{}, ef, Rr.RBadSize{}, {==}, h)

def TZ(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Array<U32> & U32, o: Array<U32>, +crc: U32, +cnt: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.tr_size(r, o, crc, cnt, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.tr_size(r, o, crc, cnt, b, pos, nn, total, ef), Rr.tr_size(r, o, crc, cnt, b, pos, nn, total, ef), Rr.tr_size(r, o, crc, cnt, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case (a, +c):
      TS(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, U32.is_eq(c, cnt), a, o, crc, b, pos, nn, total, ef, h)

def TA(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, ok: Bool, a: Array<U32>, o: Array<U32>, +crc: U32, +cnt: U32, +b: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.tr_at(ok, a, o, crc, cnt, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.tr_at(ok, a, o, crc, cnt, b, pos, nn, total, ef), Rr.tr_at(ok, a, o, crc, cnt, b, pos, nn, total, ef), Rr.tr_at(ok, a, o, crc, cnt, b, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match ok:
    case True{}:
      TZ(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Words.le32_at(a, (b + 4 : U32)), o, crc, cnt, b, pos, nn, total, ef, h)
    case False{}:
      LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, b, nn, o, pos), crc, cnt, total, pos, Rr.ATrl{}, ef, Rr.RIn{}, {==}, h)

def HC(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Array<U32> & Bool, o: Array<U32>, +p: U32, +q: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At, h: R4.SR(KM, Rr.hd_hc(r, o, p, q, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.hd_hc(r, o, p, q, pos, nn, total, ef, at), Rr.hd_hc(r, o, p, q, pos, nn, total, ef, at), Rr.hd_hc(r, o, p, q, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          LGO(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, W.Wz{D.Br{a, q, nn, 0, 0}, o, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, ef, h)
        case False{}:
          LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, p, nn, o, pos), 0, 0, total, pos, at, ef, Rr.RBadData{}, {==}, h)

def HS(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Array<U32> & U32, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.hd_scan(r, o, p, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.hd_scan(r, o, p, pos, nn, total, ef), Rr.hd_scan(r, o, p, pos, nn, total, ef), Rr.hd_scan(r, o, p, pos, nn, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case (a, +flg):
      LGO(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, p, nn, o, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, ef, h)

def HO(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, ok: Bool, a: Array<U32>, o: Array<U32>, +p: U32, +q: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At, h: R4.SR(KM, Rr.hd_ok(ok, a, o, p, q, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.hd_ok(ok, a, o, p, q, pos, nn, total, ef, at), Rr.hd_ok(ok, a, o, p, q, pos, nn, total, ef, at), Rr.hd_ok(ok, a, o, p, q, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match ok:
    case True{}:
      HC(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Gzh.hcrc_at(a, p, q), o, p, q, pos, nn, total, ef, at, h)
    case False{}:
      HS(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Words.byte_at(a, (p + 3 : U32)), o, p, pos, nn, total, ef, h)

def HF(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Array<U32> & U32, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At, h: R4.SR(KM, Rr.hd_fits(r, o, p, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.hd_fits(r, o, p, pos, nn, total, ef, at), Rr.hd_fits(r, o, p, pos, nn, total, ef, at), Rr.hd_fits(r, o, p, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case (a, +q):
      HO(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, (ef || U32.is_le((q + 1024 : U32), nn) && U32.is_le(p, q)), a, o, p, q, pos, nn, total, ef, at, h)

def HM(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Array<U32> & Bool, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At, h: R4.SR(KM, Rr.hd_magic(r, o, p, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.hd_magic(r, o, p, pos, nn, total, ef, at), Rr.hd_magic(r, o, p, pos, nn, total, ef, at), Rr.hd_magic(r, o, p, pos, nn, total, ef, at), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          HF(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Gzh.gz_body_at(a, p, nn), o, p, pos, nn, total, ef, at, h)
        case False{}:
          LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, p, nn, o, pos), 0, 0, total, pos, Rr.AHdr{}, ef, Rr.RBadData{}, {==}, h)

def HA(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, end: Bool, room: Bool, a: Array<U32>, o: Array<U32>, +p: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, at: Rr.At, ok: Rr.Rs, +hs: {isg(ok) == False{} : Bool}, h: R4.SR(KM, Rr.hd_at(end, room, a, o, p, pos, nn, total, ef, at, ok), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.hd_at(end, room, a, o, p, pos, nn, total, ef, at, ok), Rr.hd_at(end, room, a, o, p, pos, nn, total, ef, at, ok), Rr.hd_at(end, room, a, o, p, pos, nn, total, ef, at, ok), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match end:
    case True{}:
      LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, p, nn, o, pos), 0, 0, total, pos, at, ef, ok, hs, h)
    case False{}:
      match room:
        case True{}:
          HM(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Gzh.magic_at(a, p), o, p, pos, nn, total, ef, at, h)
        case False{}:
          LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, p, nn, o, pos), 0, 0, total, pos, at, ef, Rr.RIn{}, {==}, h)

def SO(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, ok: Bool, a: Array<U32>, o: Array<U32>, +q: U32, +flg: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.sc_ok(ok, a, o, q, pos, nn, flg, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.sc_ok(ok, a, o, q, pos, nn, flg, total, ef), Rr.sc_ok(ok, a, o, q, pos, nn, flg, total, ef), Rr.sc_ok(ok, a, o, q, pos, nn, flg, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match ok:
    case True{}:
      LGO(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, W.Wz{D.Br{a, q, nn, 0, 0}, o, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, ef, h)
    case False{}:
      LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, q, nn, o, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, ef, Rr.RIn{}, {==}, h)

def RIG(ef: Bool) -> {isg(Rr.rin(ef)) == False{} : Bool}:
  match ef:
    case True{}:
      {==}
    case False{}:
      {==}

def SA(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, open: Bool, good: Bool, a: Array<U32>, o: Array<U32>, +q: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +bad: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.sc_at(open, good, a, o, q, pos, nn, flg, hp, crc, bad, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.sc_at(open, good, a, o, q, pos, nn, flg, hp, crc, bad, total, ef), Rr.sc_at(open, good, a, o, q, pos, nn, flg, hp, crc, bad, total, ef), Rr.sc_at(open, good, a, o, q, pos, nn, flg, hp, crc, bad, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match open:
    case False{}:
      match good:
        case True{}:
          SO(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, (ef || U32.is_le((q + 1024 : U32), nn) && U32.is_le(q, (q + 1024 : U32))), a, o, q, flg, pos, nn, total, ef, h)
        case False{}:
          LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, q, nn, o, pos), 0, 0, total, pos, Rr.AScan{flg, hp}, ef, Rr.RBadData{}, {==}, h)
    case True{}:
      LST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.at_byte(a, q, nn, o, pos), crc, bad, total, pos, Rr.AScan{flg, hp}, ef, Rr.rin(ef), RIG(ef), h)

def SC(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, c: Gzh.Hc, o: Array<U32>, +q: U32, +flg: U32, +hp: Rr.Hp, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.sc_hc(c, o, q, hp, pos, nn, flg, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.sc_hc(c, o, q, hp, pos, nn, flg, total, ef), Rr.sc_hc(c, o, q, hp, pos, nn, flg, total, ef), Rr.sc_hc(c, o, q, hp, pos, nn, flg, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match c:
    case Gzh.Hc{a, +crc, +bad}:
      SA(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.hs_open(hp), U32.is_eq(bad, 0), a, o, q, flg, hp, crc, bad, pos, nn, total, ef, h)

def SE(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, hz: Rr.Hz, o: Array<U32>, +p0: U32, +h0: Rr.Hp, +crc: U32, +bad: U32, +flg: U32, +pos: U32, +nn: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.sc_end(hz, o, p0, h0, crc, bad, pos, nn, flg, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.sc_end(hz, o, p0, h0, crc, bad, pos, nn, flg, total, ef), Rr.sc_end(hz, o, p0, h0, crc, bad, pos, nn, flg, total, ef), Rr.sc_end(hz, o, p0, h0, crc, bad, pos, nn, flg, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match hz:
    case Rr.Hz{a, +q, +h1, go}:
      +g0 = Rr.hc_got(flg, h0)
      +g1 = Rr.hc_got(flg, h1)
      SC(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Gzh.hc_run(a, p0, ((q - p0 : U32) - (g1 - g0 : U32) : U32), g0, g1, crc, bad), o, q, flg, h1, pos, nn, total, ef, h)

def ST(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.st_trl(zz, crc, cnt, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.st_trl(zz, crc, cnt, total, ef), Rr.st_trl(zz, crc, cnt, total, ef), Rr.st_trl(zz, crc, cnt, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          TA(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, (ef || U32.is_le((p + 8 : U32), nn) && U32.is_le(p, (p + 8 : U32))), a, o, crc, cnt, p, pos, nn, total, ef, h)

def SH(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, zz: W.Wz, +total: U32, +ef: Bool, at: Rr.At, ok: Rr.Rs, +hs: {isg(ok) == False{} : Bool}, h: R4.SR(KM, Rr.st_hdr(zz, total, ef, at, ok), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.st_hdr(zz, total, ef, at, ok), Rr.st_hdr(zz, total, ef, at, ok), Rr.st_hdr(zz, total, ef, at, ok), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          HA(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, (ef && U32.is_eq(p, nn)), (ef || U32.is_le((p + 4 : U32), nn) && U32.is_le(p, (p + 4 : U32))), a, o, p, pos, nn, total, ef, at, ok, hs, h)

def SN(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, zz: W.Wz, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +ef: Bool, h: R4.SR(KM, Rr.st_scan(zz, flg, hp, crc, cnt, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, m))
    -> CSR(KM, Rr.st_scan(zz, flg, hp, crc, cnt, total, ef), Rr.st_scan(zz, flg, hp, crc, cnt, total, ef), Rr.st_scan(zz, flg, hp, crc, cnt, total, ef), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      match br:
        case D.Br{a, +p, +nn, +buf, +bc}:
          SE(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, Rr.hs_loop(U32.to_nat((nn - p : U32)), Rr.Hz{a, p, hp, (U32.is_lt(p, nn) && Rr.hs_open(hp))}, nn, flg), o, p, hp, crc, cnt, flg, pos, nn, total, ef, h)

# a member's data: live
def MG(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +stop: U32, +m: Nat, r: Rr.Rd, h: Sm.SMR(KM, r, r, r, d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m))
    -> CSR(KM, r, r, r, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match st:
        case Rr.RGo{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      (m2, (ri, ({==}, hg)))
        case Rr.RFull{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      Nt.clash.ft(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), Rr.RFull{}, Rr.RGo{}, es))
        case Rr.RIn{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      Nt.clash.ft(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), Rr.RIn{}, Rr.RGo{}, es))
        case Rr.RDone{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      Nt.clash.ft(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), Rr.RDone{}, Rr.RGo{}, es))
        case Rr.RBadCrc{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      Nt.clash.ft(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), Rr.RBadCrc{}, Rr.RGo{}, es))
        case Rr.RBadSize{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      Nt.clash.ft(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), Rr.RBadSize{}, Rr.RGo{}, es))
        case Rr.RBadData{}:
          match h:
            case (+m2, +q0):
              match q0:
                case (+ri, +q1):
                  match q1:
                    case (+es, +hg):
                      Nt.clash.ft(CSR(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), Rr.RBadData{}, Rr.RGo{}, es))

# gs0's STEP with the static facts in one value
def STE(+KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hf: {eof == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, at: Rr.At, h: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(KM, Rr.step(at, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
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
                                                                                      R0.STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, at, h)

# Exported: the chain's step keeps the invariant and goes on
def CST(+KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hf: {eof == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, at: Rr.At, h: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> CSR(KM, C.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), C.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), C.stepj(at, zz, crc, cnt, total, from, lim, eof, stop), d, z, I, N, n, eof, e, lim, Q, G, out, stop, m):
  match at:
    case Rr.AMem{+seen}:
      MG(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Cs.STJ(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, G, out, m, zz, crc, cnt, total, from, h))
    case Rr.ATrl{}:
      ST(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, crc, cnt, total, eof, STE(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.ATrl{}, h))
    case Rr.AHdr{}:
      SH(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, total, eof, Rr.AHdr{}, Rr.RDone{}, {==}, STE(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.AHdr{}, h))
    case Rr.AFirst{}:
      SH(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, total, eof, Rr.AFirst{}, Rr.RBadData{}, {==}, STE(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.AFirst{}, h))
    case Rr.AScan{+flg, +hp}:
      SN(KM, d, z, I, N, n, eof, e, lim, Q, G, out, stop, m, zz, flg, hp, crc, cnt, total, eof, STE(KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, hW, hNU, hK, G, out, zz, crc, cnt, total, from, m, Rr.AScan{flg, hp}, h))
