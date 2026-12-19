# gzip-frame soundness, a member's glue to deflate's member soundness
# (PROOF-PLAN S6, xgs 3; deflate/proof/s5mtop.bend's MSOUND):
# - KVM: the continuation MSOUND tests a run's result with (s5jm's kv:
#   the stream's end exactly at zn, a full output window not far past the
#   input's end, the input short before its end, then the caller's Kx) is
#   what the frame's own step after the run (reader.bend's mem_ph, as
#   mem_new calls it: gsm's MN) needs to stay live, given the two facts the
#   frame shows from its later steps (kside: at the stream's end zn is
#   where the trailer starts; a full window at eof has the reader within 4
#   bytes of the window's end) and Kx;
# - MTR: the trailer the reader passed (gx1's TRI: le32 of its CRC register
#   and count) is SPEC.bend's trailer of o when the register and the count
#   are o's (Member's ht).
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gcf1.bend as Gc1
import ./gsj.bend as Gj
import ../../crc32/crc32.bend as Crc32
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/cs12.bend as C12
import ../../deflate/proof/s5jm.bend as J
import ../../deflate/window.bend as W
import ../../deflate/deflate.bend as D
import ../../deflate/wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# The continuation
# ----------------

# a status the frame goes on from (not damage)
def live(st: Rr.Rs) -> Bool:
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

def rst(r: Rr.Rd) -> Rr.Rs:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      st

# what the frame shows of a run's result from its later steps: at the
# stream's end, the end is zn; a full window at eof, the reader at most 4
# bytes past the window's end
def kside(y: W.Wz, +inb: U64.U64, +eof: Bool, +zn: U64.U64) -> Bool:
  match y:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, +bp, +n, buf, +bc}:
          match ph:
            case W.PEnd{}:
              U64.eq(Wd.end_at(U32.is_lt(bp, (bc >> 3n : U32)), inb, bp, (bc >> 3n : U32)), zn)
            case W.PFull{q}:
              Bool.not(Bool.and(eof, U32.is_lt((n + 4 : U32), bp)))
            case _:
              True{}

# both sides of an and (erased: only their proofs are used)
def ANDE(-a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

def BAD(-A: Type, +h: {False{} == True{} : Bool}) -> A:
  Nt.clash.ft(A, h)

# Exported: the frame live after a run's result y (mem_ph, whatever the
# window it CRCs and counts), its later facts, and Kx(y): MSOUND's test
def KVM(-Kx: W.Wz -> Bool, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -out: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, -out2: Array<U32>, +crc: U32, +cnt: U32, +total: U32, eof: Bool, +seen: U32, +inb: U64.U64, +zn: U64.U64,
    +hl: {live(rst(Rr.mem_ph(ph, D.Br{a, bp, n, buf, bc}, out2, pos, last, crc, cnt, total, eof, seen))) == True{} : Bool},
    +hs: {kside(W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}, inb, eof, zn) == True{} : Bool},
    +hk: {Kx(W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}) == True{} : Bool})
    -> {J.kv(Kx, W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}, inb, eof, zn) == True{} : Bool}:
  match ph, last:
    case W.PEnd{}, True{}:
      ANDE(U64.eq(Wd.end_at(U32.is_lt(bp, (bc >> 3n : U32)), inb, bp, (bc >> 3n : U32)), zn), Kx(W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PEnd{}, True{}}), hs, hk)
    case W.PEnd{}, False{}:
      BAD({J.kv(Kx, W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PEnd{}, False{}}, inb, eof, zn) == True{} : Bool}, hl)
    case W.PFull{q}, l:
      ANDE(Bool.not(Bool.and(eof, U32.is_lt((n + 4 : U32), bp))), Kx(W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PFull{q}, l}), hs, hk)
    case W.PIn{q}, l:
      match eof:
        case True{}:
          BAD({J.kv(Kx, W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PIn{q}, l}, inb, True{}, zn) == True{} : Bool}, hl)
        case False{}:
          hk
    case W.PHead{}, l:
      BAD({J.kv(Kx, W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PHead{}, l}, inb, eof, zn) == True{} : Bool}, hl)
    case W.PHuf{hs0}, l:
      BAD({J.kv(Kx, W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PHuf{hs0}, l}, inb, eof, zn) == True{} : Bool}, hl)
    case W.PSto{left}, l:
      BAD({J.kv(Kx, W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, W.PSto{left}, l}, inb, eof, zn) == True{} : Bool}, hl)

# The trailer
# -----------

# Exported: the trailer as the reader passed it (gx1's TRI), its CRC
# register and count o's: SPEC.bend's trailer of o (Member's ht)
def MTR(+o: List<&2, U32>, +hob: {Sp.is_bytes(o) == True{} : Bool}, +crc: U32, +cnt: U32, +ec: {crc == Crc32.list(0, o) : U32}, +en: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, +after: List<&2, U32>, +tl: List<&2, U32>,
    +ht: {after == List.append(&2, U32, G.le32(crc), List.append(&2, U32, G.le32(cnt), tl)) : List<&2, U32>})
    -> {after == List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, o))), tl)) : List<&2, U32>}:
  +S = U32.from_nat(List.length(&2, U32, o))
  +eo = Equal.trans(U32, crc, Crc32.list(0, o), G.crc32(o), ec, Equal.sym(U32, G.crc32(o), Crc32.list(0, o),
    Equal.trans(U32, G.crc32(o), G.crc32(BL.bytes(o)), Crc32.list(0, o), Equal.cong(List<&2, U32>, U32, l => G.crc32(l), o, BL.bytes(o), Equal.sym(List<&2, U32>, BL.bytes(o), o, C12.bytes.id(o, hob))), Gc1.CRC(o))))
  +e1 = Equal.cong(U32, List<&2, U32>, x => List.append(&2, U32, G.le32(x), List.append(&2, U32, G.le32(cnt), tl)), crc, G.crc32(o), eo)
  +e2 = Equal.cong(U32, List<&2, U32>, x => List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(x), tl)), cnt, S, en)
  Equal.trans(List<&2, U32>, after, List.append(&2, U32, G.le32(crc), List.append(&2, U32, G.le32(cnt), tl)), List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(S), tl)), ht,
    Equal.trans(List<&2, U32>, List.append(&2, U32, G.le32(crc), List.append(&2, U32, G.le32(cnt), tl)), List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(cnt), tl)), List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(S), tl)), e1, e2))
