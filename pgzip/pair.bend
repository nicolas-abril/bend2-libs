# One segment decoded after two histories at once (PAR-PLAN.md, A16). A
# speculative segment does not know the 32 KiB before it, so it is decoded
# after markers. A marker does not fit a byte; instead of 16-bit lanes,
# each element is kept as two bytes in two output arrays, its planes, and
# the two histories hold the markers' planes. What is written never
# decides what is read next, so each plane is exactly what seg.bend's
# byte decoder writes after that plane's history (proof/pair.bend): the
# Huffman decoding is done once, the writes twice. A literal writes the
# same byte to both planes, and a marker's planes differ (planes.bend).
import Base
import ../byte-words/words.bend as Words
import ../deflate/deflate.bend as D
import ../deflate/window.bend as W
import ./seg.bend as SG

# window.bend's Wz with two output arrays
type Wz2 is Type:
  Wz2{br: D.Br, o1: Array<U32>, o2: Array<U32>, pos: U32, ph: W.Ph, last: Bool}

# Huffman symbols (deflate.bend's codes, writing twice)
# ----------------

type Cd2 is Type:
  Cd2{br: D.Br, o1: Array<U32>, o2: Array<U32>, pos: U32, last: Bool, hs: D.Hs, done: Bool}

def copy2(br: D.Br, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +pos: U32, +len: U32, +dist: U32, last: Bool) -> Cd2:
  Cd2{br, D.cp_out(D.copy_pick(len, o1, pos, dist, U32.is_ge(dist, 4) && U32.is_ge(len, 4))), D.cp_out(D.copy_pick(len, o2, pos, dist, U32.is_ge(dist, 4) && U32.is_ge(len, 4))), (pos + len : U32), last, D.Hs{lit, dst}, False{}}

def dist_fin2(r: D.Br & U32, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +pos: U32, +len: U32, +dbase: U32, last: Bool) -> Cd2:
  (br, extra) = r
  copy2(br, lit, dst, o1, o2, pos, len, (dbase + extra : U32), last)

def dist_sym2(d: D.Hd, lit: D.Huf, o1: Array<U32>, o2: Array<U32>, +pos: U32, +len: U32, last: Bool) -> Cd2:
  match d:
    case D.Hd{br, dst, sym}:
      +c = sym
      dist_fin2(D.br_bits(U32.to_nat((c >> 16n : U32)), br), lit, dst, o1, o2, pos, len, (c .&. 65535 : U32), last)

def len_fin2(r: D.Br & U32, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +pos: U32, +lbase: U32, last: Bool) -> Cd2:
  (br, extra) = r
  dist_sym2(D.huf_rdec(br, dst, True{}), lit, o1, o2, pos, (lbase + extra : U32), last)

def sym_run2(lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +pos: U32, +sym: U32, last: Bool) -> Cd2:
  match lit_, eob:
    case True{}, k:
      Cd2{br, D.inf_put(o1, pos, sym), D.inf_put(o2, pos, sym), (pos + 1 : U32), last, D.Hs{lit, dst}, False{}}
    case False{}, True{}:
      Cd2{br, o1, o2, pos, last, D.Hs{lit, dst}, True{}}
    case False{}, False{}:
      len_fin2(D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), lit, dst, o1, o2, pos, (sym .&. 511 : U32), last)

def sym_step2(d: D.Hd, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool) -> Cd2:
  match d:
    case D.Hd{br, lit, sym}:
      +v = sym
      sym_run2(U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, o1, o2, pos, v, last)

def code_step2(br: D.Br, hs: D.Hs, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool) -> Cd2:
  match hs:
    case D.Hs{lit, dst}:
      sym_step2(D.huf_rdec(br, lit, False{}), dst, o1, o2, pos, last)

def codes2(n: Nat, st: Cd2) -> Cd2:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cd2{br, o1, o2, pos, last, hs, done}:
      match done:
        case True{}:
          Cd2{br, o1, o2, pos, last, hs, True{}}
        case False{}:
          codes2(p, code_step2(br, hs, o1, o2, pos, last))

# Stored bytes (deflate.bend's stored_words and stored_copy, writing twice)
# ------------

type In2 is Type:
  In2{br: D.Br, o1: Array<U32>, o2: Array<U32>, pos: U32, last: Bool}

def sput2(r: Array<U32> & U32, +pos: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool) -> In2:
  (a, b) = r
  +v = b
  In2{D.Br{a, (pos + 1 : U32), n, 0, 0}, D.inf_put(o1, at, v), D.inf_put(o2, at, v), (at + 1 : U32), last}

def sbyte2(br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool) -> In2:
  match br:
    case D.Br{a, p, n, buf, cnt}:
      +pp = p
      sput2(Words.byte_at(a, pp), pp, n, o1, o2, pos, last)

def scopy2(n: Nat, st: In2) -> In2:
  match n, st:
    case 0n, r:
      r
    case 1n+p, In2{br, o1, o2, pos, last}:
      scopy2(p, sbyte2(br, o1, o2, pos, last))

def sword2(r: Array<U32> & U32, +pos: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool) -> In2:
  (a, b) = r
  +v = b
  In2{D.Br{a, (pos + 4 : U32), n, 0, 0}, D.inf_word(o1, at, v), D.inf_word(o2, at, v), (at + 4 : U32), last}

def sword_at2(br: D.Br, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool) -> In2:
  match br:
    case D.Br{a, pos, n, buf, cnt}:
      +p = pos
      sword2(Words.le32_at(a, p), p, n, o1, o2, at, last)

def swords2(n: Nat, st: In2) -> In2:
  match n, st:
    case 0n, r:
      r
    case 1n+p, In2{br, o1, o2, pos, last}:
      swords2(p, sword_at2(br, o1, o2, pos, last))

# Slices (window.bend's slice)
# ------

def wc_of2(cd: Cd2) -> Wz2:
  match cd:
    case Cd2{br, o1, o2, pos, last, hs, done}:
      match done:
        case True{}:
          Wz2{br, o1, o2, pos, W.PHead{}, last}
        case False{}:
          Wz2{br, o1, o2, pos, W.PHuf{hs}, last}

def wc_run2(full: Bool, short: Bool, +k: U32, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, hs: D.Hs, last: Bool) -> Wz2:
  match full, short:
    case True{}, x:
      Wz2{br, o1, o2, pos, W.PFull{W.PHuf{hs}}, last}
    case False{}, True{}:
      Wz2{br, o1, o2, pos, W.PIn{W.PHuf{hs}}, last}
    case False{}, False{}:
      wc_of2(codes2(U32.to_nat(k), Cd2{br, o1, o2, pos, last, hs, False{}}))

def sl_huf2(r: D.Br & U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +lim: U32) -> Wz2:
  (br, bud) = r
  +b = bud
  +kr = (W.room(pos, lim) / 258 : U32)
  +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
  +k = W.min(kr, ki)
  wc_run2(U32.is_eq(kr, 0), U32.is_eq(k, 0), k, br, o1, o2, pos, hs, last)

def wh_go2(empty: Bool, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, +len: U32, last: Bool) -> Wz2:
  match empty:
    case True{}:
      Wz2{br, o1, o2, pos, W.PHead{}, last}
    case False{}:
      Wz2{br, o1, o2, pos, W.PSto{len}, last}

def ws_of2(st: In2, +rest: U32) -> Wz2:
  match st:
    case In2{br, o1, o2, pos, last}:
      wh_go2(U32.is_eq(rest, 0), br, o1, o2, pos, rest, last)

def ws_run2(full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool) -> Wz2:
  match full, short:
    case True{}, x:
      Wz2{br, o1, o2, pos, W.PFull{W.PSto{left}}, last}
    case False{}, True{}:
      Wz2{br, o1, o2, pos, W.PIn{W.PSto{left}}, last}
    case False{}, False{}:
      ws_of2(scopy2(U32.to_nat((m .&. 3 : U32)), swords2(U32.to_nat((m >> 2n : U32)), In2{br, o1, o2, pos, last})), (left - m : U32))

def sl_sto2(r: D.Br & U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, +left: U32, last: Bool, +lim: U32, +eof: Bool) -> Wz2:
  (br, bud) = r
  +bb = bud
  +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
  +rr = W.room(pos, lim)
  +m = W.min(W.min(left, rr), a)
  ws_run2(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, o1, o2, pos, last)

# the second plane put back beside a state of the first (a block header
# writes nothing)
def beside(z: W.Wz, o2: Array<U32>) -> Wz2:
  match z:
    case W.Wz{br, o1, pos, ph, last}:
      Wz2{br, o1, o2, pos, ph, last}

# a block header at a boundary that is not seg's stop
def pre2(r: D.Br & Bool, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool) -> Wz2:
  beside(SG.seg_pre(r, o1, pos, last, lim, eof, 0), o2)

# seg.bend's seg, on both planes
def seg2(fuel: Nat, z: Wz2, +lim: U32, +eof: Bool, +stop: U32) -> Wz2:
  match fuel, z:
    case 0n, r:
      r
    case 1n+p, Wz2{br, o1, o2, pos, ph, last}:
      match ph:
        case W.PEnd{}:
          Wz2{br, o1, o2, pos, W.PEnd{}, last}
        case W.PFull{q}:
          Wz2{br, o1, o2, pos, W.PFull{q}, last}
        case W.PIn{q}:
          Wz2{br, o1, o2, pos, W.PIn{q}, last}
        case W.PHead{}:
          +l = last
          seg2(p, pre2(SG.at_stop(br, l, stop), o1, o2, pos, l, lim, eof), lim, eof, stop)
        case W.PHuf{hs}:
          seg2(p, sl_huf2(W.avail(br, eof), o1, o2, pos, hs, last, lim), lim, eof, stop)
        case W.PSto{left}:
          seg2(p, sl_sto2(W.avail(br, eof), o1, o2, pos, left, last, lim, eof), lim, eof, stop)
