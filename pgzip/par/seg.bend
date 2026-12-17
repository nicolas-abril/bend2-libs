# Proved (proof/: lstored, lhuf, lstep and lseg); chain.bend, which uses it, is not yet.
# Segments decoded into 16-bit lanes (lane.bend): seg.bend's, from a block
# boundary to the first one at or past a stop bit, the lanes' room or the
# view's end. A state is window.bend's Wz whose output array holds lanes;
# block headers write nothing, so they are window.bend's own slices.
import Base
import ../../byte-words/words.bend as Words
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../seg.bend as SG
import ./lane.bend as Ln

# Stored bytes
# ------------

# two lanes set
def two_put(r: Array<U32> & U32, +q: U32, +v: U32, odd: Bool) -> Array<U32>:
  match r, odd:
    case (o, old), True{}:
      Array.set(U32, Array.set(U32, o, q, ((old .&. 65535) .|. (v << 16n) : U32)), (q + 1 : U32), (v >> 16n : U32))
    case (o, old), False{}:
      Array.set(U32, o, q, v)

def put2(o: Array<U32>, +pos: U32, +v: U32) -> Array<U32>:
  +q = (pos >> 1n : U32)
  two_put(Array.get(U32, o, q), q, v, U32.is_eq((pos .&. 1 : U32), 1))

def st_put(r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> D.Inf:
  (a, b) = r
  D.Inf{D.Br{a, (pos + 1 : U32), n, 0, 0}, Ln.put(out, at, b), cap, (at + 1 : U32), last}

def st_byte(br: D.Br, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> D.Inf:
  match br:
    case D.Br{a, p, n, buf, cnt}:
      +pp = p
      st_put(Words.byte_at(a, pp), pp, n, out, cap, pos, last)

def st_copy(n: Nat, st: D.Inf) -> D.Inf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, D.Inf{br, out, cap, pos, last}:
      st_copy(p, st_byte(br, out, cap, pos, last))

# four bytes of v as four lanes
def st_word(r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> D.Inf:
  (a, b) = r
  +v = b
  D.Inf{D.Br{a, (pos + 4 : U32), n, 0, 0}, put2(put2(out, at, ((v .&. 255) .|. ((v .&. 65280) << 8n) : U32)), (at + 2 : U32), (((v >> 16n) .&. 255) .|. ((v >> 8n) .&. 16711680) : U32)), cap, (at + 4 : U32), last}

def st_word_at(br: D.Br, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> D.Inf:
  match br:
    case D.Br{a, pos, n, buf, cnt}:
      +p = pos
      st_word(Words.le32_at(a, p), p, n, out, cap, at, last)

def st_words(n: Nat, st: D.Inf) -> D.Inf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, D.Inf{br, out, cap, pos, last}:
      st_words(p, st_word_at(br, out, cap, pos, last))

# Slices (window.bend's, with its sizes)
# ------

def wc_run(full: Bool, short: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool) -> W.Wz:
  match full, short:
    case True{}, x:
      W.Wz{br, out, pos, W.PFull{W.PHuf{hs}}, last}
    case False{}, True{}:
      W.Wz{br, out, pos, W.PIn{W.PHuf{hs}}, last}
    case False{}, False{}:
      W.wc_of(Ln.codes(k, br, out, pos, hs, last))

def sl_huf(r: D.Br & U32, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +lim: U32) -> W.Wz:
  (br, bud) = r
  +b = bud
  +kr = (W.room(pos, lim) / 258 : U32)
  +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
  +k = W.min(kr, ki)
  wc_run(U32.is_eq(kr, 0), U32.is_eq(k, 0), k, br, out, pos, hs, last)

def ws_run(full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, out: Array<U32>, +pos: U32, last: Bool) -> W.Wz:
  match full, short:
    case True{}, x:
      W.Wz{br, out, pos, W.PFull{W.PSto{left}}, last}
    case False{}, True{}:
      W.Wz{br, out, pos, W.PIn{W.PSto{left}}, last}
    case False{}, False{}:
      W.ws_of(st_copy(U32.to_nat((m .&. 3 : U32)), st_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last})), (left - m : U32))

def sl_sto(r: D.Br & U32, out: Array<U32>, +pos: U32, +left: U32, last: Bool, +lim: U32, +eof: Bool) -> W.Wz:
  (br, bud) = r
  +bb = bud
  +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
  +rr = W.room(pos, lim)
  +m = W.min(W.min(left, rr), a)
  ws_run(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, out, pos, last)

# Exported: seg.bend's seg on lanes
def seg(fuel: Nat, z: W.Wz, +lim: U32, +eof: Bool, +stop: U32) -> W.Wz:
  match fuel, z:
    case 0n, r:
      r
    case 1n+p, W.Wz{br, out, pos, ph, last}:
      match ph:
        case W.PEnd{}:
          W.Wz{br, out, pos, W.PEnd{}, last}
        case W.PFull{q}:
          W.Wz{br, out, pos, W.PFull{q}, last}
        case W.PIn{q}:
          W.Wz{br, out, pos, W.PIn{q}, last}
        case W.PHead{}:
          +l = last
          seg(p, SG.seg_pre(SG.at_stop(br, l, stop), out, pos, l, lim, eof, 0), lim, eof, stop)
        case W.PHuf{hs}:
          seg(p, sl_huf(W.avail(br, eof), out, pos, hs, last, lim), lim, eof, stop)
        case W.PSto{left}:
          seg(p, sl_sto(W.avail(br, eof), out, pos, left, last, lim, eof), lim, eof, stop)
