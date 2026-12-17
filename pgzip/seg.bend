# Segments of the parallel decoder (PAR-PLAN.md 1.4, 1.5): window.bend's
# inflater (its slices, unchanged) run from a block boundary until the
# first block boundary at or past a stop bit, the output window's cap (lim)
# or the input window's end (the view). A segment stopped at its stop is
# left as PFull{PHead{}} (no slice gives that phase: a full window is
# PFull{PHuf{..}} or PFull{PSto{..}}), so W.resume goes on from it.
import Base
import ../byte-words/words.bend as Words
import ../deflate/deflate.bend as D
import ../deflate/window.bend as W

# the reader's bit position in its input window, 8 pos - cnt (an input
# window below 2^29 bytes), and whether a boundary there ends the segment:
# a block follows (not last) and it is at or past stop
def at_stop(br: D.Br, +last: Bool, +stop: U32) -> D.Br & Bool:
  match br:
    case D.Br{a, bp, n, buf, cnt}:
      +p = bp
      +c = cnt
      (D.Br{a, p, n, buf, c}, Bool.and(Bool.not(last), U32.is_le(stop, ((p << 3n) - c : U32))))

# at a block boundary: stopped, or the next slice
def seg_pre(r: D.Br & Bool, out: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool, +flo: U32) -> W.Wz:
  (br, s) = r
  match s:
    case True{}:
      W.Wz{br, out, pos, W.PFull{W.PHead{}}, last}
    case False{}:
      W.slice(False{}, W.PHead{}, W.avail(br, eof), out, pos, last, lim, eof, flo)

# W.run with the stop: slices until a block boundary at or past stop, the
# window full, the input short, or the stream's end (or fuel runs out);
# flo is W.run's floor (no copy reaches before it)
def seg(fuel: Nat, z: W.Wz, +lim: U32, +eof: Bool, +stop: U32, +flo: U32) -> W.Wz:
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
          seg(p, seg_pre(at_stop(br, l, stop), out, pos, l, lim, eof, flo), lim, eof, stop, flo)
        case W.PHuf{hs}:
          seg(p, W.slice(False{}, W.PHuf{hs}, W.avail(br, eof), out, pos, last, lim, eof, flo), lim, eof, stop, flo)
        case W.PSto{left}:
          seg(p, W.slice(False{}, W.PSto{left}, W.avail(br, eof), out, pos, last, lim, eof, flo), lim, eof, stop, flo)

# Whether a segment stopped at its stop (PFull{PHead{}}), and the state
# given back
def stopped(z: W.Wz) -> W.Wz & Bool:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match ph:
        case W.PFull{q}:
          match q:
            case W.PHead{}:
              (W.Wz{br, out, pos, W.PFull{W.PHead{}}, last}, True{})
            case W.PHuf{hs}:
              (W.Wz{br, out, pos, W.PFull{W.PHuf{hs}}, last}, False{})
            case W.PSto{left}:
              (W.Wz{br, out, pos, W.PFull{W.PSto{left}}, last}, False{})
            case W.PEnd{}:
              (W.Wz{br, out, pos, W.PFull{W.PEnd{}}, last}, False{})
            case W.PFull{q2}:
              (W.Wz{br, out, pos, W.PFull{W.PFull{q2}}, last}, False{})
            case W.PIn{q2}:
              (W.Wz{br, out, pos, W.PFull{W.PIn{q2}}, last}, False{})
        case W.PHead{}:
          (W.Wz{br, out, pos, W.PHead{}, last}, False{})
        case W.PHuf{hs}:
          (W.Wz{br, out, pos, W.PHuf{hs}, last}, False{})
        case W.PSto{left}:
          (W.Wz{br, out, pos, W.PSto{left}, last}, False{})
        case W.PEnd{}:
          (W.Wz{br, out, pos, W.PEnd{}, last}, False{})
        case W.PIn{q}:
          (W.Wz{br, out, pos, W.PIn{q}, last}, False{})

# A segment's first state: the input window a (n bytes) with the reader at
# bit j (j < 8) of its byte b (b < n), before a block header; the output
# window out holding the history's last pos bytes
def st_go(r: Array<U32> & U32, +b: U32, +j: U32, +n: U32, out: Array<U32>, +pos: U32) -> W.Wz:
  (a, x) = r
  W.Wz{D.Br{a, (b + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}, out, pos, W.PHead{}, False{}}

def start_at(a: Array<U32>, +b: U32, +j: U32, +n: U32, out: Array<U32>, +pos: U32) -> W.Wz:
  st_go(Words.byte_at(a, b), b, j, n, out, pos)

# A segment paused short of input (PIn) set on a larger view: a, n bytes
# in all, whose byte 0 is the old view's byte sw (at most the reader's
# position; the old array is dropped). The phase is live again, for seg to
# go on with. Any other phase is kept.
def reseat_ph(ph: W.Ph) -> W.Ph:
  match ph:
    case W.PIn{q}:
      q
    case W.PFull{q}:
      W.PFull{q}
    case W.PHead{}:
      W.PHead{}
    case W.PHuf{hs}:
      W.PHuf{hs}
    case W.PSto{left}:
      W.PSto{left}
    case W.PEnd{}:
      W.PEnd{}

def reseat(z: W.Wz, a: Array<U32>, +sw: U32, +n: U32) -> W.Wz:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a0, bp, n0, buf, cnt}:
          W.Wz{D.Br{a, (bp - sw : U32), n, buf, cnt}, out, pos, reseat_ph(ph), last}
