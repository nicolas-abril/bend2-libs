# The one-pass reader's source (reader.bend's gs_*) driven by any honest
# caller, as tar x drives it on its standard input, for law
# source_rejected_any in LAWS.bend. Unlike drive.bend's run, the caller
# need not know the file's size: it says 2^64 - 1 until a read comes back
# short (a pipe's end), then the size it read to. A fill asks for k bytes
# at off and gets the bytes the file z has there (all k, or what is left).
# Between fills the caller may look at the output windows (asking to drop
# any number of bytes; the source keeps its 32 KiB of history,
# Rr.drop_for), let the reader go on after a yield, and choose the first
# window's size.
#
# A state is the reader after `more` with its input (Sv): the caller sees
# Rr.gs_after's request for it (or holds damage back first, as tar's
# gz_after does: the transitions below are the same for both). Reach says
# which states such a caller can see.
import Base
import ../byte-words/lists.bend as BL
import ./reader.bend as Rr
import ./drive.bend as Dr
import ../u64/u64.bend as U64
import ../deflate/window.bend as W

# the reader (after more) and its input
type Sv is Type:
  Sv{r: Rr.Rd, g: Rr.Gi}

# a size not known yet: 2^64 - 1
def unknown() -> U64.U64:
  U64.U64{4294967295, 4294967295}

# the reader's status
def status(v: Sv) -> Rr.Rs:
  match v:
    case Sv{r, g}:
      match r:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          st

# every member read and checked to the input's end (Rr.gs_after shows the
# last window, eof True)
def is_done(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RDone{}:
      True{}
    case _:
      False{}

def done(v: Sv) -> Bool:
  is_done(status(v))

# the bytes of z a fill of k bytes at off gets
def fill(+z: List<&2, U32>, +off: U64.U64, +k: U32) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k))

# The start: the first fill of k0 bytes (into an input window of 2^d
# words, cin bytes of them used), the file's size known only if it came
# back short
def start(+z: List<&2, U32>, +k0: U32, +cin: U32, d: Nat, +lim: U32) -> Sv:
  +bs = fill(z, U64.zero(), k0)
  +k = BL.len(bs)
  +size = Bool.pick(U64.U64, U32.is_lt(k, k0), U64.from_u32(k), unknown())
  Sv{Rr.more(Rr.start(Dr.put_bytes(bs, Array.new(U32, d, 0), 0), k, U64.eq(U64.from_u32(k), size), 18n), lim), Rr.Gi{U64.zero(), size, cin}}

# A window shown (RFull): the output window a of pos bytes handed back,
# asked to drop s, its first Rr.drop_for(pos, s) bytes dropped, and the
# reader on (Rr.gs_next_l)
def win_go(t: Array<U32> & U32 & Rr.Rd, +g: Rr.Gi, +s: U32, +lim: U32) -> Sv:
  (a, pos, r) = t
  +p = pos
  Sv{Rr.more(Rr.slide(Rr.put(a, r), Rr.drop_for(p, s)), lim), g}

def win(v: Sv, +s: U32, +lim: U32) -> Sv:
  match v:
    case Sv{r, +g}:
      win_go(Rr.take(r), g, s, lim)

# A yield (RGo): the reader on (Rr.gs_go_l)
def yield(v: Sv, +lim: U32) -> Sv:
  match v:
    case Sv{r, g}:
      Sv{Rr.more(r, lim), g}

# More input (RIn): the input window slid (Rr.compact_in) and filled on
# from its end as Rr.gs_fill asks (k bytes at off), answered with z's
# bytes there; a fill that comes back short tells the size (off + got);
# then the reader on (Rr.gs_fed_l)
def sized(short: Bool, +g: Rr.Gi, +size: U64.U64) -> Rr.Gi:
  match short:
    case True{}:
      match g:
        case Rr.Gi{inb, sz, cin}:
          Rr.Gi{inb, size, cin}
    case False{}:
      g

def fed_go(a: Array<U32>, +n: U32, +got: U32, r: Rr.Rd, +g: Rr.Gi, +lim: U32) -> Sv:
  Sv{Rr.more(Rr.fed(a, (n + got : U32), U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(g), n), got), Rr.gi_size(g)), r), lim), g}

def fed_in(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi, +z: List<&2, U32>, +lim: U32) -> Sv:
  (a, n, p, r) = t
  +nn = n
  +off = U64.add_u32(Rr.gi_inb(g), nn)
  +k = U64.clamp(U64.sub_sat(Rr.gi_size(g), off), (Rr.gi_cin(g) - 16 - nn : U32))
  +bs = fill(z, off, k)
  +got = BL.len(bs)
  fed_go(Dr.put_bytes(bs, a, nn), nn, got, r, sized(U32.is_lt(got, k), g, U64.add_u32(off, got)), lim)

def feed_go(c: Rr.Rd & U32, +g: Rr.Gi, +z: List<&2, U32>, +lim: U32) -> Sv:
  (r, s) = c
  +ss = s
  fed_in(Rr.take_in(r), Rr.gi_moved(g, ss), z, lim)

def feed(v: Sv, +z: List<&2, U32>, +lim: U32) -> Sv:
  match v:
    case Sv{r, +g}:
      feed_go(Rr.compact_in(r), g, z, lim)

# Reach<z, lim, v>: an honest caller reading the file z (output windows
# decoded below byte lim) sees the state v: the start (a first fill of k0
# bytes, at most cin - 16, into an input window of cin = 2^(d + 2)
# bytes), or one step on from a state it sees, by that state's status
type Reach<-z: List<&2, U32>, -lim: U32, -v: Sv> is Type:
  RStart{k0: U32, cin: U32, d: Nat, hd: {Nat.is_lt(9n, d) == True{} : Bool}, hd2: {Nat.is_lt(d, 28n) == True{} : Bool}, hc: {U32.is_eq(cin, U32.shln(4, d)) == True{} : Bool}, hk: {U32.is_le(k0, (cin - 16 : U32)) == True{} : Bool}, hb: {U32.is_lt(1056, k0) == True{} : Bool}, hv: {v == start(z, k0, cin, d, lim) : Sv}}
  RWin{u: Sv, p: Reach<z, lim, u>, s: U32, hf: {status(u) == Rr.RFull{} : Rr.Rs}, hv: {v == win(u, s, lim) : Sv}}
  RYield{u: Sv, p: Reach<z, lim, u>, hf: {status(u) == Rr.RGo{} : Rr.Rs}, hv: {v == yield(u, lim) : Sv}}
  RFeed{u: Sv, p: Reach<z, lim, u>, hf: {status(u) == Rr.RIn{} : Rr.Rs}, hv: {v == feed(u, z, lim) : Sv}}

# What a caller sees (law source_complete_any)
# --------------------------------------------

# the window's bytes, in order (as drive.bend's dw_win reads them)
def gb_list(g: Dr.Gb) -> List<&2, U32>:
  match g:
    case Dr.Gb{a, bs}:
      List.reverse(&2, U32, bs)

# the output window's byte count
def wpos(v: Sv) -> U32:
  match v:
    case Sv{r, g}:
      match r:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, out, pos, ph, last}:
              pos

# the window the caller is shown (Rr.gs_after's GWin: its first pos bytes)
# holds out's bytes from its base b on (Dr.win_ok); a full one (RFull)
# holds more than lim - 258 bytes (the reader stops within a match's 258
# bytes of its output limit lim; at Rr.out_lim() that is far more than
# 64 KiB, so a request to drop s >= 4 drops some: Rr.drop_for keeps
# 32 KiB), the last one (RDone) ends where out ends.
# More input wanted (RIn): nothing is shown. RGo or damage: false
def shows_go(+out: List<&2, U32>, st: Rr.Rs, +b: U64.U64, +p: U32, +bs: List<&2, U32>, +lim: U32) -> Bool:
  match st:
    case Rr.RFull{}:
      Bool.and(Dr.win_ok(out, Dr.Wv{b, bs}), U32.is_lt((lim - 258 : U32), p))
    case Rr.RDone{}:
      Bool.and(Dr.win_ok(out, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)))
    case Rr.RIn{}:
      True{}
    case _:
      False{}

def shows(+out: List<&2, U32>, v: Sv, +b: U64.U64, +lim: U32) -> Bool:
  match v:
    case Sv{r, g}:
      match r:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, out0, pos, ph, last}:
              +p = pos
              shows_go(out, st, b, p, gb_list(Dr.get_bytes(U32.to_nat(p), Dr.Gb{out0, []}, 0)), lim)

# the base of the state's output window (its first byte's offset in the
# output): the bytes the caller has dropped on the way (drive.bend's base)
def base(-z: List<&2, U32>, -lim: U32, -v: Sv, h: Reach<z, lim, v>) -> U64.U64:
  match h:
    case RStart{k0, cin, d, hd, hd2, hc, hk, hb, hv}:
      U64.zero()
    case RWin{u, p, s, hf, hv}:
      U64.add_u32(base(z, lim, u, p), Rr.drop_for(wpos(u), s))
    case RYield{u, p, hf, hv}:
      base(z, lim, u, p)
    case RFeed{u, p, hf, hv}:
      base(z, lim, u, p)

# whether a window answer moves the caller on: it drops some bytes (a
# drop of 0 is still: 0 moves)
def moved(still: Bool) -> Nat:
  match still:
    case True{}:
      0n
    case False{}:
      1n

# the caller's moves on the way to the state: every fill and yield it
# answers, and every window it drops bytes from
def moves(-z: List<&2, U32>, -lim: U32, -v: Sv, h: Reach<z, lim, v>) -> Nat:
  match h:
    case RStart{k0, cin, d, hd, hd2, hc, hk, hb, hv}:
      0n
    case RWin{u, p, s, hf, hv}:
      Nat.add(moves(z, lim, u, p), moved(U32.is_eq(Rr.drop_for(wpos(u), s), 0)))
    case RYield{u, p, hf, hv}:
      1n+moves(z, lim, u, p)
    case RFeed{u, p, hf, hv}:
      1n+moves(z, lim, u, p)
