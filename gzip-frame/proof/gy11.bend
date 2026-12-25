# The reader's requests are never GBad{RDone} (qok): each gs_* request
# handed back with that fact (QB), the request itself rebuilt from its
# parts, so the proofs keep a live copy of it.
import Base
import ../reader.bend as Rr
import ../../u64/u64.bend as U64

def qok(q: Rr.Gq) -> Bool:
  match q:
    case Rr.GBad{st}:
      match st:
        case Rr.RDone{}:
          False{}
        case _:
          True{}
    case _:
      True{}

type QB<-q: Rr.Gq> is Type:
  QB{q2: Rr.Gq, he: {q2 == q : Rr.Gq}, hq: {qok(q2) == True{} : Bool}}

def QWIN(t: Array<U32> & U32 & Rr.Rd, eof: Bool, +g: Rr.Gi) -> QB<Rr.gs_win(t, eof, g)>:
  match t:
    case (a, pos, r):
      QB{Rr.GWin{a, pos, eof, Rr.Gs{r, g}}, {==}, {==}}

def QFILL(t: Array<U32> & U32 & U32 & Rr.Rd, +g: Rr.Gi) -> QB<Rr.gs_fill(t, g)>:
  match t:
    case (a, +n, p, r):
      QB{Rr.GFill{a, U64.add_u32(Rr.gi_inb(g), n), n, U64.clamp(U64.sub_sat(Rr.gi_size(g), U64.add_u32(Rr.gi_inb(g), n)), (Rr.gi_cin(g) - 16 - n : U32)), Rr.Gs{r, g}}, {==}, {==}}

def QFEED(c: Rr.Rd & U32, +g: Rr.Gi) -> QB<Rr.gs_feed(c, g)>:
  match c:
    case (r, +s):
      QFILL(Rr.take_in(r), Rr.gi_moved(g, s))

def QA(r: Rr.Rd, +g: Rr.Gi) -> QB<Rr.gs_after(r, g)>:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RFull{}:
          QWIN(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}), False{}, g)
        case Rr.RDone{}:
          QWIN(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}), True{}, g)
        case Rr.RGo{}:
          QB{Rr.GYield{Rr.Gs{Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}, g}}, {==}, {==}}
        case Rr.RIn{}:
          QFEED(Rr.compact_in(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}), g)
        case Rr.RBadCrc{}:
          QB{Rr.GBad{Rr.RBadCrc{}}, {==}, {==}}
        case Rr.RBadSize{}:
          QB{Rr.GBad{Rr.RBadSize{}}, {==}, {==}}
        case Rr.RBadData{}:
          QB{Rr.GBad{Rr.RBadData{}}, {==}, {==}}

def QGO(s: Rr.Gs, +lim: U32) -> QB<Rr.gs_go_l(s, lim)>:
  match s:
    case Rr.Gs{r, +g}:
      QA(Rr.more(r, lim), g)

def QNEXT(a: Array<U32>, s: Rr.Gs, +d: U32, +lim: U32) -> QB<Rr.gs_next_l(a, s, d, lim)>:
  match s:
    case Rr.Gs{r, +g}:
      QA(Rr.more(Rr.slide(Rr.put(a, r), d), lim), g)

def QFED(a: Array<U32>, +start: U32, +k: U32, s: Rr.Gs, +lim: U32) -> QB<Rr.gs_fed_l(a, start, k, s, lim)>:
  match s:
    case Rr.Gs{r, +g}:
      QA(Rr.more(Rr.fed(a, (start + k : U32), U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(g), start), k), Rr.gi_size(g)), r), lim), g)

def QSTART(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32, +lim: U32) -> QB<Rr.gs_start_l(a, k, size, cin, lim)>:
  QA(Rr.more(Rr.start(a, k, U64.eq(U64.from_u32(k), size), 18n), lim), Rr.Gi{U64.zero(), size, cin})
