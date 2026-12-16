# A reader that met damage stays so: whatever regions and jobs follow, the
# chain's status is never again one that goes on or is done (chain.bend).
# Written by gen_lreg.py from lbad.in.
# - BC, BB, BR: a chain, a chain in its view, a chain with its regions left,
#   whose reader met damage; ABAD: accept after a refused trailer is one.
# - ACLB: ac_list, ROUNDB, CHAINB: ch_round and chain keep it.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../resw.bend as Rw
import ../chain.bend as C
import ./ltb.bend as Tb

# damage
def bads(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      False{}
    case Rr.RFull{}:
      False{}
    case Rr.RIn{}:
      False{}
    case Rr.RDone{}:
      False{}
    case Rr.RBadCrc{}:
      True{}
    case Rr.RBadSize{}:
      True{}
    case Rr.RBadData{}:
      True{}

def RB(r: Rr.Rd) -> Data:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      {bads(st) == True{} : Bool}

def BC(c: C.Ch) -> Data:
  match c:
    case C.Ch{rd, em, out}:
      RB(rd)

def BB(b: C.Cb) -> Data:
  match b:
    case C.Cb{c, base}:
      BC(c)

def BE(b: C.Ce) -> Data:
  match b:
    case C.Ce{b, end}:
      BB(b)

def BR(c: C.Cr) -> Data:
  match c:
    case C.Cr{c, base, rest, halt}:
      BC(c)

def BP(p: C.Pp) -> Data:
  match p:
    case C.Pp{c, q, at, go}:
      Tb.And(BC(c), {go == False{} : Bool})

type A3<-c: C.Ch, -go: Bool, -dn: Bool> is Data:
  A3{hc: BC(c), hg: {go == False{} : Bool}, hd: {dn == True{} : Bool}}

def BA(p: C.Av) -> Data:
  match p:
    case C.Av{c, q, at, go, done}:
      A3<c, go, done>

# A value v that is x, with what is known of it (so that a value used both
# by the program and by its proof is made once)
# ----------------------------------------------------------------------

def VP(-T: Type, -P: T -> Data, -x: T) -> Type:
  Sigma<&1, &1, T, v => {v == x : T} & P(v)>

def RET(-T: Type, -P: T -> Data, x: T, h: P(x)) -> VP(T, P, x):
  (x, ({==}, h))

def bnd(-T: Type, -U: Type, -Q: U -> Data, -g: T -> U, -x: T, -v: T, +e: {v == x : T}, r: VP(U, Q, g(v))) -> VP(U, Q, g(x)):
  match r:
    case (w, k):
      match k:
        case (+kw, hq):
          (w, (Equal.trans(U, w, g(v), g(x), kw, Equal.cong(T, U, g, v, x, e)), hq))

def BIND(-T: Type, -U: Type, -P: T -> Data, -Q: U -> Data, -g: T -> U, -x: T, r: VP(T, P, x), q: @v: T -> P(v) -> VP(U, Q, g(v))) -> VP(U, Q, g(x)):
  match r:
    case (v, k):
      match k:
        case (+e, hp):
          bnd(T, U, Q, g, x, v, e, q(v, hp))

def vq(-T: Type, -P: T -> Data, -x: T, -v: T, +e: {v == x : T}, h: P(v)) -> P(x):
  %e : P(_)
  h

# what it says of x
def SAY(-T: Type, -P: T -> Data, -x: T, r: VP(T, P, x)) -> P(x):
  match r:
    case (v, k):
      match k:
        case (+e, h):
          vq(T, P, x, v, e, h)

# The chain's place, and on to a stop: it does not move
# -----------------------------------------------------

def LS(s: Rr.Rs & Bool) -> Data:
  match s:
    case (st, go):
      Tb.And({bads(st) == True{} : Bool}, {go == False{} : Bool})

def liveb(st: Rr.Rs, +h: {bads(st) == True{} : Bool}) -> VP(Rr.Rs & Bool, LS, C.live(st)):
  match st:
    case Rr.RGo{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rs & Bool, LS, C.live(Rr.RGo{})), h)
    case Rr.RFull{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rs & Bool, LS, C.live(Rr.RFull{})), h)
    case Rr.RIn{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rs & Bool, LS, C.live(Rr.RIn{})), h)
    case Rr.RDone{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rs & Bool, LS, C.live(Rr.RDone{})), h)
    case Rr.RBadCrc{}:
      RET(Rr.Rs & Bool, LS, (Rr.RBadCrc{}, False{}), ({==}, {==}))
    case Rr.RBadSize{}:
      RET(Rr.Rs & Bool, LS, (Rr.RBadSize{}, False{}), ({==}, {==}))
    case Rr.RBadData{}:
      RET(Rr.Rs & Bool, LS, (Rr.RBadData{}, False{}), ({==}, {==}))

def pp3b(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, out: List<&1, C.Oc>, +base: U32, h: LS(s)) -> VP(C.Pp, BP, C.pp3(s, a, p, br, o, pos, last, crc, cnt, total, from, eof, em, out, base)):
  match s, p, br, h:
    case (st, +go), (ph, +hd), D.Br{i, +bp, +n, +buf, +bc}, hh:
      RET(C.Pp, BP, C.pp3((st, go), a, (ph, hd), D.Br{i, bp, n, buf, bc}, o, pos, last, crc, cnt, total, from, eof, em, out, base), hh)

def pp2b(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, out: List<&1, C.Oc>, +base: U32, h: LS(s)) -> VP(C.Pp, BP, C.pp2(a, s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, out, base)):
  match a:
    case (at, +m):
      pp3b(s, at, C.in_mem(m, ph), br, o, pos, last, crc, cnt, total, from, eof, em, out, base, h)

def PLACEB(c: C.Ch, +base: U32, h: BC(c)) -> VP(C.Pp, BP, C.place(c, base)):
  match c:
    case C.Ch{Rr.Rd{W.Wz{br, o, +pos, ph, +last}, +crc, +cnt, +total, +from, at, eof, st}, +em, out}:
      BIND(Rr.Rs & Bool, C.Pp, LS, BP, s => C.pp2(C.is_mem(at), s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, out, base), C.live(st), liveb(st, h), s => k => pp2b(C.is_mem(at), s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, out, base, k))

def AGB(p: C.Pp, +stop: U32, h: BP(p)) -> VP(C.Av, BA, C.adv_go(p, stop)):
  match p, h:
    case C.Pp{c, +q, +at, True{}}, (hc, +hg):
      Arr.C1.Bool.clash.ft(VP(C.Av, BA, C.adv_go(C.Pp{c, q, at, True{}}, stop)), Equal.sym(Bool, True{}, False{}, hg))
    case C.Pp{c, +q, +at, False{}}, (hc, +hg):
      RET(C.Av, BA, C.adv_go(C.Pp{c, q, at, False{}}, stop), A3{hc, {==}, {==}})

def ADVB(fuel: Nat, r: C.Av, +lim: U32, +e: Nat, +stop: U32, +base: U32, h: BA(r)) -> VP(C.Pp, BP, C.adv(fuel, r, lim, e, stop, base)):
  match fuel, r, h:
    case 0n, C.Av{c, +q, +at, +go, +done}, A3{+hc, +hg, +hd}:
      RET(C.Pp, BP, C.Pp{c, q, at, go}, (hc, hg))
    case 1n+f, C.Av{c, +q, +at, +go, True{}}, A3{+hc, +hg, +hd}:
      RET(C.Pp, BP, C.Pp{c, q, at, go}, (hc, hg))
    case 1n+(+f), C.Av{c, +q, +at, +go, False{}}, A3{+hc, +hg, +hd}:
      Arr.C1.Bool.clash.ft(VP(C.Pp, BP, C.adv(1n+f, C.Av{c, q, at, go, False{}}, lim, e, stop, base)), hd)

# Exported: place, then adv
def PAB(+fuel: Nat, c: C.Ch, +lim: U32, +e: Nat, +stop: U32, +base: U32, h: BC(c)) -> VP(C.Pp, BP, C.adv(fuel, C.adv_go(C.place(c, base), stop), lim, e, stop, base)):
  BIND(C.Av, C.Pp, BA, BP, r => C.adv(fuel, r, lim, e, stop, base), C.adv_go(C.place(c, base), stop),
    BIND(C.Pp, C.Av, BP, BA, p => C.adv_go(p, stop), C.place(c, base), PLACEB(c, base, h), p => k => AGB(p, stop, k)), r => k => ADVB(fuel, r, lim, e, stop, base, k))

# Other views and windows
# -----------------------

def TB(t: Array<U32> & U32 & U32 & Rr.Rd) -> Data:
  match t:
    case (a, n, p, r):
      RB(r)

def TAKEB(r: Rr.Rd, h: RB(r)) -> VP(Array<U32> & U32 & U32 & Rr.Rd, TB, Rr.take_in(r)):
  match r:
    case Rr.Rd{W.Wz{D.Br{a, +bp, +n, +buf, +bc}, out, +pos, ph, +last}, +crc, +cnt, +total, +from, at, +eof, st}:
      RET(Array<U32> & U32 & U32 & Rr.Rd, TB, Rr.take_in(Rr.Rd{W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof, st}), h)

def swst(st: Rr.Rs, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, +h: {bads(st) == True{} : Bool}) -> VP(Rr.Rd, RB, C.sw_st(st, z, crc, cnt, total, from, at, eof)):
  match st:
    case Rr.RGo{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rd, RB, C.sw_st(Rr.RGo{}, z, crc, cnt, total, from, at, eof)), h)
    case Rr.RFull{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rd, RB, C.sw_st(Rr.RFull{}, z, crc, cnt, total, from, at, eof)), h)
    case Rr.RIn{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rd, RB, C.sw_st(Rr.RIn{}, z, crc, cnt, total, from, at, eof)), h)
    case Rr.RDone{}:
      Arr.C1.Bool.clash.ft(VP(Rr.Rd, RB, C.sw_st(Rr.RDone{}, z, crc, cnt, total, from, at, eof)), h)
    case Rr.RBadCrc{}:
      RET(Rr.Rd, RB, C.sw_st(Rr.RBadCrc{}, z, crc, cnt, total, from, at, eof), {==})
    case Rr.RBadSize{}:
      RET(Rr.Rd, RB, C.sw_st(Rr.RBadSize{}, z, crc, cnt, total, from, at, eof), {==})
    case Rr.RBadData{}:
      RET(Rr.Rd, RB, C.sw_st(Rr.RBadData{}, z, crc, cnt, total, from, at, eof), {==})

def swrd(t: Array<U32> & U32 & U32 & Rr.Rd, a: Array<U32>, +n: U32, +d: U32, +eof: Bool, h: TB(t)) -> VP(Rr.Rd, RB, C.sw_rd(t, a, n, d, eof)):
  match t:
    case (a0, +n0, +p, Rr.Rd{W.Wz{D.Br{a1, +bp, +n1, +buf, +bc}, out, +pos, ph, +last}, +crc, +cnt, +total, +from, at, +eof0, st}):
      swst(st, W.Wz{D.Br{a, U32.sub(bp, d), n, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof, h)

def chof(-x: Rr.Rd, r: VP(Rr.Rd, RB, x), +em: U32, out: List<&1, C.Oc>) -> VP(C.Ch, BC, C.Ch{x, em, out}):
  BIND(Rr.Rd, C.Ch, RB, BC, r => C.Ch{r, em, out}, x, r, r => k => RET(C.Ch, BC, C.Ch{r, em, out}, k))

# Exported: moved to another view
def SWAPB(c: C.Ch, a: Array<U32>, +n: U32, +d: U32, +eof: Bool, h: BC(c)) -> VP(C.Ch, BC, C.swap(c, a, n, d, eof)):
  match c:
    case C.Ch{rd, +em, out}:
      chof(C.sw_rd(Rr.take_in(rd), a, n, d, eof), BIND(Array<U32> & U32 & U32 & Rr.Rd, Rr.Rd, TB, RB, t => C.sw_rd(t, a, n, d, eof), Rr.take_in(rd), TAKEB(rd, h), t => k => swrd(t, a, n, d, eof, k)), em, out)

def rmfin(k: W.Cw, br: D.Br, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, C.Oc>, +h: {bads(st) == True{} : Bool}) -> VP(C.Ch, BC, C.rm_fin(k, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)):
  match k:
    case W.Cw{src, dst}:
      RET(C.Ch, BC, C.rm_fin(W.Cw{src, dst}, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), h)

def rmgo(cut: Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, C.Oc>, +e: Nat, +h: {bads(st) == True{} : Bool}) -> VP(C.Ch, BC, C.rm_go(cut, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, e)):
  match cut:
    case True{}:
      rmfin(C.lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, 0, 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, h)
    case False{}:
      RET(C.Ch, BC, C.rm_go(False{}, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, e), h)

# Exported: given room again
def ROOMB(c: C.Ch, +e: Nat, h: BC(c)) -> VP(C.Ch, BC, C.roomy(c, e)):
  match c:
    case C.Ch{Rr.Rd{W.Wz{br, o, +pos, ph, +last}, +crc, +cnt, +total, +from, at, +eof, st}, +em, out}:
      rmgo(U32.is_eq(pos, C.hist()), br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, e, h)

# The resolved regions: none is taken over
# ----------------------------------------

def cbof(-x: C.Ch, r: VP(C.Ch, BC, x), +base: U32) -> VP(C.Cb, BB, C.Cb{x, base}):
  BIND(C.Ch, C.Cb, BC, BB, c => C.Cb{c, base}, x, r, c => k => RET(C.Cb, BB, C.Cb{c, base}, k))

def acno(y: W.Wz, c: C.Ch, +inb: U32, +eof: Bool, +base: U32, +e: Nat, h: BC(c)) -> VP(C.Cb, BB, C.ac_no(y, c, inb, eof, base, e)):
  match y:
    case W.Wz{D.Br{a, +bp, +n, +buf, +cnt}, o, +pos, ph, +last}:
      cbof(C.roomy(C.swap(c, a, n, U32.sub(inb, base), eof), e), BIND(C.Ch, C.Ch, BC, BC, c => C.roomy(c, e), C.swap(c, a, n, U32.sub(inb, base), eof), SWAPB(c, a, n, U32.sub(inb, base), eof, h), c => k => ROOMB(c, e, k)), inb)

def acat(p: C.Pp, y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +key: U32, +base: U32, +e: Nat, h: BP(p)) -> VP(C.Cb, BB, C.ac_at(p, y, ps, c2, k, inb, eof, key, base, e)):
  match p, h:
    case C.Pp{c, +q, +at, True{}}, (hc, +hg):
      Arr.C1.Bool.clash.ft(VP(C.Cb, BB, C.ac_at(C.Pp{c, q, at, True{}}, y, ps, c2, k, inb, eof, key, base, e)), Equal.sym(Bool, True{}, False{}, hg))
    case C.Pp{c, +q, +at, False{}}, (hc, +hg):
      acno(y, c, inb, eof, base, e, hc)

def ceof(-x: C.Ch, r: VP(C.Ch, BC, x), +base: U32, +end: U32) -> VP(C.Ce, BE, C.Ce{C.Cb{x, base}, end}):
  BIND(C.Ch, C.Ce, BC, BE, c => C.Ce{C.Cb{c, base}, end}, x, r, c => k => RET(C.Ce, BE, C.Ce{C.Cb{c, base}, end}, k))

# Exported: the jobs after the damage
def ACLB(js: List<&1, C.Jr>, b: C.Cb, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32, h: BB(b)) -> VP(C.Ce, BE, C.ac_list(js, b, e, fst, fuel, lim, end)):
  match js, b:
    case Nil{}, C.Cb{c, +base}:
      ceof(C.roomy(c, e), ROOMB(c, e, h), base, end)
    case Con{C.Jr{y, +ps, +crc, +n, +inb, +eof, +vs, +key}, t}, C.Cb{c, +base}:
      BIND(C.Cb, C.Ce, BB, BE, b => C.ac_list(t, b, e, False{}, fuel, lim, vs), C.ac_at(C.adv(fuel, C.adv_go(C.place(c, base), key), lim, e, key, base), y, ps, crc, n, inb, eof, key, base, e),
        BIND(C.Pp, C.Cb, BP, BB, p => C.ac_at(p, y, ps, crc, n, inb, eof, key, base, e), C.adv(fuel, C.adv_go(C.place(c, base), key), lim, e, key, base), PAB(fuel, c, lim, e, key, base, h), p => k => acat(p, y, ps, crc, n, inb, eof, key, base, e, k)),
        b => k => ACLB(t, b, e, False{}, fuel, lim, vs, k))

# The rounds
# ----------

def chend(p: C.Pp, +base: U32, +stop: U32, t: List<&1, C.Sx>, h: BP(p)) -> VP(C.Cr, BR, C.ch_end(p, base, stop, t)):
  match p, h:
    case C.Pp{c, +q, +at, True{}}, (hc, +hg):
      Arr.C1.Bool.clash.ft(VP(C.Cr, BR, C.ch_end(C.Pp{c, q, at, True{}}, base, stop, t)), Equal.sym(Bool, True{}, False{}, hg))
    case C.Pp{c, +q, +at, False{}}, (hc, +hg):
      RET(C.Cr, BR, C.Cr{c, base, t, False{}}, hc)

# the chain on to a stop, the regions left t
def cgo(c: C.Ch, +base: U32, +stop: U32, t: List<&1, C.Sx>, +lim: U32, +e: Nat, h: BC(c)) -> VP(C.Cr, BR, C.ch_end(C.adv(C.few(), C.adv_go(C.place(c, base), stop), lim, e, stop, base), base, stop, t)):
  BIND(C.Pp, C.Cr, BP, BR, p => C.ch_end(p, base, stop, t), C.adv(C.few(), C.adv_go(C.place(c, base), stop), lim, e, stop, base), PAB(C.few(), c, lim, e, stop, base, h), p => k => chend(p, base, stop, t, k))

def chnone(empty: Bool, c: C.Ch, a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +stop: U32, +base: U32, t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, h: BC(c)) -> VP(C.Cr, BR, C.ch_none(empty, c, a, n, inb, eof, stop, base, t, fuel, lim, e)):
  match empty:
    case True{}:
      RET(C.Cr, BR, C.Cr{c, base, t, False{}}, h)
    case False{}:
      BIND(C.Ch, C.Cr, BC, BR, c => C.ch_end(C.adv(C.few(), C.adv_go(C.place(c, inb), stop), lim, e, stop, inb), inb, stop, t), C.swap(c, a, n, U32.sub(inb, base), eof), SWAPB(c, a, n, U32.sub(inb, base), eof, h), c => k => cgo(c, inb, stop, t, lim, e, k))

def chat(p: C.Pp, x: C.Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, h: BP(p)) -> VP(C.Cr, BR, C.ch_at(p, x, n, base, eof, stop, key, t, fuel, lim, e)):
  match p, h:
    case C.Pp{c, +q, +at, True{}}, (hc, +hg):
      Arr.C1.Bool.clash.ft(VP(C.Cr, BR, C.ch_at(C.Pp{c, q, at, True{}}, x, n, base, eof, stop, key, t, fuel, lim, e)), Equal.sym(Bool, True{}, False{}, hg))
    case C.Pp{c, +q, +at, False{}}, (hc, +hg):
      cgo(c, base, stop, t, lim, e, hc)

# Exported: a round
def ROUNDB(c: C.Cr, +fuel: Nat, +lim: U32, +e: Nat, h: BR(c)) -> VP(C.Cr, BR, C.ch_round(c, fuel, lim, e)):
  match c:
    case C.Cr{c, +base, Nil{}, hl}:
      RET(C.Cr, BR, C.Cr{c, base, [], False{}}, h)
    case C.Cr{c, +base, Con{C.SNone{C.Vw{a, +n, +inb, +eof, +stop}}, t}, hl}:
      chnone(U32.is_eq(n, 0), c, a, n, inb, eof, stop, base, t, fuel, lim, e, h)
    case C.Cr{c, +base, Con{C.SOn{+stop}, t}, hl}:
      cgo(c, base, stop, t, lim, e, h)
    case C.Cr{c, +base, Con{C.SGot{C.Vw{a, +n, +inb, +eof, +stop}, x, +key}, t}, hl}:
      BIND(C.Pp, C.Cr, BP, BR, p => C.ch_at(p, x, n, inb, eof, stop, key, t, fuel, lim, e), C.adv(C.few(), C.adv_go(C.place(C.swap(c, a, n, U32.sub(inb, base), eof), inb), key), lim, e, key, inb),
        BIND(C.Ch, C.Pp, BC, BP, c => C.adv(C.few(), C.adv_go(C.place(c, inb), key), lim, e, key, inb), C.swap(c, a, n, U32.sub(inb, base), eof), SWAPB(c, a, n, U32.sub(inb, base), eof, h), c => k => PAB(C.few(), c, lim, e, key, inb, k)),
        p => k => chat(p, x, n, inb, eof, stop, key, t, fuel, lim, e, k))

def ROUNDSB(n: Nat, c: C.Cr, +fuel: Nat, +lim: U32, +e: Nat, h: BR(c)) -> VP(C.Cr, BR, C.ch_rounds(n, c, fuel, lim, e)):
  match n, c:
    case 0n, C.Cr{c, +base, rest, +halt}:
      RET(C.Cr, BR, C.Cr{c, base, rest, halt}, h)
    case 1n+p, C.Cr{c, +base, rest, True{}}:
      RET(C.Cr, BR, C.Cr{c, base, rest, False{}}, h)
    case 1n+(+p), C.Cr{c, +base, rest, False{}}:
      BIND(C.Cr, C.Cr, BR, BR, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round(C.Cr{c, base, rest, False{}}, fuel, lim, e), ROUNDB(C.Cr{c, base, rest, False{}}, fuel, lim, e, h), r => k => ROUNDSB(p, r, fuel, lim, e, k))

# Exported: the chain through any regions
def CHAINB(+n: Nat, +fuel: Nat, xs: List<&1, C.Sx>, b: C.Cb, +lim: U32, +e: Nat, h: BB(b)) -> VP(C.Cr, BR, C.chain(n, fuel, xs, b, lim, e)):
  match b:
    case C.Cb{c, +base}:
      ROUNDSB(n, C.Cr{c, base, xs, False{}}, fuel, lim, e, h)

# Where damage begins
# -------------------

def ABAD1(y: W.Wz, +pos: U32, size: Bool, +total: U32, +eof: Bool) -> VP(Rr.Rd, RB, C.acc_bad(y, pos, size, total, eof)):
  match y, size:
    case W.Wz{br, o, +p, ph, +last}, True{}:
      RET(Rr.Rd, RB, C.acc_bad(W.Wz{br, o, p, ph, last}, pos, True{}, total, eof), {==})
    case W.Wz{br, o, +p, ph, +last}, False{}:
      RET(Rr.Rd, RB, C.acc_bad(W.Wz{br, o, p, ph, last}, pos, False{}, total, eof), {==})

def abad2(-r: C.Pk, +pb: U32, +sz: Bool, +e: {r == C.PBad{pb, sz} : C.Pk}, y: W.Wz, +c2: U32, +k: U32, +total: U32, +eof: Bool) -> VP(Rr.Rd, RB, C.acc_pk(r, y, c2, k, total, eof)):
  %Equal.sym(C.Pk, r, C.PBad{pb, sz}, e) : VP(Rr.Rd, RB, C.acc_pk(_, y, c2, k, total, eof))
  ABAD1(y, pb, sz, total, eof)

# the member's CRC and count at the region's key make them so
def PKB(c: C.Ch, +ps: List<&2, C.Pc>, +pb: U32, +sz: Bool) -> Data:
  match c:
    case C.Ch{Rr.Rd{z, crc, cnt, total, from, at, eof0, st}, em, out}:
      {C.pk_loop(ps, C.POk{crc, cnt}) == C.PBad{pb, sz} : C.Pk}

# Exported: a region whose pieces pk_loop refuses
def ABAD(c: C.Ch, y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +eof: Bool, +pb: U32, +sz: Bool, +hb: PKB(c, ps, pb, sz)) -> VP(C.Ch, BC, C.accept(c, y, ps, c2, k, eof)):
  match c:
    case C.Ch{Rr.Rd{z, +crc, +cnt, +total, +from, at, +eof0, st}, +em, out}:
      +e : {C.pk_loop(ps, C.POk{crc, cnt}) == C.PBad{pb, sz} : C.Pk} = hb
      chof(C.acc_pk(C.pk_loop(ps, C.POk{crc, cnt}), y, c2, k, total, eof), abad2(C.pk_loop(ps, C.POk{crc, cnt}), pb, sz, e, y, c2, k, total, eof), em, out)
