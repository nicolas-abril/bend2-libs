# Soundness S5: what the drive's induction carries backwards (PROOF-PLAN
# xsd 24). RT(sd) at a decoder state whose reader is at absolute byte Pa
# (window start + rpos) with C bits buf in its buffer, whose output so far
# is L bytes (base + pos) and whose phase is described by sd: the rest of
# the stream from there is a model place m (wmodel's Mp) whose bits are the
# whole input's view from the reader up to the view of the reader the
# drive ended with (re, over the window from input byte I), and dw_end
# said done there. m is well formed after any history of L bytes (s5h: Hc
# is one), its paddings fit (wstep's mpk), it starts at the reader's
# absolute bit (8 Pa - C, plus the current block's bits for MU / MS), and
# it has the phase's shape (SHP). START: at the drive's first state, RT is
# window_sound's conclusion (s5fin's TOPF); DONE: at a done dw_end, RT holds.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./dsz.bend as Z
import ./hblock.bend as Hb
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./wmodel.bend as Wm
import ./wstep.bend as Ws
import ./s5end.bend as S5e
import ./s5fin.bend as S5f
import ../SPEC.bend as Sp
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# a history of L bytes (zeros)
def Hc(+L: Nat) -> List<&2, U32>:
  match L:
    case 0n:
      []
    case 1n+(+p):
      Con{0, Hc(p)}

# the phase: before a header (with the last-block flag), in a Huffman block
# with the tables of l1 / l2, in a stored block with left bytes to copy,
# past the final block
type SD is Data:
  DH{last: Bool}
  DU{dl1: Nat, Lt1: Arr.D.BT, l1: List<&2, Nat>, nU1: U32, dl2: Nat, Lt2: Arr.D.BT, l2: List<&2, Nat>, nU2: U32, last: Bool}
  DS{left: U32, last: Bool}
  DE{}

# the model's offset (where the blocks after the current one start) and
# the current block's bits left
def mof(+m: Wm.Mp) -> Nat:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      o
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      o
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      o

def mcur(+m: Wm.Mp) -> Nat:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      0n
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      S.blen(St.encts(l1, l2, ts))
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      S.blen(S.bbits(bs))

# the shape: a header with the flag last (the blocks after it none exactly
# when last), a Huffman block under the phase's own l1 / l2, a stored block
# with left of its bytes to go (left > 0), the end (no blocks)
type SHP<-sd: SD, -m: Wm.Mp> is Type:
  PH{+last: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hl: {Dc.isnilF(fs) == last : Bool}, +he: {sd == DH{last} : SD}, +hm: {m == Wm.MH{o, fs, ps} : Wm.Mp}}
  PU{+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hx: {St.tsx(ts) == True{} : Bool}, +he: {sd == DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin} : SD}, +hm: {m == Wm.MU{l1, l2, ts, fin, o, fs, ps} : Wm.Mp}}
  PS{+left: U32, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hb: {U32.to_nat(left) == St.lenb(bs) : Nat}, +hz: {U32.is_eq(left, 0) == False{} : Bool}, +he: {sd == DS{left, fin} : SD}, +hm: {m == Wm.MS{bs, fin, o, fs, ps} : Wm.Mp}}
  PE{+o: Nat, +ps: List<&2, List<&2, Bool>>, +he: {sd == DE{} : SD}, +hm: {m == Wm.MH{o, [], ps} : Wm.Mp}}

# the whole input's view, zero padded by k bytes
def zv(+z: List<&2, U32>, +k: Nat, +P: Nat, +C: Nat, +buf: U32) -> List<&2, Bool>:
  Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), P, C, buf)

# Exported: the rest of the stream from a state, back from where the drive
# said done (see the head of the file)
type RT<-z: List<&2, U32>, -k: Nat, -zn: U64.U64, -Q: Nat, -Pa: Nat, -C: Nat, -buf: U32, -L: Nat, -sd: SD> is Type:
  RT{+inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +m: Wm.Mp, +hv: {zv(z, k, Pa, C, buf) == S.app(Wm.menc(m), zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw: {Wm.mwf(m, Hc(L), Q) == True{} : Bool}, +hpk: {Ws.mpk(m) == True{} : Bool}, +ho: {Nat.add(mof(m), S.blen(zv(z, k, Pa, C, buf))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), mcur(m)) : Nat}, sh: SHP<sd, m>}

# a view's length: C + 8 (Ez - P)
def ZVL(+z: List<&2, U32>, +k: Nat, +P: Nat, +C: Nat, +buf: U32) -> {S.blen(zv(z, k, P, C, buf)) == Nat.add(C, Ta.d8(Nat.sub(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), P))) : Nat}:
  +zr = Lk.rev_onto(z, [])
  +M = Nat.sub(Nat.add(Pk.lenn(zr), k), P)
  +R = S.bbits(Rd.seg(M, zr, P))
  Equal.trans(Nat, S.blen(S.app(S.bitsn(C, buf), R)), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(R)), Nat.add(C, Ta.d8(M)), RB.app.len(S.bitsn(C, buf), R),
    Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(R)), Nat.add(C, S.blen(R)), Nat.add(C, Ta.d8(M)), Equal.cong(Nat, Nat, t => Nat.add(t, S.blen(R)), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)), Equal.cong(Nat, Nat, t => Nat.add(C, t), S.blen(R), Ta.d8(M), S5e.SGL(M, zr, P))))

# C <= 8 P, P <= Ez: the view is at most 8 Ez bits
def ZVLE(+z: List<&2, U32>, +k: Nat, +P: Nat, +C: Nat, +buf: U32, +hC: {Nat.is_lt(C, 1n+Ta.d8(P)) == True{} : Bool}, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), P) == False{} : Bool}) -> {Nat.is_lt(S.blen(zv(z, k, P, C, buf)), 1n+Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k))) == True{} : Bool}:
  +Ez = Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)
  +M = Nat.sub(Ez, P)
  +eE = Equal.trans(Nat, Nat.add(Ta.d8(P), Ta.d8(M)), Ta.d8(Nat.add(P, M)), Ta.d8(Ez), Equal.sym(Nat, Ta.d8(Nat.add(P, M)), Nat.add(Ta.d8(P), Ta.d8(M)), Ta.d8.add(P, M)), Equal.cong(Nat, Nat, t => Ta.d8(t), Nat.add(P, M), Ez, Z.add.sub(P, Ez, hPE)))
  Nt.le.rw(S.blen(zv(z, k, P, C, buf)), Nat.add(C, Ta.d8(M)), Ta.d8(Ez), ZVL(z, k, P, C, buf), Nt.le.rwb(Nat.add(C, Ta.d8(M)), Nat.add(Ta.d8(P), Ta.d8(M)), Ta.d8(Ez), eE, Nt.add.le.l(C, Ta.d8(P), Ta.d8(M), hC)))

# Exported: the end. dw_end said done on the reader r over a window from
# input byte I (its buffer within the bytes before I + rpos): RT there,
# past the final block (m has no blocks; the end reader is r itself)
def DONE(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +L: Nat, +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(r)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n)), inb, Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(r))) == False{} : Bool}, +hC: {Nat.is_lt(Hb.rC(r), 1n+Ta.d8(Nat.add(I, Hb.rP(r)))) == True{} : Bool}) -> RT<z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), L, DE{}>:
  +D = Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k))
  +V = S.blen(zv(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)))
  +o = Nat.sub(D, V)
  +ho = Equal.trans(Nat, Nat.add(o, V), Nat.add(V, o), Nat.add(D, 0n), Arr.C4.Nat.add_comm(o, V), Equal.trans(Nat, Nat.add(V, o), D, Nat.add(D, 0n), Rd.add.sub(V, D, ZVLE(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), hC, hPE)), Equal.sym(Nat, Nat.add(D, 0n), D, Arr.C4.Nat.add_zero(D))))
  RT{inb, I, hI, r, hr, hwr, hdone, hPE, Wm.MH{o, [], []}, {==}, {==}, {==}, ho, PE{o, [], {==}, {==}}}

# the phase description's tag and flag
def sdh(+sd: SD) -> Bool:
  match sd:
    case DH{+last}:
      True{}
    case DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      False{}
    case DS{+left, +last}:
      False{}
    case DE{}:
      False{}

def sdl(+sd: SD) -> Bool:
  match sd:
    case DH{+last}:
      last
    case DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      False{}
    case DS{+left, +last}:
      False{}
    case DE{}:
      False{}

def NDH(-A: Type, +sd: SD, +b: Bool, +he: {DH{b} == sd : SD}, +hn: {sdh(sd) == False{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, sdh(sd), True{}, Equal.sym(Bool, sdh(sd), False{}, hn), Equal.cong(SD, Bool, x => sdh(x), sd, DH{b}, Equal.sym(SD, DH{b}, sd, he))))

def START.k(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +zn: U64.U64, +hz: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +m: Wm.Mp, +hv: {zv(z, k, 0n, 0n, 0) == S.app(Wm.menc(m), zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw: {Wm.mwf(m, Hc(0n), Q) == True{} : Bool}, +hpk: {Ws.mpk(m) == True{} : Bool}, +ho: {Nat.add(mof(m), S.blen(zv(z, k, 0n, 0n, 0))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), mcur(m)) : Nat}, sh: SHP<DH{False{}}, m>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>:
  match sh:
    case PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
      +M : Wm.Mp = Wm.MH{o, fs, ps}
      +Ze = zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
      +Ez = Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)
      +l0 = Equal.trans(Nat, S.blen(zv(z, k, 0n, 0n, 0)), Ta.d8(Nat.sub(Ez, 0n)), Ta.d8(Ez), S5e.SGL(Nat.sub(Ez, 0n), Lk.rev_onto(z, []), 0n), Equal.cong(Nat, Nat, t => Ta.d8(t), Nat.sub(Ez, 0n), Ez, S5e.SZ0(Ez)))
      +e1 = Equal.trans(Nat, Nat.add(Ta.d8(Ez), o), Nat.add(o, Ta.d8(Ez)), Nat.add(Ta.d8(Ez), 0n), Arr.C4.Nat.add_comm(Ta.d8(Ez), o),
        Equal.trans(Nat, Nat.add(o, Ta.d8(Ez)), Nat.add(mof(m), S.blen(zv(z, k, 0n, 0n, 0))), Nat.add(Ta.d8(Ez), 0n),
          Equal.trans(Nat, Nat.add(o, Ta.d8(Ez)), Nat.add(o, S.blen(zv(z, k, 0n, 0n, 0))), Nat.add(mof(m), S.blen(zv(z, k, 0n, 0n, 0))), Equal.cong(Nat, Nat, t => Nat.add(o, t), Ta.d8(Ez), S.blen(zv(z, k, 0n, 0n, 0)), Equal.sym(Nat, S.blen(zv(z, k, 0n, 0n, 0)), Ta.d8(Ez), l0)), Equal.cong(Wm.Mp, Nat, x => Nat.add(mof(x), S.blen(zv(z, k, 0n, 0n, 0))), M, m, Equal.sym(Wm.Mp, m, M, hm))),
          Equal.trans(Nat, Nat.add(mof(m), S.blen(zv(z, k, 0n, 0n, 0))), Nat.add(Ta.d8(Ez), mcur(m)), Nat.add(Ta.d8(Ez), 0n), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Ez), mcur(x)), m, M, hm))))
      +eo = S5e.LCAN(Ta.d8(Ez), o, 0n, e1)
      +hv2 = Equal.trans(List<&2, Bool>, zv(z, k, 0n, 0n, 0), S.app(Wm.menc(m), Ze), S.app(St.encp(fs, ps, 0n), Ze), hv,
        Equal.trans(List<&2, Bool>, S.app(Wm.menc(m), Ze), S.app(St.encp(fs, ps, o), Ze), S.app(St.encp(fs, ps, 0n), Ze), Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, M, hm), Equal.cong(Nat, List<&2, Bool>, t => S.app(St.encp(fs, ps, t), Ze), o, 0n, eo)))
      +hw2 = Equal.trans(Bool, Dc.wfg(fs, [], Q), Wm.mwf(m, Hc(0n), Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, Hc(0n), Q), M, m, Equal.sym(Wm.Mp, m, M, hm)), hw)
      +hpk2 = Equal.trans(Bool, St.padsok(fs, ps, 0n), Ws.mpk(m), True{}, Equal.trans(Bool, St.padsok(fs, ps, 0n), St.padsok(fs, ps, o), Ws.mpk(m), Equal.cong(Nat, Bool, t => St.padsok(fs, ps, t), 0n, o, Equal.sym(Nat, o, 0n, eo)), Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), M, m, Equal.sym(Wm.Mp, m, M, hm))), hpk)
      +el = Equal.cong(SD, Bool, x => sdl(x), DH{False{}}, DH{last}, he)
      +hne = Equal.trans(Bool, Dc.isnilF(fs), last, False{}, hl, Equal.sym(Bool, False{}, last, el))
      S5f.TOPF(z, isb, k, fs, ps, inb, I, hI, re, hr, U64.up(64n, 1n), {==}, zn, hz, hwr, hdone, hPE, hv2, Q, eQ, hpk2, hw2, hne)
    case PU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +ts, +fin, +o, +fs, +ps, +hx, +he, +hm}:
      NDH(Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>, DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, False{}, he, {==})
    case PS{+left, +bs, +fin, +o, +fs, +ps, +hb, +hz2, +he, +hm}:
      NDH(Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>, DS{left, fin}, False{}, he, {==})
    case PE{+o, +ps, +he, +hm}:
      NDH(Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>, DE{}, False{}, he, {==})

# Exported: the start. RT at the drive's first state (reader at 0, empty
# buffer, no output, before the first header, last False): window_sound's
# conclusion
def START(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +zn: U64.U64, +hz: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, t: RT<z, k, zn, Q, 0n, 0n, 0, 0n, DH{False{}}>)
    -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => Sp.Inflate<z, out, tail>>>:
  match t:
    case RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      START.k(z, isb, k, zn, hz, Q, eQ, inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, sh)
