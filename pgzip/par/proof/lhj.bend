# The hit at flag True from a chain with lwin's CJ (PAR-PLAN.md 10, step 6
# (c)): the window a run leaves (y, holding os, due a cut). CJ's RI is over
# the packed twin packr(e, os), so lht's RMK gives RM's records at the
# chain's head (RMH, its own os2 and pos2: the twin's window is packr(e,
# os2) as well, so os2 has os's bytes and y holds them: BAT); ch_hit goes
# through lhy's HT.y on y (the cut case only: CJ is due a cut). HTY is
# lht's HTW for such a chain, with CJ's OUP kept for the run's start.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wout.bend as Wo
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../crc32/crc32.bend as Crc32
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/array.bend as Arr
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lround.bend as Lr
import ./ladvn.bend as Ladvn
import ./lres.bend as Rs
import ./lchk.bend as Lck
import ./lhq.bend as Lhq
import ./lhf.bend as Lhf
import ./lons.bend as On
import ./ltab.bend as Tb
import ./lcut.bend as Lc
import ./lmove.bend as Lmv
import ./lwin.bend as Lw
import ./lhy.bend as Lhy
import ./lcw1.bend as Lcw1
import ./lht.bend as Lht

# Arrays and bytes
# ----------------

# a tree back from its array
def un(a: Array<U32>) -> Arr.D.BT:
  match a:
    case ALeaf{x}:
      Arr.BTL{x}
    case ANode{l, r}:
      Arr.BTN{un(l), un(r)}

def UNT(+t: Arr.D.BT) -> {un(Arr.AR.toArr(t)) == t : Arr.D.BT}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      Equal.trans(Arr.D.BT, Arr.BTN{un(Arr.AR.toArr(l)), un(Arr.AR.toArr(r))}, Arr.BTN{l, un(Arr.AR.toArr(r))}, Arr.BTN{l, r},
        Equal.cong(Arr.D.BT, Arr.D.BT, q => Arr.BTN{q, un(Arr.AR.toArr(r))}, un(Arr.AR.toArr(l)), l, UNT(l)),
        Equal.cong(Arr.D.BT, Arr.D.BT, q => Arr.BTN{l, q}, un(Arr.AR.toArr(r)), r, UNT(r)))

# Exported: toArr is one to one
def TAI(+a: Arr.D.BT, +b: Arr.D.BT, +h: {Arr.AR.toArr(a) == Arr.AR.toArr(b) : Array<U32>}) -> {a == b : Arr.D.BT}:
  Equal.trans(Arr.D.BT, a, un(Arr.AR.toArr(a)), b, Equal.sym(Arr.D.BT, un(Arr.AR.toArr(a)), a, UNT(a)),
    Equal.trans(Arr.D.BT, un(Arr.AR.toArr(a)), un(Arr.AR.toArr(b)), b, Equal.cong(Array<U32>, Arr.D.BT, q => un(q), Arr.AR.toArr(a), Arr.AR.toArr(b), h), UNT(b)))

def BAC(+e1: Nat, +y: Arr.D.BT, +e2: Nat, +t: Arr.D.BT, +x: U32, +w: U32, +i1: Nat, +i2: Nat, +hr: {i1 == i2 : Nat},
    +h1: {U32.is_eq(Pk.M.byte(e1, y, i1), U32.and(x, 255)) == True{} : Bool}, +h2: {U32.is_eq(Pk.M.byte(e2, t, i1), U32.and(x, 255)) == True{} : Bool}, +h3: {U32.is_eq(Pk.M.byte(e2, t, i2), U32.and(w, 255)) == True{} : Bool})
    -> {U32.is_eq(Pk.M.byte(e1, y, i2), U32.and(w, 255)) == True{} : Bool}:
  +m1 = Nt.ueq(Pk.M.byte(e1, y, i1), U32.and(x, 255), h1)
  +m2 = Nt.ueq(Pk.M.byte(e2, t, i1), U32.and(x, 255), h2)
  +m3 = Nt.ueq(Pk.M.byte(e2, t, i2), U32.and(w, 255), h3)
  +m4 = Equal.cong(Nat, U32, i => Pk.M.byte(e2, t, i), i1, i2, hr)
  +xw = Equal.trans(U32, U32.and(x, 255), Pk.M.byte(e2, t, i1), U32.and(w, 255), Equal.sym(U32, Pk.M.byte(e2, t, i1), U32.and(x, 255), m2), Equal.trans(U32, Pk.M.byte(e2, t, i1), Pk.M.byte(e2, t, i2), U32.and(w, 255), m4, m3))
  +m5 = Equal.cong(Nat, U32, i => Pk.M.byte(e1, y, i), i1, i2, hr)
  +yw = Equal.trans(U32, Pk.M.byte(e1, y, i2), Pk.M.byte(e1, y, i1), U32.and(w, 255), Equal.sym(U32, Pk.M.byte(e1, y, i1), Pk.M.byte(e1, y, i2), m5), Equal.trans(U32, Pk.M.byte(e1, y, i1), U32.and(x, 255), U32.and(w, 255), m1, xw))
  Equal.trans(Bool, U32.is_eq(Pk.M.byte(e1, y, i2), U32.and(w, 255)), U32.is_eq(U32.and(w, 255), U32.and(w, 255)), True{}, Equal.cong(U32, Bool, u => U32.is_eq(u, U32.and(w, 255)), Pk.M.byte(e1, y, i2), U32.and(w, 255), yw), Nt.ueqr(U32.and(w, 255)))

# Exported: y holds b if it holds a and some t holds both, of one length
def BAT(+e1: Nat, +y: Arr.D.BT, +e2: Nat, +t: Arr.D.BT, a: List<&2, U32>, b: List<&2, U32>, +ha: {Rs.BA(e1, y, a) == True{} : Bool}, +hta: {Rs.BA(e2, t, a) == True{} : Bool}, +htb: {Rs.BA(e2, t, b) == True{} : Bool}, +hl: {Pk.lenn(a) == Pk.lenn(b) : Nat}) -> {Rs.BA(e1, y, b) == True{} : Bool}:
  match a, b:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{+w, +s}:
      Nt.clash0({Rs.BA(e1, y, Con{w, s}) == True{} : Bool}, Pk.lenn(s), hl)
    case Con{+x, +r}, Nil{}:
      Nt.clash0({Rs.BA(e1, y, []) == True{} : Bool}, Pk.lenn(r), Equal.sym(Nat, 1n+Pk.lenn(r), 0n, hl))
    case Con{+x, +r}, Con{+w, +s}:
      +hr = Equal.cong(Nat, Nat, q => Nt.prd(q), 1n+Pk.lenn(r), 1n+Pk.lenn(s), hl)
      +a1 = Lhq.ANDL(U32.is_eq(Pk.M.byte(e1, y, Pk.lenn(r)), U32.and(x, 255)), Rs.BA(e1, y, r), ha)
      +a2 = Lhq.ANDR(U32.is_eq(Pk.M.byte(e1, y, Pk.lenn(r)), U32.and(x, 255)), Rs.BA(e1, y, r), ha)
      +t1 = Lhq.ANDL(U32.is_eq(Pk.M.byte(e2, t, Pk.lenn(r)), U32.and(x, 255)), Rs.BA(e2, t, r), hta)
      +t2 = Lhq.ANDR(U32.is_eq(Pk.M.byte(e2, t, Pk.lenn(r)), U32.and(x, 255)), Rs.BA(e2, t, r), hta)
      +b1 = Lhq.ANDL(U32.is_eq(Pk.M.byte(e2, t, Pk.lenn(s)), U32.and(w, 255)), Rs.BA(e2, t, s), htb)
      +b2 = Lhq.ANDR(U32.is_eq(Pk.M.byte(e2, t, Pk.lenn(s)), U32.and(w, 255)), Rs.BA(e2, t, s), htb)
      Arr.BP.and.mk(U32.is_eq(Pk.M.byte(e1, y, Pk.lenn(s)), U32.and(w, 255)), Rs.BA(e1, y, s), BAC(e1, y, e2, t, x, w, Pk.lenn(r), Pk.lenn(s), hr, a1, t1, b1), BAT(e1, y, e2, t, r, s, a2, t2, b2, hr))

# The head's window
# -----------------

def wo(w: W.Wz) -> Array<U32>:
  match w:
    case W.Wz{br, o, +pos, ph, last}:
      o

def wp(w: W.Wz) -> U32:
  match w:
    case W.Wz{br, o, +pos, ph, last}:
      pos

# the chain's reader at RM's head, with the window y2
def EWZ(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +os: List<&2, U32>, +y2: Arr.D.BT, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +ezz: {W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)} == Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}) : W.Wz})
    -> {W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)} == W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}} : W.Wz}:
  Equal.cong(W.Wz, W.Wz, w => Lcw1.wrep(w, Arr.AR.toArr(y2)), W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}), ezz)

# the twin's window is RM's
def EWO(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +os: List<&2, U32>, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +ezz: {W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)} == Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}) : W.Wz})
    -> {Pk.packr(e, os) == Pk.packr(e, os2) : Arr.D.BT}:
  TAI(Pk.packr(e, os), Pk.packr(e, os2), Equal.cong(W.Wz, Array<U32>, w => wo(w), W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}), ezz))

# the twin's position is RM's
def EZP(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +os: List<&2, U32>, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +ezz: {W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)} == Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}) : W.Wz})
    -> {On.zps(x) == pos2 : U32}:
  Equal.cong(W.Wz, U32, w => wp(w), W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}), ezz)

# Exported: the chain at RM's head (its window y2)
def ECJ(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +os: List<&2, U32>, +y2: Arr.D.BT, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +seen: U32,
    +ezz: {W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)} == Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}, Ws.KL{}) : W.Wz}, +eat: {Lr.pa(p) == Rr.AMem{seen} : Rr.At})
    -> {C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} == C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch}:
  Equal.trans(C.Ch, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)},
    Equal.cong(W.Wz, C.Ch, w => C.Ch{Rr.Rd{w, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, EWZ(x, d, z, I, N, n, e, os, y2, os2, pos2, r, oN, fs, ps, ezz)),
    Equal.cong(Rr.At, C.Ch, a => C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, crc, cnt, total, from, a, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, Lr.pa(p), Rr.AMem{seen}, eat))

# a window bound from CJ's lim (CF's hlim)
def HOB(+os: List<&2, U32>, +lim: U32, +e: Nat, +hol: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}:
  +hlb = Nt.le.lt(U32.to_nat(lim), Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), Nt.le.addr(U32.to_nat(lim), 15n), hlim)
  Nt.lt.succ(Pk.lenn(os), Lk.Bd(e), Nt.le.lt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hol, hlb))

# Exported: y2 holds RM's window os2 (it holds the twin's os, and the
# twin's array is packr(e, os2))
def BAY(+ey: Nat, +y2: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +os2: List<&2, U32>, +hby: {Rs.BA(ey, y2, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+Lk.Bd(e)) == True{} : Bool},
    +ewo: {Pk.packr(e, os) == Pk.packr(e, os2) : Arr.D.BT}, +hl: {Pk.lenn(os) == Pk.lenn(os2) : Nat}) -> {Rs.BA(ey, y2, os2) == True{} : Bool}:
  BAT(ey, y2, e, Pk.packr(e, os), os, os2, hby, Lmv.BAP(e, os, hO), (%Equal.sym(Arr.D.BT, Pk.packr(e, os), Pk.packr(e, os2), ewo) : {Rs.BA(e, _, os2) == True{} : Bool}; Lmv.BAP(e, os2, hO2)), hl)

# The records
# -----------

# Exported: a chain with CJ (window y, holding os) at a hit with the flag
# True: RM's records at its head (as lht's RMH, its own os and pos), y
# holding that os, the chain at the head (ec), the cut (eg), CJ's OUP and
# ch_hit through lhy's HT.y (T0, hT0, eq) with the buffer check hck
type HTY<-K: R4.Km, -c: C.Ch, -crc: U32, -cnt: U32, -total: U32, -from: U32, -eofr: Bool, -em: U32, -oc: List<&1, C.Oc>, -eof: Bool, -d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -e: Nat, -lim: U32, -Q: Nat, -G: List<&2, U32>, -out: List<&2, U32>, -Wb: List<&2, U32>, -m: Nat, -P: Nat, -xs: C.Xs, -nv: U32, -inb: U32, -eofv: Bool, -stop: U32, -key: U32, -t: List<&1, C.Sx>, -fuel: Nat> is Data:
  HTY{seen: U32, os: List<&2, U32>, pos: U32, r: Hb.RS, oN: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>, done: List<&2, U32>, D: List<&2, U32>, o: List<&2, U32>, tl: List<&2, U32>, o2: List<&2, U32>, pad: List<&2, Bool>, B: Nat,
    efp: {from == pos : U32},
    ow: R4.OW(os, pos, G, lim, Q),
    hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool},
    hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool},
    hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool},
    hIB: {Nat.is_lt(B, I) == False{} : Bool},
    htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>},
    hob: {Sp.is_bytes(o) == True{} : Bool},
    hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    hc: {crc == Crc32.list(0, D) : U32},
    hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32},
    hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>},
    gz: R4.NX(K, o, tl, o2),
    hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat},
    y: Arr.D.BT, ey: Nat,
    h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, hyy: {Arr.AR.perf(ey, y) == True{} : Bool}, hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, hby: {Rs.BA(ey, y, os) == True{} : Bool},
    hu: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
    hem: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool},
    ec: {c == C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc} : C.Ch},
    eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool},
    T0: Arr.D.BT,
    hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(P, os), Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os)))) == True{} : Bool},
    eq: {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), W.PHead{}, False{}}, crc, cnt, total, C.hist(), Rr.AMem{seen}, eofr, Rr.RGo{}}, C.hist(), Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e) : C.Cr},
    hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}}


# HT.y's pair into HTY
def HTY2(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y2: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q), -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat,
    +seen: U32, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +efp: {from == pos2 : U32},
    +ow: R4.OW(os2, pos2, G, lim, Q),
    +hI: Ws.INV(Rr.mem_floor(pos2, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SH{r, oN, fs, ps, False{}}),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool},
    +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool},
    +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool},
    +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>},
    +hob: {Sp.is_bytes(o) == True{} : Bool},
    +hD: {Lk.lapp(os2, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hc: {crc == Crc32.list(0, D) : U32},
    +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>},
    +gz: R4.NX(K, o, tl, o2),
    +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat},
    +ey: Nat, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hyy: {Arr.AR.perf(ey, y2) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os2), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y2, os2) == True{} : Bool},
    +hu: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb),
    +hem: {Nat.is_lt(U32.to_nat(pos2), U32.to_nat(em)) == False{} : Bool},
    +ec: {C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)} == C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)} : C.Ch},
    +eg: {Bool.and(U32.is_lt(C.hist(), pos2), U32.is_eq(from, pos2)) == True{} : Bool},
    +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +ht: Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(Wo.tk(P, os2), Lc.WJ(Pk.packr(13n, Wo.tk(P, os2)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os2)))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(y2), pos2, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r)}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os2))), C.hist(), W.PHead{}, False{}}, crc, cnt, total, C.hist(), Rr.AMem{seen}, eofr, Rr.RGo{}}, C.hist(), Con{C.Oc{Arr.AR.toArr(y2), em, (pos2 - em : U32)}, Lp.ocd(l)}}, inb, fuel, lim, e) : C.Cr}>>) -> HTY<K, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  match ht:
    case (+T0, +h1):
      match h1:
        case (+hT0, +eq):
          HTY{seen, os2, pos2, r, oN, fs, ps, done, D, o, tl, o2, pad, B, efp, ow, hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hm, y2, ey, h2y, hyy, hOy, hby, hu, hem, ec, eg, T0, hT0, eq, hck}

# HTY from RM's records at the head (its own os2, pos2: the twin's window
# and position are RM's, so y2 holds os2)
def HTJ2(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y2: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q), -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +p2: Lr.Pl, +hap: {Lr.pa(p) == Lr.pa(p2) : Rr.At}, +os: List<&2, U32>, +ey: Nat, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +hol: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hyy: {Arr.AR.perf(ey, y2) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y2, os) == True{} : Bool}, +hem: {Nat.is_lt(U32.to_nat(On.zps(x)), U32.to_nat(em)) == False{} : Bool}, +hu: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb), +eg: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}, +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool},
    +rmh: Lht.RMH<K, W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, from, Lr.pa(p2), eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m>) -> HTY<K, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  match rmh:
    case Lht.RMH{+seen, +os2, +pos2, +r, +oN, +fs, +ps, +done, +D, +o, +tl, +o2, +pad, +B, +eat, +est, +ezz, +efp, +ow, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hc, +hcn, +hout, +gz, +hm}:
      match ow:
        case (+hp2, +ow1):
          match ow1:
            case (+hol2, +hgk):
              +hlim = Lr.CF.hlim(P, e, lim, Q, hcf)
              +ewo = EWO(x, d, z, I, N, n, e, os, os2, pos2, r, oN, fs, ps, ezz)
              +ezp = EZP(x, d, z, I, N, n, e, os, os2, pos2, r, oN, fs, ps, ezz)
              +hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(On.zps(x)), Pk.lenn(os2), Equal.sym(Nat, U32.to_nat(On.zps(x)), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(On.zps(x)), U32.to_nat(pos2), Pk.lenn(os2), Equal.cong(U32, Nat, u => U32.to_nat(u), On.zps(x), pos2, ezp), hp2))
              +hby2 = BAY(ey, y2, e, os, os2, hby, HOB(os, lim, e, hol, hlim), HOB(os2, lim, e, hol2, hlim), ewo, hl)
              +ec = ECJ(x, p, l, crc, cnt, total, from, em, eofr, d, z, I, N, n, e, os, y2, os2, pos2, r, oN, fs, ps, seen, ezz, Equal.trans(Rr.At, Lr.pa(p), Lr.pa(p2), Rr.AMem{seen}, hap, eat))
              +hr = Lht.HRC(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), Arr.AR.toArr(y2), pos2, W.PHead{}, False{}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}, em, Lp.ocd(l), (%ezp : {Bool.and(U32.is_lt(C.hist(), _), U32.is_eq(from, _)) == True{} : Bool}; eg), (%ec : {Lhf.rfl(_) == True{} : Bool}; hf))
              +ht = Lhy.HT.y(ey, h2y, y2, hyy, os2, hby2, (%hl : {Nat.is_lt(_, 1n+Lk.Bd(ey)) == True{} : Bool}; hOy), P, Lr.CF.hP(P, e, lim, Q, hcf), Arr.AR.P2(16n), {==}, Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), pos2, hp2, from, W.PHead{}, False{}, crc, cnt, total, Rr.AMem{seen}, eofr, Rr.RGo{}, em, Lp.ocd(l), xs, nv, inb, eofv, stop, key, t, fuel, lim, e, (%ezp : {Bool.and(U32.is_lt(C.hist(), _), U32.is_eq(from, _)) == True{} : Bool}; eg), hr)
              HTY2(x, p, l, y2, crc, cnt, total, from, em, eofr, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P, hcf, xs, nv, inb, eofv, stop, key, t, fuel, seen, os2, pos2, r, oN, fs, ps, done, D, o, tl, o2, pad, B, efp, (hp2, (hol2, hgk)), hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hm, ey, h2y, hyy, (%hl : {Nat.is_lt(_, 1n+Lk.Bd(ey)) == True{} : Bool}; hOy), hby2, hu, (%ezp : {Nat.is_lt(U32.to_nat(_), U32.to_nat(em)) == False{} : Bool}; hem), ec, (%ezp : {Bool.and(U32.is_lt(C.hist(), _), U32.is_eq(from, _)) == True{} : Bool}; eg), Lhq.ANDL(Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)), U32.is_le(C.hist(), C.hist()), hr), ht)

# RM at the head of CJ's twin (its RI), then HTY
def HTJ1(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y2: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q), -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +p2: Lr.Pl, +hap: {Lr.pa(p) == Lr.pa(p2) : Rr.At}, +os: List<&2, U32>, +ey: Nat, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +hol: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hyy: {Arr.AR.perf(ey, y2) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y2, os) == True{} : Bool}, +hem: {Nat.is_lt(U32.to_nat(On.zps(x)), U32.to_nat(em)) == False{} : Bool}, +hu: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb), +eg: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}, +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool},
    +ri: R4.RI(K, Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p2), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m),
    +hat: {Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool}) -> HTY<K, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  HTJ2(x, p, l, y2, crc, cnt, total, from, em, eofr, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P, hcf, xs, nv, inb, eofv, stop, key, t, fuel, p2, hap, os, ey, hp, hol, h2y, hyy, hOy, hby, hem, hu, eg, hf,
    Lht.RMK(K, On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(e, os)), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, Lr.pa(p2), eofr, Rr.RGo{}, d, z, I, N, n, eof, e, lim, Q, G, out, m, ri, {==},
      (%hap : {Bool.and(Lp.hdm(Lp.amem(_), On.zph(x)), Bool.not(On.zla(x))) == True{} : Bool}; hat)))

# CJ data's fields
def jcrc(+c: Lcw1.Cj) -> U32:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      crc

def jcnt(+c: Lcw1.Cj) -> U32:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      cnt

def jtot(+c: Lcw1.Cj) -> U32:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      total

def jfrom(+c: Lcw1.Cj) -> U32:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      from

def jeofr(+c: Lcw1.Cj) -> Bool:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      eofr

def jem(+c: Lcw1.Cj) -> U32:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      em

def joc(+c: Lcw1.Cj) -> List<&1, C.Oc>:
  match c:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      Lp.ocd(l)

# Exported: HTY from CJ's data (lcw1's x, p, l, y) at a hit (pat) with the
# flag True (rfl)
def HTJ0(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q), -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat,
    +h0: Lw.CJ(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m),
    +hat: {Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool}, +hf: {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool}) -> HTY<K, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  match h0:
    case (+p2, +h01):
      match h01:
        case (+hap, +h02):
          match h02:
            case (+hst, +h03):
              match h03:
                case (+os, +h04):
                  match h04:
                    case (+ey, +h05):
                      match h05:
                        case (+y2, +h06):
                          match h06:
                            case (+ho, +h07):
                              match h07:
                                case (+hp, +h08):
                                  match h08:
                                    case (+efp, +h09):
                                      match h09:
                                        case (+hol, +h010):
                                          match h010:
                                            case (+sv, +h011):
                                              match h011:
                                                case (+h2y, +h012):
                                                  match h012:
                                                    case (+hyy, +h013):
                                                      match h013:
                                                        case (+hOy, +h014):
                                                          match h014:
                                                            case (+hby, +h015):
                                                              match h015:
                                                                case (+hem, +h016):
                                                                  match h016:
                                                                    case (+hu, +h017):
                                                                      match h017:
                                                                        case (+ri, +eg):
                                                                          %Equal.sym(Array<U32>, Arr.AR.toArr(y), Arr.AR.toArr(y2), ho) : HTY<K, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, crc, cnt, total, from, eofr, em, Lp.ocd(l), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>
                                                                          HTJ1(x, p, l, y2, crc, cnt, total, from, em, eofr, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P, hcf, xs, nv, inb, eofv, stop, key, t, fuel, p2, hap, os, ey, hp, hol, h2y, hyy, hOy, hby, hem, hu, eg, (%ho : {Lhf.rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool}; hf), ri, (%ho : {Ladvn.pat(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == True{} : Bool}; hat))

def HTJC(+cj: Lcw1.Cj, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q), -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat,
    +h0: Lw.CJ(Lcw1.chj(cj, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hat: {Ladvn.pat(Lcw1.chj(cj, d, z, I, N, n, e)) == True{} : Bool}, +hf: {Lhf.rfl(Lcw1.chj(cj, d, z, I, N, n, e)) == True{} : Bool})
    -> HTY<K, Lcw1.chj(cj, d, z, I, N, n, e), jcrc(cj), jcnt(cj), jtot(cj), jfrom(cj), jeofr(cj), jem(cj), joc(cj), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  match cj:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      HTJ0(x, p, l, y, crc, cnt, total, from, em, eofr, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P, hcf, xs, nv, inb, eofv, stop, key, t, fuel, h0, hat, hf)
# Exported: HTY for a chain with CJ (lcw1's CJD gives its data)
def HTJ(-c: C.Ch, +K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +P: Nat, +hcf: Lr.CF(P, e, lim, Q), -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat,
    +hcw: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hat: {Ladvn.pat(c) == True{} : Bool}, +hf: {Lhf.rfl(c) == True{} : Bool}, +cj: Lcw1.Cj, +ec: {c == Lcw1.chj(cj, d, z, I, N, n, e) : C.Ch})
    -> HTY<K, c, jcrc(cj), jcnt(cj), jtot(cj), jfrom(cj), jeofr(cj), jem(cj), joc(cj), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>:
  %Equal.sym(C.Ch, c, Lcw1.chj(cj, d, z, I, N, n, e), ec) : HTY<K, _, jcrc(cj), jcnt(cj), jtot(cj), jfrom(cj), jeofr(cj), jem(cj), joc(cj), eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P, xs, nv, inb, eofv, stop, key, t, fuel>
  HTJC(cj, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P, hcf, xs, nv, inb, eofv, stop, key, t, fuel, (%ec : Lw.CJ(_, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {Ladvn.pat(_) == True{} : Bool}; hat), (%ec : {Lhf.rfl(_) == True{} : Bool}; hf))

