# Soundness S5: RT (s5rest.bend) carried one step back within a block or
# out of one, on the whole input's view alone (no window): BU, k tokens of
# a Huffman block (the model's block gets them in front); BE, a Huffman
# block's last tokens and its end of block (the block comes back in front
# of the header place); BL, the header place with the last flag set is
# the end. Each takes the step's bits (the view from the state before is
# them, then the view from the state after) and what the step checked
# against the decoder's window, moved to a history of the output length
# (s5h's TSWM / TSLM).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./decoder.bend as Dc
import ./wcodes.bend as Wc
import ./topa.bend as Ta
import ./wmodel.bend as Wm
import ./wstep.bend as Ws
import ./s5h.bend as S5h
import ./s5rest.bend as S5r
import ./s5end.bend as S5e
import ./reader.bend as Rd
import ./hdyn.bend as Hd
import ./outbuf.bend as Ob
import ./dsz.bend as Z
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# Small facts
# -----------

def HcL(+x: Nat) -> {Pk.lenn(S5r.Hc(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(S5r.Hc(p)), p, HcL(p))

def BEQ(+b: Bool) -> {Dc.beq(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# o + (a + b) = a + (o + b)
def SW(+o: Nat, +a: Nat, +b: Nat) -> {Nat.add(o, Nat.add(a, b)) == Nat.add(a, Nat.add(o, b)) : Nat}:
  Equal.trans(Nat, Nat.add(o, Nat.add(a, b)), Nat.add(Nat.add(o, a), b), Nat.add(a, Nat.add(o, b)), Equal.sym(Nat, Nat.add(Nat.add(o, a), b), Nat.add(o, Nat.add(a, b)), Arr.C4.Nat.add_assoc(o, a, b)),
    Equal.trans(Nat, Nat.add(Nat.add(o, a), b), Nat.add(Nat.add(a, o), b), Nat.add(a, Nat.add(o, b)), Equal.cong(Nat, Nat, x => Nat.add(x, b), Nat.add(o, a), Nat.add(a, o), Arr.C4.Nat.add_comm(o, a)), Arr.C4.Nat.add_assoc(a, o, b)))

# o + b = D + c gives o + (a + b) = D + (a + c)
def ARI(+o: Nat, +a: Nat, +b: Nat, +D: Nat, +c: Nat, +h: {Nat.add(o, b) == Nat.add(D, c) : Nat}) -> {Nat.add(o, Nat.add(a, b)) == Nat.add(D, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(o, Nat.add(a, b)), Nat.add(a, Nat.add(o, b)), Nat.add(D, Nat.add(a, c)), SW(o, a, b),
    Equal.trans(Nat, Nat.add(a, Nat.add(o, b)), Nat.add(a, Nat.add(D, c)), Nat.add(D, Nat.add(a, c)), Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(o, b), Nat.add(D, c), h), SW(a, D, c)))

# the phase description's fields
def sdu1(+sd: S5r.SD) -> List<&2, Nat>:
  match sd:
    case S5r.DH{+last}:
      []
    case S5r.DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      l1
    case S5r.DS{+left, +last}:
      []
    case S5r.DE{}:
      []

def sdu2(+sd: S5r.SD) -> List<&2, Nat>:
  match sd:
    case S5r.DH{+last}:
      []
    case S5r.DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      l2
    case S5r.DS{+left, +last}:
      []
    case S5r.DE{}:
      []

def sdf(+sd: S5r.SD) -> Bool:
  match sd:
    case S5r.DH{+last}:
      last
    case S5r.DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      last
    case S5r.DS{+left, +last}:
      last
    case S5r.DE{}:
      False{}

# the tag: 0 header, 1 Huffman, 2 stored, 3 end
def sdt(+sd: S5r.SD) -> Nat:
  match sd:
    case S5r.DH{+last}:
      0n
    case S5r.DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      1n
    case S5r.DS{+left, +last}:
      2n
    case S5r.DE{}:
      3n

# two phase descriptions with different tags are different
def NSD(-A: Type, +a: S5r.SD, +b: S5r.SD, +e: {a == b : S5r.SD}, +ht: {Nat.is_eq(sdt(a), sdt(b)) == False{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_eq(sdt(a), sdt(b)), True{}, Equal.sym(Bool, Nat.is_eq(sdt(a), sdt(b)), False{}, ht),
    Equal.trans(Bool, Nat.is_eq(sdt(a), sdt(b)), Nat.is_eq(sdt(b), sdt(b)), True{}, Equal.cong(S5r.SD, Bool, x => Nat.is_eq(sdt(x), sdt(b)), a, b, e), Pk.eq.refl(sdt(b)))))

# Tokens
# ------

def tapp(+us: List<&2, St.Tk>, +ts: List<&2, St.Tk>) -> List<&2, St.Tk>:
  match us:
    case Nil{}:
      ts
    case Con{+t, +q}:
      Con{t, tapp(q, ts)}

def ENCA(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +us: List<&2, St.Tk>, +ts: List<&2, St.Tk>) -> {St.encts(l1, l2, tapp(us, ts)) == S.app(Wc.enctl(l1, l2, us), St.encts(l1, l2, ts)) : List<&2, Bool>}:
  match us:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      Equal.trans(List<&2, Bool>, S.app(St.enct(l1, l2, t), St.encts(l1, l2, tapp(q, ts))), S.app(St.enct(l1, l2, t), S.app(Wc.enctl(l1, l2, q), St.encts(l1, l2, ts))), S.app(S.app(St.enct(l1, l2, t), Wc.enctl(l1, l2, q)), St.encts(l1, l2, ts)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(St.enct(l1, l2, t), x), St.encts(l1, l2, tapp(q, ts)), S.app(Wc.enctl(l1, l2, q), St.encts(l1, l2, ts)), ENCA(l1, l2, q, ts)),
        Equal.sym(List<&2, Bool>, S.app(S.app(St.enct(l1, l2, t), Wc.enctl(l1, l2, q)), St.encts(l1, l2, ts)), S.app(St.enct(l1, l2, t), S.app(Wc.enctl(l1, l2, q), St.encts(l1, l2, ts))), RB.app.assoc(St.enct(l1, l2, t), Wc.enctl(l1, l2, q), St.encts(l1, l2, ts))))

def TSXA(+us: List<&2, St.Tk>, +ts: List<&2, St.Tk>, +hu: {St.tsx(us) == True{} : Bool}, +ht: {St.tsx(ts) == True{} : Bool}) -> {St.tsx(tapp(us, ts)) == True{} : Bool}:
  match us:
    case Nil{}:
      ht
    case Con{+t, +q}:
      Arr.BP.and.mk(St.tkx(t), St.tsx(tapp(q, ts)), Arr.BP.and.l(St.tkx(t), St.tsx(q), hu), TSXA(q, ts, Arr.BP.and.r(St.tkx(t), St.tsx(q), hu), ht))

# us checked after h, the block's rest well formed after them: the block
# with us in front well formed after h
def MWU(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +us: List<&2, St.Tk>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat,
    +hu: {Wc.tswl(us, l1, l2, h) == True{} : Bool}, +hm: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, St.tsem(us, h), Q) == True{} : Bool}) -> {Wm.mwf(Wm.MU{l1, l2, tapp(us, ts), fin, o, fs, ps}, h, Q) == True{} : Bool}:
  match us:
    case Nil{}:
      hm
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +h2 : List<&2, U32> = Con{b, h}
          +A = Hb.tsw(tapp(q, ts), l1, l2, h2)
          +B = Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(tapp(q, ts), h2), Q))
          +ih = MWU(l1, l2, q, ts, fin, o, fs, ps, h2, Q, Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, h2), hu), hm)
          Arr.BP.and.mk(Bool.and(Hb.tkL(l1, b), A), B, Arr.BP.and.mk(Hb.tkL(l1, b), A, Arr.BP.and.l(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, h2), hu), Arr.BP.and.l(A, B, ih)), Arr.BP.and.r(A, B, ih))
        case St.TC{+lc, +lx, +dc, +dx}:
          +h2 = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)
          +A = Hb.tsw(tapp(q, ts), l1, l2, h2)
          +B = Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(tapp(q, ts), h2), Q))
          +ih = MWU(l1, l2, q, ts, fin, o, fs, ps, h2, Q, Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, h2), hu), hm)
          Arr.BP.and.mk(Bool.and(Hb.tkC(l1, l2, lc, lx, dc, dx, h), A), B, Arr.BP.and.mk(Hb.tkC(l1, l2, lc, lx, dc, dx, h), A, Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, h2), hu), Arr.BP.and.l(A, B, ih)), Arr.BP.and.r(A, B, ih))

# the view from before is X then the view from after: its length
def ZLA(+z: List<&2, U32>, +k: Nat, +Pa: Nat, +C: Nat, +buf: U32, +X: List<&2, Bool>, +Pa2: Nat, +C2: Nat, +buf2: U32, +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(X, S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>})
    -> {S.blen(S5r.zv(z, k, Pa, C, buf)) == Nat.add(S.blen(X), S.blen(S5r.zv(z, k, Pa2, C2, buf2))) : Nat}:
  Equal.trans(Nat, S.blen(S5r.zv(z, k, Pa, C, buf)), S.blen(S.app(X, S5r.zv(z, k, Pa2, C2, buf2))), Nat.add(S.blen(X), S.blen(S5r.zv(z, k, Pa2, C2, buf2))),
    Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S5r.zv(z, k, Pa, C, buf), S.app(X, S5r.zv(z, k, Pa2, C2, buf2)), hv0), RB.app.len(X, S5r.zv(z, k, Pa2, C2, buf2)))

# Huffman tokens
# --------------

def BU.u(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +sd: S5r.SD, +us: List<&2, St.Tk>,
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +m: Wm.Mp, +hv: {S5r.zv(z, k, Pa2, C2, buf2) == S.app(Wm.menc(m), S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw: {Wm.mwf(m, S5r.Hc(Pk.lenn(St.tsem(us, S5r.Hc(L)))), Q) == True{} : Bool}, +hpk: {Ws.mpk(m) == True{} : Bool},
    +ho: {Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, C2, buf2))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)) : Nat},
    +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hx: {St.tsx(ts) == True{} : Bool}, +he: {sd == S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin} : S5r.SD}, +hm: {m == Wm.MU{l1, l2, ts, fin, o, fs, ps} : Wm.Mp},
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(Wc.enctl(l1, l2, us), S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>}, +hw0: {Wc.tswl(us, l1, l2, S5r.Hc(L)) == True{} : Bool}, +hx0: {St.tsx(us) == True{} : Bool})
    -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, sd>:
  +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
  +Z2 = S5r.zv(z, k, Pa2, C2, buf2)
  +M : Wm.Mp = Wm.MU{l1, l2, ts, fin, o, fs, ps}
  +M0 : Wm.Mp = Wm.MU{l1, l2, tapp(us, ts), fin, o, fs, ps}
  +a = Wc.enctl(l1, l2, us)
  +b = St.encts(l1, l2, ts)
  +p = St.encp(fs, ps, o)
  +H = St.tsem(us, S5r.Hc(L))
  +hv1 = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app(a, Z2), S.app(a, S.app(S.app(b, p), Ze)), hv0,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a, x), Z2, S.app(S.app(b, p), Ze), Equal.trans(List<&2, Bool>, Z2, S.app(Wm.menc(m), Ze), S.app(S.app(b, p), Ze), hv, Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, M, hm))))
  +hv2 = Equal.trans(List<&2, Bool>, S.app(a, S.app(S.app(b, p), Ze)), S.app(S.app(a, S.app(b, p)), Ze), S.app(S.app(S.app(a, b), p), Ze),
    Equal.sym(List<&2, Bool>, S.app(S.app(a, S.app(b, p)), Ze), S.app(a, S.app(S.app(b, p), Ze)), RB.app.assoc(a, S.app(b, p), Ze)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, Ze), S.app(a, S.app(b, p)), S.app(S.app(a, b), p), Equal.sym(List<&2, Bool>, S.app(S.app(a, b), p), S.app(a, S.app(b, p)), RB.app.assoc(a, b, p))))
  +hv3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(S.app(x, p), Ze), S.app(a, b), St.encts(l1, l2, tapp(us, ts)), Equal.sym(List<&2, Bool>, St.encts(l1, l2, tapp(us, ts)), S.app(a, b), ENCA(l1, l2, us, ts)))
  +hvF = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app(a, S.app(S.app(b, p), Ze)), S.app(Wm.menc(M0), Ze), hv1, Equal.trans(List<&2, Bool>, S.app(a, S.app(S.app(b, p), Ze)), S.app(S.app(S.app(a, b), p), Ze), S.app(Wm.menc(M0), Ze), hv2, hv3))
  +hwM = Equal.trans(Bool, Wm.mwf(M, H, Q), Wm.mwf(M, S5r.Hc(Pk.lenn(H)), Q), True{}, Equal.sym(Bool, Wm.mwf(M, S5r.Hc(Pk.lenn(H)), Q), Wm.mwf(M, H, Q), S5h.MWFE(M, S5r.Hc(Pk.lenn(H)), H, Q, HcL(Pk.lenn(H)))),
    Equal.trans(Bool, Wm.mwf(M, S5r.Hc(Pk.lenn(H)), Q), Wm.mwf(m, S5r.Hc(Pk.lenn(H)), Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, S5r.Hc(Pk.lenn(H)), Q), M, m, Equal.sym(Wm.Mp, m, M, hm)), hw))
  +hwF = MWU(l1, l2, us, ts, fin, o, fs, ps, S5r.Hc(L), Q, hw0, hwM)
  +hpF = Equal.trans(Bool, Ws.mpk(M0), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), M, m, Equal.sym(Wm.Mp, m, M, hm)), hpk)
  +D = Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k))
  +ho1 = Equal.trans(Nat, Nat.add(o, S.blen(Z2)), Nat.add(S5r.mof(m), S.blen(Z2)), Nat.add(D, S.blen(b)), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(Z2)), M, m, Equal.sym(Wm.Mp, m, M, hm)),
    Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(Z2)), Nat.add(D, S5r.mcur(m)), Nat.add(D, S.blen(b)), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(D, S5r.mcur(x)), m, M, hm)))
  +hoF = Equal.trans(Nat, Nat.add(o, S.blen(S5r.zv(z, k, Pa, C, buf))), Nat.add(o, Nat.add(S.blen(a), S.blen(Z2))), Nat.add(D, S.blen(St.encts(l1, l2, tapp(us, ts)))),
    Equal.cong(Nat, Nat, x => Nat.add(o, x), S.blen(S5r.zv(z, k, Pa, C, buf)), Nat.add(S.blen(a), S.blen(Z2)), ZLA(z, k, Pa, C, buf, a, Pa2, C2, buf2, hv0)),
    Equal.trans(Nat, Nat.add(o, Nat.add(S.blen(a), S.blen(Z2))), Nat.add(D, Nat.add(S.blen(a), S.blen(b))), Nat.add(D, S.blen(St.encts(l1, l2, tapp(us, ts)))), ARI(o, S.blen(a), S.blen(Z2), D, S.blen(b), ho1),
      Equal.cong(Nat, Nat, x => Nat.add(D, x), Nat.add(S.blen(a), S.blen(b)), S.blen(St.encts(l1, l2, tapp(us, ts))), Equal.trans(Nat, Nat.add(S.blen(a), S.blen(b)), S.blen(S.app(a, b)), S.blen(St.encts(l1, l2, tapp(us, ts))), Equal.sym(Nat, S.blen(S.app(a, b)), Nat.add(S.blen(a), S.blen(b)), RB.app.len(a, b)), Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), S.app(a, b), St.encts(l1, l2, tapp(us, ts)), Equal.sym(List<&2, Bool>, St.encts(l1, l2, tapp(us, ts)), S.app(a, b), ENCA(l1, l2, us, ts)))))))
  S5r.RT{inb, I, hI, re, hr, hwr, hdone, hPE, M0, hvF, hwF, hpF, hoF, S5r.PU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, tapp(us, ts), fin, o, fs, ps, TSXA(us, ts, hx0, hx), he, {==}}}

# Exported: k tokens us of a Huffman block (its tables l1, l2), checked
# after a history of L bytes: RT after them (output L + their bytes) gives
# RT before them
def BU(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +fin: Bool, +us: List<&2, St.Tk>,
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(Wc.enctl(l1, l2, us), S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>}, +hw0: {Wc.tswl(us, l1, l2, S5r.Hc(L)) == True{} : Bool}, +hx0: {St.tsx(us) == True{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, C2, buf2, Pk.lenn(St.tsem(us, S5r.Hc(L))), S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, S5r.DH{last}, he, {==})
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          +DB : S5r.SD = S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}
          +e1 = Equal.cong(S5r.SD, List<&2, Nat>, x => sdu1(x), S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, DB, he)
          +e2 = Equal.cong(S5r.SD, List<&2, Nat>, x => sdu2(x), S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, DB, he)
          +hv0b = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app(Wc.enctl(l1, l2, us), S5r.zv(z, k, Pa2, C2, buf2)), S.app(Wc.enctl(l1b, l2b, us), S5r.zv(z, k, Pa2, C2, buf2)), hv0,
            Equal.trans(List<&2, Bool>, S.app(Wc.enctl(l1, l2, us), S5r.zv(z, k, Pa2, C2, buf2)), S.app(Wc.enctl(l1b, l2, us), S5r.zv(z, k, Pa2, C2, buf2)), S.app(Wc.enctl(l1b, l2b, us), S5r.zv(z, k, Pa2, C2, buf2)), Equal.cong(List<&2, Nat>, List<&2, Bool>, x => S.app(Wc.enctl(x, l2, us), S5r.zv(z, k, Pa2, C2, buf2)), l1, l1b, e1), Equal.cong(List<&2, Nat>, List<&2, Bool>, y => S.app(Wc.enctl(l1b, y, us), S5r.zv(z, k, Pa2, C2, buf2)), l2, l2b, e2)))
          +hw0b = Equal.trans(Bool, Wc.tswl(us, l1b, l2b, S5r.Hc(L)), Wc.tswl(us, l1, l2, S5r.Hc(L)), True{},
            Equal.trans(Bool, Wc.tswl(us, l1b, l2b, S5r.Hc(L)), Wc.tswl(us, l1, l2b, S5r.Hc(L)), Wc.tswl(us, l1, l2, S5r.Hc(L)), Equal.cong(List<&2, Nat>, Bool, x => Wc.tswl(us, x, l2b, S5r.Hc(L)), l1b, l1, Equal.sym(List<&2, Nat>, l1, l1b, e1)), Equal.cong(List<&2, Nat>, Bool, y => Wc.tswl(us, l1, y, S5r.Hc(L)), l2b, l2, Equal.sym(List<&2, Nat>, l2, l2b, e2))), hw0)
          BU.u(z, k, zn, Q, Pa, C, buf, Pa2, C2, buf2, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, us, inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, ts, finb, o, fs, ps, hx, he, hm, hv0b, hw0b, hx0)
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, S5r.DS{left, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}, S5r.DE{}, he, {==})

# Huffman end of block
# --------------------

def BE.u(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +fin: Bool, +us: List<&2, St.Tk>,
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +m: Wm.Mp, +hv: {S5r.zv(z, k, Pa2, C2, buf2) == S.app(Wm.menc(m), S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw: {Wm.mwf(m, S5r.Hc(Pk.lenn(St.tsem(us, S5r.Hc(L)))), Q) == True{} : Bool}, +hpk: {Ws.mpk(m) == True{} : Bool},
    +ho: {Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, C2, buf2))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)) : Nat},
    +last: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hl: {Dc.isnilF(fs) == last : Bool}, +ef: {fin == last : Bool}, +hm: {m == Wm.MH{o, fs, ps} : Wm.Mp},
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(St.encts(l1, l2, us), S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>}, +hw0: {Hb.tsw(us, l1, l2, S5r.Hc(L)) == True{} : Bool}, +hx0: {St.tsx(us) == True{} : Bool})
    -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>:
  +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
  +Z2 = S5r.zv(z, k, Pa2, C2, buf2)
  +M : Wm.Mp = Wm.MH{o, fs, ps}
  +M0 : Wm.Mp = Wm.MU{l1, l2, us, fin, o, fs, ps}
  +a = St.encts(l1, l2, us)
  +p = St.encp(fs, ps, o)
  +Hs = St.tsem(us, S5r.Hc(L))
  +hvF = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app(a, Z2), S.app(S.app(a, p), Ze), hv0,
    Equal.trans(List<&2, Bool>, S.app(a, Z2), S.app(a, S.app(p, Ze)), S.app(S.app(a, p), Ze),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a, x), Z2, S.app(p, Ze), Equal.trans(List<&2, Bool>, Z2, S.app(Wm.menc(m), Ze), S.app(p, Ze), hv, Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, M, hm))),
      Equal.sym(List<&2, Bool>, S.app(S.app(a, p), Ze), S.app(a, S.app(p, Ze)), RB.app.assoc(a, p, Ze))))
  +hbq = Equal.trans(Bool, Dc.beq(fin, Dc.isnilF(fs)), Dc.beq(fin, fin), True{}, Equal.cong(Bool, Bool, x => Dc.beq(fin, x), Dc.isnilF(fs), fin, Equal.trans(Bool, Dc.isnilF(fs), last, fin, hl, Equal.sym(Bool, fin, last, ef))), BEQ(fin))
  +hwg = Equal.trans(Bool, Dc.wfg(fs, Hs, Q), Dc.wfg(fs, S5r.Hc(Pk.lenn(Hs)), Q), True{}, Equal.sym(Bool, Dc.wfg(fs, S5r.Hc(Pk.lenn(Hs)), Q), Dc.wfg(fs, Hs, Q), S5h.WFGE(fs, S5r.Hc(Pk.lenn(Hs)), Hs, Q, HcL(Pk.lenn(Hs)))),
    Equal.trans(Bool, Wm.mwf(M, S5r.Hc(Pk.lenn(Hs)), Q), Wm.mwf(m, S5r.Hc(Pk.lenn(Hs)), Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, S5r.Hc(Pk.lenn(Hs)), Q), M, m, Equal.sym(Wm.Mp, m, M, hm)), hw))
  +hwF = Arr.BP.and.mk(Hb.tsw(us, l1, l2, S5r.Hc(L)), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, Hs, Q)), hw0, Arr.BP.and.mk(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, Hs, Q), hbq, hwg))
  +hpF = Equal.trans(Bool, Ws.mpk(M0), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), M, m, Equal.sym(Wm.Mp, m, M, hm)), hpk)
  +D = Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k))
  +ho1 = Equal.trans(Nat, Nat.add(o, S.blen(Z2)), Nat.add(S5r.mof(m), S.blen(Z2)), Nat.add(D, 0n), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(Z2)), M, m, Equal.sym(Wm.Mp, m, M, hm)),
    Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(Z2)), Nat.add(D, S5r.mcur(m)), Nat.add(D, 0n), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(D, S5r.mcur(x)), m, M, hm)))
  +hoF = Equal.trans(Nat, Nat.add(o, S.blen(S5r.zv(z, k, Pa, C, buf))), Nat.add(o, Nat.add(S.blen(a), S.blen(Z2))), Nat.add(D, S.blen(a)),
    Equal.cong(Nat, Nat, x => Nat.add(o, x), S.blen(S5r.zv(z, k, Pa, C, buf)), Nat.add(S.blen(a), S.blen(Z2)), ZLA(z, k, Pa, C, buf, a, Pa2, C2, buf2, hv0)),
    Equal.trans(Nat, Nat.add(o, Nat.add(S.blen(a), S.blen(Z2))), Nat.add(D, Nat.add(S.blen(a), 0n)), Nat.add(D, S.blen(a)), ARI(o, S.blen(a), S.blen(Z2), D, 0n, ho1),
      Equal.cong(Nat, Nat, x => Nat.add(D, x), Nat.add(S.blen(a), 0n), S.blen(a), Arr.C4.Nat.add_zero(S.blen(a)))))
  S5r.RT{inb, I, hI, re, hr, hwr, hdone, hPE, M0, hvF, hwF, hpF, hoF, S5r.PU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, us, fin, o, fs, ps, hx0, {==}, {==}}}

# Exported: a Huffman block's last tokens us and its end of block, checked
# after L bytes: RT at the header after (the flag fin) gives RT before
def BE(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +fin: Bool, +us: List<&2, St.Tk>,
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(St.encts(l1, l2, us), S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>}, +hw0: {Hb.tsw(us, l1, l2, S5r.Hc(L)) == True{} : Bool}, +hx0: {St.tsx(us) == True{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, C2, buf2, Pk.lenn(St.tsem(us, S5r.Hc(L))), S5r.DH{fin}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          BE.u(z, k, zn, Q, Pa, C, buf, Pa2, C2, buf2, L, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin, us, inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, last, o, fs, ps, hl, Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DH{fin}, S5r.DH{last}, he), hm, hv0, hw0, hx0)
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>, S5r.DH{fin}, S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}, he, {==})
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>, S5r.DH{fin}, S5r.DS{left, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>, S5r.DH{fin}, S5r.DE{}, he, {==})

# Exported: the header place with the last flag set is the end
def BL(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +L: Nat, t: S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DE{}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{True{}}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{True{}}>, S5r.DE{}, S5r.DH{last}, he, {==})
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{True{}}>, S5r.DE{}, S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}, he, {==})
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{True{}}>, S5r.DE{}, S5r.DS{left, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          S5r.RT{inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, S5r.PH{True{}, o, [], ps, {==}, {==}, hm}}

# Headers
# -------

# reassociating a header's bits
def AS2(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +Y: List<&2, Bool>) -> {S.app(a1, S.app(a2, Y)) == S.app(S.app(a1, a2), Y) : List<&2, Bool>}:
  Equal.sym(List<&2, Bool>, S.app(S.app(a1, a2), Y), S.app(a1, S.app(a2, Y)), RB.app.assoc(a1, a2, Y))

def AS3(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +a3: List<&2, Bool>, +Y: List<&2, Bool>) -> {S.app(a1, S.app(a2, S.app(a3, Y))) == S.app(S.app(a1, S.app(a2, a3)), Y) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(a1, S.app(a2, S.app(a3, Y))), S.app(a1, S.app(S.app(a2, a3), Y)), S.app(S.app(a1, S.app(a2, a3)), Y), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a1, x), S.app(a2, S.app(a3, Y)), S.app(S.app(a2, a3), Y), AS2(a2, a3, Y)), AS2(a1, S.app(a2, a3), Y))

def AS4(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +a3: List<&2, Bool>, +a4: List<&2, Bool>, +Y: List<&2, Bool>) -> {S.app(a1, S.app(a2, S.app(a3, S.app(a4, Y)))) == S.app(S.app(a1, S.app(a2, S.app(a3, a4))), Y) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(a1, S.app(a2, S.app(a3, S.app(a4, Y)))), S.app(a1, S.app(S.app(a2, S.app(a3, a4)), Y)), S.app(S.app(a1, S.app(a2, S.app(a3, a4))), Y), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a1, x), S.app(a2, S.app(a3, S.app(a4, Y))), S.app(S.app(a2, S.app(a3, a4)), Y), AS3(a2, a3, a4, Y)), AS2(a1, S.app(a2, S.app(a3, a4)), Y))

def AS5(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +a3: List<&2, Bool>, +a4: List<&2, Bool>, +a5: List<&2, Bool>, +Y: List<&2, Bool>) -> {S.app(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, Y))))) == S.app(S.app(a1, S.app(a2, S.app(a3, S.app(a4, a5)))), Y) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, Y))))), S.app(a1, S.app(S.app(a2, S.app(a3, S.app(a4, a5))), Y)), S.app(S.app(a1, S.app(a2, S.app(a3, S.app(a4, a5)))), Y), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a1, x), S.app(a2, S.app(a3, S.app(a4, S.app(a5, Y)))), S.app(S.app(a2, S.app(a3, S.app(a4, a5))), Y), AS4(a2, a3, a4, a5, Y)), AS2(a1, S.app(a2, S.app(a3, S.app(a4, a5))), Y))

def AS6(+a1: List<&2, Bool>, +a2: List<&2, Bool>, +a3: List<&2, Bool>, +a4: List<&2, Bool>, +a5: List<&2, Bool>, +a6: List<&2, Bool>, +Y: List<&2, Bool>) -> {S.app(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, S.app(a6, Y)))))) == S.app(S.app(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6))))), Y) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, S.app(a6, Y)))))), S.app(a1, S.app(S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6)))), Y)), S.app(S.app(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6))))), Y), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a1, x), S.app(a2, S.app(a3, S.app(a4, S.app(a5, S.app(a6, Y))))), S.app(S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6)))), Y), AS5(a2, a3, a4, a5, a6, Y)), AS2(a1, S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6)))), Y))

# a and t then y is t then a and y
def ASH(+a: Bool, +t: Bool, +y: Bool) -> {Bool.and(Bool.and(a, t), y) == Bool.and(t, Bool.and(a, y)) : Bool}:
  match a t:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def MUE(+l1: List<&2, Nat>, +l1b: List<&2, Nat>, +l2: List<&2, Nat>, +l2b: List<&2, Nat>, +fin: Bool, +finb: Bool, +ts: List<&2, St.Tk>, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +e1: {l1 == l1b : List<&2, Nat>}, +e2: {l2 == l2b : List<&2, Nat>}, +e3: {fin == finb : Bool}) -> {Wm.MU{l1, l2, ts, fin, o, fs, ps} == Wm.MU{l1b, l2b, ts, finb, o, fs, ps} : Wm.Mp}:
  Equal.trans(Wm.Mp, Wm.MU{l1, l2, ts, fin, o, fs, ps}, Wm.MU{l1b, l2, ts, fin, o, fs, ps}, Wm.MU{l1b, l2b, ts, finb, o, fs, ps}, Equal.cong(List<&2, Nat>, Wm.Mp, x => Wm.MU{x, l2, ts, fin, o, fs, ps}, l1, l1b, e1),
    Equal.trans(Wm.Mp, Wm.MU{l1b, l2, ts, fin, o, fs, ps}, Wm.MU{l1b, l2b, ts, fin, o, fs, ps}, Wm.MU{l1b, l2b, ts, finb, o, fs, ps}, Equal.cong(List<&2, Nat>, Wm.Mp, x => Wm.MU{l1b, x, ts, fin, o, fs, ps}, l2, l2b, e2), Equal.cong(Bool, Wm.Mp, x => Wm.MU{l1b, l2b, ts, x, o, fs, ps}, fin, finb, e3)))

# the offset before a step: D less the view's bits (C <= 8 Pa, Pa <= Ez)
def OFB(+z: List<&2, U32>, +k: Nat, +Pa: Nat, +C: Nat, +buf: U32, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}) -> {Nat.add(Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), S.blen(S5r.zv(z, k, Pa, C, buf))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n) : Nat}:
  +V = S.blen(S5r.zv(z, k, Pa, C, buf))
  Equal.trans(Nat, Nat.add(Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), V), V), Nat.add(V, Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), V)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n), Arr.C4.Nat.add_comm(Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), V), V),
    Equal.trans(Nat, Nat.add(V, Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), V)), Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n), Rd.add.sub(V, Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.ZVLE(z, k, Pa, C, buf, hC, hPE0)), Equal.sym(Nat, Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n), Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), Arr.C4.Nat.add_zero(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k))))))

# o + (x + b) = D, o2 + b = D + c: o + (x + c) = o2
def OFE(+o: Nat, +x: Nat, +b: Nat, +D: Nat, +c: Nat, +o2: Nat, +h: {Nat.add(o, Nat.add(x, b)) == Nat.add(D, 0n) : Nat}, +h2: {Nat.add(o2, b) == Nat.add(D, c) : Nat}) -> {Nat.add(o, Nat.add(x, c)) == o2 : Nat}:
  +t = Nat.add(o, Nat.add(x, c))
  +e1 = Equal.trans(Nat, Nat.add(b, t), Nat.add(o, Nat.add(b, Nat.add(x, c))), Nat.add(o, Nat.add(x, Nat.add(b, c))), SW(b, o, Nat.add(x, c)), Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(b, Nat.add(x, c)), Nat.add(x, Nat.add(b, c)), SW(b, x, c)))
  +e2 = Equal.trans(Nat, Nat.add(o, Nat.add(x, Nat.add(b, c))), Nat.add(o, Nat.add(Nat.add(x, b), c)), Nat.add(Nat.add(o, Nat.add(x, b)), c),
    Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(x, Nat.add(b, c)), Nat.add(Nat.add(x, b), c), Equal.sym(Nat, Nat.add(Nat.add(x, b), c), Nat.add(x, Nat.add(b, c)), Arr.C4.Nat.add_assoc(x, b, c))),
    Equal.sym(Nat, Nat.add(Nat.add(o, Nat.add(x, b)), c), Nat.add(o, Nat.add(Nat.add(x, b), c)), Arr.C4.Nat.add_assoc(o, Nat.add(x, b), c)))
  +e3 = Equal.trans(Nat, Nat.add(Nat.add(o, Nat.add(x, b)), c), Nat.add(D, c), Nat.add(b, o2),
    Equal.cong(Nat, Nat, y => Nat.add(y, c), Nat.add(o, Nat.add(x, b)), D, Equal.trans(Nat, Nat.add(o, Nat.add(x, b)), Nat.add(D, 0n), D, h, Arr.C4.Nat.add_zero(D))),
    Equal.trans(Nat, Nat.add(D, c), Nat.add(o2, b), Nat.add(b, o2), Equal.sym(Nat, Nat.add(o2, b), Nat.add(D, c), h2), Arr.C4.Nat.add_comm(o2, b)))
  S5e.LCAN(b, t, o2, Equal.trans(Nat, Nat.add(b, t), Nat.add(o, Nat.add(x, Nat.add(b, c))), Nat.add(b, o2), e1, Equal.trans(Nat, Nat.add(o, Nat.add(x, Nat.add(b, c))), Nat.add(Nat.add(o, Nat.add(x, b)), c), Nat.add(b, o2), e2, e3)))

# a Huffman block's header X (block b, tables lit / dst, tokens ts), at
# the offset o of the view before it: RT after it (in the block) gives RT
# before it (at a header, not the last)
def BH.u(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +fin: Bool, +b: St.Blk, +X: List<&2, Bool>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o2: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +m: Wm.Mp, +hv: {S5r.zv(z, k, Pa2, C2, buf2) == S.app(Wm.menc(m), S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>},
    +hw: {Wm.mwf(m, S5r.Hc(L), Q) == True{} : Bool}, +hpk: {Ws.mpk(m) == True{} : Bool},
    +ho: {Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, C2, buf2))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)) : Nat},
    +hm: {m == Wm.MU{lit, dst, ts, fin, o2, fs, ps} : Wm.Mp}, +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(X, S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool},
    +eM: {Wm.menc(Wm.MH{Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), Con{St.Fb{fin, b}, fs}, Con{[], ps}}) == S.app(X, Wm.menc(Wm.MU{lit, dst, ts, fin, Nat.add(Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), S.blen(St.encb(fin, Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), b))), fs, ps})) : List<&2, Bool>},
    +eB: {S.blen(St.encb(fin, Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), b)) == Nat.add(S.blen(X), S.blen(St.encts(lit, dst, ts))) : Nat},
    +okx: Bool, +hokx: {okx == True{} : Bool}, +eok: {Dc.okb(b, S5r.Hc(L), Q) == Bool.and(Hb.tsw(ts, lit, dst, S5r.Hc(L)), okx) : Bool},
    +hbs: {St.bsem(b, S5r.Hc(L)) == St.tsem(ts, S5r.Hc(L)) : List<&2, U32>}, +hpo: {St.pok(b, Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), []) == True{} : Bool})
    -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>:
  +o = Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf)))
  +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
  +Z2 = S5r.zv(z, k, Pa2, C2, buf2)
  +M : Wm.Mp = Wm.MU{lit, dst, ts, fin, o2, fs, ps}
  +F0 : List<&2, St.Fb> = Con{St.Fb{fin, b}, fs}
  +M0 : Wm.Mp = Wm.MH{o, F0, Con{[], ps}}
  +c = S.blen(St.encts(lit, dst, ts))
  +hB = OFB(z, k, Pa, C, buf, hC, hPE0)
  +ho2 = Equal.trans(Nat, Nat.add(o2, S.blen(Z2)), Nat.add(S5r.mof(m), S.blen(Z2)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), c), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(Z2)), M, m, Equal.sym(Wm.Mp, m, M, hm)),
    Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(Z2)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), c), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(x)), m, M, hm)))
  +hB2 = Equal.trans(Nat, Nat.add(o, Nat.add(S.blen(X), S.blen(Z2))), Nat.add(o, S.blen(S5r.zv(z, k, Pa, C, buf))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n), Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(S.blen(X), S.blen(Z2)), S.blen(S5r.zv(z, k, Pa, C, buf)), Equal.sym(Nat, S.blen(S5r.zv(z, k, Pa, C, buf)), Nat.add(S.blen(X), S.blen(Z2)), ZLA(z, k, Pa, C, buf, X, Pa2, C2, buf2, hv0))), hB)
  +eo = Equal.trans(Nat, Nat.add(o, S.blen(St.encb(fin, o, b))), Nat.add(o, Nat.add(S.blen(X), c)), o2, Equal.cong(Nat, Nat, y => Nat.add(o, y), S.blen(St.encb(fin, o, b)), Nat.add(S.blen(X), c), eB), OFE(o, S.blen(X), S.blen(Z2), Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), c, o2, hB2, ho2))
  +eMm = Equal.trans(List<&2, Bool>, Wm.menc(M0), S.app(X, Wm.menc(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, b))), fs, ps})), S.app(X, Wm.menc(m)), eM,
    Equal.trans(List<&2, Bool>, S.app(X, Wm.menc(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, b))), fs, ps})), S.app(X, Wm.menc(M)), S.app(X, Wm.menc(m)), Equal.cong(Nat, List<&2, Bool>, y => S.app(X, Wm.menc(Wm.MU{lit, dst, ts, fin, y, fs, ps})), Nat.add(o, S.blen(St.encb(fin, o, b))), o2, eo),
      Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(X, Wm.menc(x)), M, m, Equal.sym(Wm.Mp, m, M, hm))))
  +hvF = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app(X, Z2), S.app(Wm.menc(M0), Ze), hv0,
    Equal.trans(List<&2, Bool>, S.app(X, Z2), S.app(X, S.app(Wm.menc(m), Ze)), S.app(Wm.menc(M0), Ze), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(X, x), Z2, S.app(Wm.menc(m), Ze), hv),
      Equal.trans(List<&2, Bool>, S.app(X, S.app(Wm.menc(m), Ze)), S.app(S.app(X, Wm.menc(m)), Ze), S.app(Wm.menc(M0), Ze), AS2(X, Wm.menc(m), Ze), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, Ze), S.app(X, Wm.menc(m)), Wm.menc(M0), Equal.sym(List<&2, Bool>, Wm.menc(M0), S.app(X, Wm.menc(m)), eMm)))))
  +H = S5r.Hc(L)
  +R1 = Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(ts, H), Q))
  +hwM = Equal.trans(Bool, Wm.mwf(M, H, Q), Wm.mwf(m, H, Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, H, Q), M, m, Equal.sym(Wm.Mp, m, M, hm)), hw)
  +htw = Arr.BP.and.l(Hb.tsw(ts, lit, dst, H), R1, hwM)
  +hR1 = Arr.BP.and.r(Hb.tsw(ts, lit, dst, H), R1, hwM)
  +hok = Equal.trans(Bool, Dc.okb(b, H, Q), Bool.and(Hb.tsw(ts, lit, dst, H), okx), True{}, eok, Arr.BP.and.mk(Hb.tsw(ts, lit, dst, H), okx, htw, hokx))
  +hR2 = Equal.trans(Bool, Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.bsem(b, H), Q)), R1, True{}, Equal.cong(List<&2, U32>, Bool, y => Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, y, Q)), St.bsem(b, H), St.tsem(ts, H), hbs), hR1)
  +hwF = Arr.BP.and.mk(Dc.okb(b, H, Q), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.bsem(b, H), Q)), hok, hR2)
  +hpM = Equal.trans(Bool, St.padsok(fs, ps, o2), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), M, m, Equal.sym(Wm.Mp, m, M, hm)), hpk)
  +hpF = Arr.BP.and.mk(St.pok(b, o, []), St.padsok(fs, ps, Nat.add(o, S.blen(St.encb(fin, o, b)))), hpo, Equal.trans(Bool, St.padsok(fs, ps, Nat.add(o, S.blen(St.encb(fin, o, b)))), St.padsok(fs, ps, o2), True{}, Equal.cong(Nat, Bool, y => St.padsok(fs, ps, y), Nat.add(o, S.blen(St.encb(fin, o, b))), o2, eo), hpM))
  S5r.RT{inb, I, hI, re, hr, hwr, hdone, hPE, M0, hvF, hwF, hpF, hB, S5r.PH{False{}, o, F0, Con{[], ps}, {==}, {==}, {==}}}

# Exported: a fixed block's header: RT in the block after it gives RT at
# the header
def BF(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +fin: Bool, +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app([fin, True{}, False{}], S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, C2, buf2, L, S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          +DB : S5r.SD = S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}
          +e1 = Equal.cong(S5r.SD, List<&2, Nat>, x => sdu1(x), S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}, DB, he)
          +e2 = Equal.cong(S5r.SD, List<&2, Nat>, x => sdu2(x), S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}, DB, he)
          +e3 = Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}, DB, he)
          +hm2 = Equal.trans(Wm.Mp, m, Wm.MU{l1b, l2b, ts, finb, o, fs, ps}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, o, fs, ps}, hm, Equal.sym(Wm.Mp, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, o, fs, ps}, Wm.MU{l1b, l2b, ts, finb, o, fs, ps}, MUE(St.fixlit(), l1b, St.fixdst(), l2b, fin, finb, ts, o, fs, ps, e1, e2, e3)))
          BH.u(z, k, zn, Q, Pa, C, buf, Pa2, C2, buf2, L, fin, St.BF{ts}, [fin, True{}, False{}], St.fixlit(), St.fixdst(), ts, o, fs, ps, inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, hm2, hv0, hC, hPE0,
            Wm.MF.enc(fin, ts, Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf))), fs, Con{[], ps}), RB.app.len([fin, True{}, False{}], St.encts(St.fixlit(), St.fixdst(), ts)), St.tsx(ts), hx, {==}, {==}, {==})
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}, S5r.DH{last}, he, {==})
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}, S5r.DS{left, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DU{dl1, Lt1, St.fixlit(), nU1, dl2, Lt2, St.fixdst(), nU2, fin}, S5r.DE{}, he, {==})

# Exported: a dynamic block's header (tables lit / dst): RT in the block
# after it gives RT at the header
def BD(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +C2: Nat, +buf2: U32, +L: Nat, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>,
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), S5r.zv(z, k, Pa2, C2, buf2))))))) : List<&2, Bool>}, +hwd: {Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}, +h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, +hr16: {St.r16(rle) == True{} : Bool}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, C2, buf2, L, S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          +DB : S5r.SD = S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}
          +e1 = Equal.cong(S5r.SD, List<&2, Nat>, x => sdu1(x), S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}, DB, he)
          +e2 = Equal.cong(S5r.SD, List<&2, Nat>, x => sdu2(x), S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}, DB, he)
          +e3 = Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}, DB, he)
          +hm2 = Equal.trans(Wm.Mp, m, Wm.MU{l1b, l2b, ts, finb, o, fs, ps}, Wm.MU{lit, dst, ts, fin, o, fs, ps}, hm, Equal.sym(Wm.Mp, Wm.MU{lit, dst, ts, fin, o, fs, ps}, Wm.MU{l1b, l2b, ts, finb, o, fs, ps}, MUE(lit, l1b, dst, l2b, fin, finb, ts, o, fs, ps, e1, e2, e3)))
          +O0 = Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf)))
          +MUo : Wm.Mp = Wm.MU{lit, dst, ts, fin, Nat.add(O0, S.blen(St.encb(fin, O0, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), fs, ps}
          +eM = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{O0, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, fs}, Con{[], ps}}), S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), Wm.menc(MUo))))))), S.app(S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle)))))), Wm.menc(MUo)), Wm.MD.enc(fin, nl, nd, nc, cl, rle, lit, dst, ts, O0, fs, Con{[], ps}), AS6([fin, False{}, True{}], S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), St.enccl(nc, 0n, cl), St.encr(cl, rle), Wm.menc(MUo)))
          +eB = Equal.trans(Nat, S.blen(St.encb(fin, O0, St.BD{nl, nd, nc, cl, rle, lit, dst, ts})), S.blen(S.app(S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle)))))), St.encts(lit, dst, ts))), Nat.add(S.blen(S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle))))))), S.blen(St.encts(lit, dst, ts))),
            Equal.cong(List<&2, Bool>, Nat, y => S.blen(y), St.encb(fin, O0, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}), S.app(S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle)))))), St.encts(lit, dst, ts)), AS6([fin, False{}, True{}], S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), St.enccl(nc, 0n, cl), St.encr(cl, rle), St.encts(lit, dst, ts))), RB.app.len(S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle)))))), St.encts(lit, dst, ts)))
          +hv1 = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), S5r.zv(z, k, Pa2, C2, buf2))))))), S.app(S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle)))))), S5r.zv(z, k, Pa2, C2, buf2)), hv0, AS6([fin, False{}, True{}], S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), St.enccl(nc, 0n, cl), St.encr(cl, rle), S5r.zv(z, k, Pa2, C2, buf2)))
          +hokx = Arr.BP.and.mk(Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Bool.and(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts))), hwd, Arr.BP.and.mk(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), h287, Arr.BP.and.mk(St.r16(rle), St.tsx(ts), hr16, hx)))
          BH.u(z, k, zn, Q, Pa, C, buf, Pa2, C2, buf2, L, fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), St.encr(cl, rle)))))), lit, dst, ts, o, fs, ps, inb, I, hI, re, hr, hwr, hdone, hPE, m, hv, hw, hpk, ho, hm2, hv1, hC, hPE0,
            eM, eB, Bool.and(Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Bool.and(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)))), hokx, ASH(Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, S5r.Hc(L)), Bool.and(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)))), {==}, {==})
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}, S5r.DH{last}, he, {==})
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}, S5r.DS{left, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DU{dl1, Lt1, lit, nU1, dl2, Lt2, dst, nU2, fin}, S5r.DE{}, he, {==})

# Stored blocks
# -------------

def sds(+sd: S5r.SD) -> U32:
  match sd:
    case S5r.DH{+last}:
      0
    case S5r.DU{+dl1, +Lt1, +l1, +nU1, +dl2, +Lt2, +l2, +nU2, +last}:
      0
    case S5r.DS{+left, +last}:
      left
    case S5r.DE{}:
      0

def ueq.refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), U32.is_eq(x, x), Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x))), Pk.eq.refl(U32.to_nat(x)))

# a segment's reads are bytes
def BOKS(m: Nat, +rs: List<&2, U32>, +P: Nat) -> {Dc.bok(Rd.seg(m, rs, P)) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      +B = Pk.Sp(rs, P)
      +e = Equal.trans(Bool, U32.is_eq(U32.and(B, 255), B), U32.is_eq(B, B), True{}, Equal.cong(U32, Bool, w => U32.is_eq(w, B), U32.and(B, 255), B, Ob.and255(B, Rd.Sp.hi(rs, P))), ueq.refl(B))
      Arr.BP.and.mk(U32.is_eq(U32.and(B, 255), B), Dc.bok(Rd.seg(q, rs, 1n+P)), e, BOKS(q, rs, 1n+P))

def BBA(+a: List<&2, U32>, +b: List<&2, U32>) -> {S.bbits(Lk.lapp(a, b)) == S.app(S.bbits(a), S.bbits(b)) : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, x), S.bbits(Lk.lapp(t, b))), S.app(S.bitsn(8n, x), S.app(S.bbits(t), S.bbits(b))), S.app(S.app(S.bitsn(8n, x), S.bbits(t)), S.bbits(b)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, x), y), S.bbits(Lk.lapp(t, b)), S.app(S.bbits(t), S.bbits(b)), BBA(t, b)),
        Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, x), S.bbits(t)), S.bbits(b)), S.app(S.bitsn(8n, x), S.app(S.bbits(t), S.bbits(b))), RB.app.assoc(S.bitsn(8n, x), S.bbits(t), S.bbits(b))))

def BOKA(+a: List<&2, U32>, +b: List<&2, U32>, +ha: {Dc.bok(a) == True{} : Bool}, +hb: {Dc.bok(b) == True{} : Bool}) -> {Dc.bok(Lk.lapp(a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_eq(U32.and(x, 255), x), Dc.bok(Lk.lapp(t, b)), Arr.BP.and.l(U32.is_eq(U32.and(x, 255), x), Dc.bok(t), ha), BOKA(t, b, Arr.BP.and.r(U32.is_eq(U32.and(x, 255), x), Dc.bok(t), ha), hb))

def ONA(+a: List<&2, U32>, +b: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Lk.lapp(a, b), h) == St.onto(b, St.onto(a, h)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      ONA(t, b, Con{x, h})

def LBA(+a: List<&2, U32>, +b: List<&2, U32>) -> {St.lenb(Lk.lapp(a, b)) == Nat.add(St.lenb(a), St.lenb(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, y => 1n+y, St.lenb(Lk.lapp(t, b)), Nat.add(St.lenb(t), St.lenb(b)), LBA(t, b))

def MSE(+bs: List<&2, U32>, +fin: Bool, +finb: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +e: {fin == finb : Bool}) -> {Wm.MS{bs, fin, o, fs, ps} == Wm.MS{bs, finb, o, fs, ps} : Wm.Mp}:
  Equal.cong(Bool, Wm.Mp, x => Wm.MS{bs, x, o, fs, ps}, fin, finb, e)

# pad(x) is r when x + r is a whole number of bytes
def PADR(+x: Nat, +r: Nat, +hr: {Nat.is_lt(r, 8n) == True{} : Bool}, +h: {Dc.r8(Nat.add(x, r)) == 0n : Nat}) -> {St.pad(x) == r : Nat}:
  Equal.trans(Nat, St.pad(x), St.pad(Dc.r8(x)), r, Dc.pad.r8(x), Dc.pr(Dc.r8(x), r, Dc.r8.lt(x), hr, Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(x), r)), Dc.r8(Nat.add(x, r)), 0n, Equal.sym(Nat, Dc.r8(Nat.add(x, r)), Dc.r8(Nat.add(Dc.r8(x), r)), Dc.r8.add(x, r)), h)))

def R8D8(+m: Nat) -> {Dc.r8(Ta.d8(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      R8D8(q)

# a stored header's bits: three, the pad, LEN, NLEN
def XL(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: U32, +d: U32) -> {S.blen(S.app(a, S.app(b, S.app(S.bitsn(16n, c), S.bitsn(16n, d))))) == Nat.add(S.blen(a), Nat.add(S.blen(b), 32n)) : Nat}:
  +B1 = S.bitsn(16n, c)
  +B2 = S.bitsn(16n, d)
  +e3 = Equal.trans(Nat, S.blen(S.app(B1, B2)), Nat.add(S.blen(B1), S.blen(B2)), 32n, RB.app.len(B1, B2), Equal.trans(Nat, Nat.add(S.blen(B1), S.blen(B2)), Nat.add(16n, S.blen(B2)), 32n, Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(B2)), S.blen(B1), 16n, RB.bits.len(16n, c)), Equal.cong(Nat, Nat, y => Nat.add(16n, y), S.blen(B2), 16n, RB.bits.len(16n, d))))
  +e2 = Equal.trans(Nat, S.blen(S.app(b, S.app(B1, B2))), Nat.add(S.blen(b), S.blen(S.app(B1, B2))), Nat.add(S.blen(b), 32n), RB.app.len(b, S.app(B1, B2)), Equal.cong(Nat, Nat, y => Nat.add(S.blen(b), y), S.blen(S.app(B1, B2)), 32n, e3))
  Equal.trans(Nat, S.blen(S.app(a, S.app(b, S.app(B1, B2)))), Nat.add(S.blen(a), S.blen(S.app(b, S.app(B1, B2)))), Nat.add(S.blen(a), Nat.add(S.blen(b), 32n)), RB.app.len(a, S.app(b, S.app(B1, B2))), Equal.cong(Nat, Nat, y => Nat.add(S.blen(a), y), S.blen(S.app(b, S.app(B1, B2))), Nat.add(S.blen(b), 32n), e2))

# o + (x + b) = D + 0, b = 8 (Ez - P), D = 8 Ez, P <= Ez: o + x = 8 P
def OF8(+o: Nat, +x: Nat, +Ez: Nat, +P: Nat, +hP: {Nat.is_lt(Ez, P) == False{} : Bool}, +h: {Nat.add(o, Nat.add(x, Ta.d8(Nat.sub(Ez, P)))) == Nat.add(Ta.d8(Ez), 0n) : Nat}) -> {Nat.add(o, x) == Ta.d8(P) : Nat}:
  +b = Ta.d8(Nat.sub(Ez, P))
  +eE = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(P, Nat.sub(Ez, P))), Nat.add(Ta.d8(P), b), Equal.cong(Nat, Nat, y => Ta.d8(y), Ez, Nat.add(P, Nat.sub(Ez, P)), Equal.sym(Nat, Nat.add(P, Nat.sub(Ez, P)), Ez, Z.add.sub(P, Ez, hP))), Ta.d8.add(P, Nat.sub(Ez, P)))
  +e1 = Equal.trans(Nat, Nat.add(b, Nat.add(o, x)), Nat.add(o, Nat.add(x, b)), Nat.add(b, Ta.d8(P)),
    Equal.trans(Nat, Nat.add(b, Nat.add(o, x)), Nat.add(o, Nat.add(b, x)), Nat.add(o, Nat.add(x, b)), SW(b, o, x), Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(b, x), Nat.add(x, b), Arr.C4.Nat.add_comm(b, x))),
    Equal.trans(Nat, Nat.add(o, Nat.add(x, b)), Ta.d8(Ez), Nat.add(b, Ta.d8(P)), Equal.trans(Nat, Nat.add(o, Nat.add(x, b)), Nat.add(Ta.d8(Ez), 0n), Ta.d8(Ez), h, Arr.C4.Nat.add_zero(Ta.d8(Ez))),
      Equal.trans(Nat, Ta.d8(Ez), Nat.add(Ta.d8(P), b), Nat.add(b, Ta.d8(P)), eE, Arr.C4.Nat.add_comm(Ta.d8(P), b))))
  S5e.LCAN(b, Nat.add(o, x), Ta.d8(P), e1)

# a stored block's header (the last flag fin, padding Pb, LEN slen, NLEN
# nl) in front of the view from Pa2 (an empty buffer): RT after it (in the
# block's bytes bs, or past an empty one) gives RT before it
def BSH.u(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +L: Nat, +fin: Bool, +slen: U32, +nl: U32, +Pb: List<&2, Bool>, +bs: List<&2, U32>, +o2: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +hvA: {S5r.zv(z, k, Pa2, 0n, 0) == S.app(Wm.menc(Wm.MS{bs, fin, o2, fs, ps}), S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>}, +hwA: {Wm.mwf(Wm.MS{bs, fin, o2, fs, ps}, S5r.Hc(L), Q) == True{} : Bool}, +hpA: {St.padsok(fs, ps, o2) == True{} : Bool},
    +hoA: {Nat.add(o2, S.blen(S5r.zv(z, k, Pa2, 0n, 0))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S.bbits(bs))) : Nat},
    +hlen: {U32.to_nat(slen) == St.lenb(bs) : Nat}, +hval: {S.val(S.bitsn(16n, slen)) == U32.to_nat(slen) : Nat}, +hN: {nl == U32.xor(slen, 65535) : U32}, +hPb: {Nat.is_lt(S.blen(Pb), 8n) == True{} : Bool},
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, nl), S5r.zv(z, k, Pa2, 0n, 0))))) : List<&2, Bool>}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}, +hP2: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa2) == False{} : Bool})
    -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>:
  +o = Nat.sub(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S5r.zv(z, k, Pa, C, buf)))
  +Ez = Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)
  +Z2 = S5r.zv(z, k, Pa2, 0n, 0)
  +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
  +X = S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.bitsn(16n, nl))))
  +H = S5r.Hc(L)
  +F0 : List<&2, St.Fb> = Con{St.Fb{fin, St.BS{bs}}, fs}
  +M0 : Wm.Mp = Wm.MH{o, F0, Con{Pb, ps}}
  +c = S.blen(S.bbits(bs))
  +hB = OFB(z, k, Pa, C, buf, hC, hPE0)
  +hv1 = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, nl), Z2)))), S.app(X, Z2), hv0, AS4([fin, False{}, False{}], Pb, S.bitsn(16n, slen), S.bitsn(16n, nl), Z2))
  +eZ2 = S5r.ZVL(z, k, Pa2, 0n, 0)
  +hB2 = Equal.trans(Nat, Nat.add(o, Nat.add(S.blen(X), S.blen(Z2))), Nat.add(o, S.blen(S5r.zv(z, k, Pa, C, buf))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n), Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(S.blen(X), S.blen(Z2)), S.blen(S5r.zv(z, k, Pa, C, buf)), Equal.sym(Nat, S.blen(S5r.zv(z, k, Pa, C, buf)), Nat.add(S.blen(X), S.blen(Z2)), ZLA(z, k, Pa, C, buf, X, Pa2, 0n, 0, hv1))), hB)
  +hB3 = Equal.trans(Nat, Nat.add(o, Nat.add(S.blen(X), Ta.d8(Nat.sub(Ez, Pa2)))), Nat.add(o, Nat.add(S.blen(X), S.blen(Z2))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), 0n), Equal.cong(Nat, Nat, y => Nat.add(o, Nat.add(S.blen(X), y)), Ta.d8(Nat.sub(Ez, Pa2)), S.blen(Z2), Equal.sym(Nat, S.blen(Z2), Ta.d8(Nat.sub(Ez, Pa2)), eZ2)), hB2)
  +h8 = OF8(o, S.blen(X), Ez, Pa2, hP2, hB3)
  +eX = XL([fin, False{}, False{}], Pb, slen, nl)
  +h8b = Equal.trans(Nat, Nat.add(Nat.mul(4n, 8n), Nat.add(Nat.add(o, 3n), S.blen(Pb))), Nat.add(o, S.blen(X)), Ta.d8(Pa2),
    Equal.trans(Nat, Nat.add(32n, Nat.add(Nat.add(o, 3n), S.blen(Pb))), Nat.add(o, Nat.add(3n, Nat.add(S.blen(Pb), 32n))), Nat.add(o, S.blen(X)),
      Equal.trans(Nat, Nat.add(32n, Nat.add(Nat.add(o, 3n), S.blen(Pb))), Nat.add(Nat.add(Nat.add(o, 3n), S.blen(Pb)), 32n), Nat.add(o, Nat.add(3n, Nat.add(S.blen(Pb), 32n))), Arr.C4.Nat.add_comm(32n, Nat.add(Nat.add(o, 3n), S.blen(Pb))),
        Equal.trans(Nat, Nat.add(Nat.add(Nat.add(o, 3n), S.blen(Pb)), 32n), Nat.add(Nat.add(o, 3n), Nat.add(S.blen(Pb), 32n)), Nat.add(o, Nat.add(3n, Nat.add(S.blen(Pb), 32n))), Arr.C4.Nat.add_assoc(Nat.add(o, 3n), S.blen(Pb), 32n), Arr.C4.Nat.add_assoc(o, 3n, Nat.add(S.blen(Pb), 32n)))),
      Equal.cong(Nat, Nat, y => Nat.add(o, y), Nat.add(3n, Nat.add(S.blen(Pb), 32n)), S.blen(X), Equal.sym(Nat, S.blen(X), Nat.add(3n, Nat.add(S.blen(Pb), 32n)), eX))),
    h8)
  +hr8 = Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(o, 3n), S.blen(Pb))), Dc.r8(Nat.add(Nat.mul(4n, 8n), Nat.add(Nat.add(o, 3n), S.blen(Pb)))), 0n, Equal.sym(Nat, Dc.r8(Nat.add(Nat.mul(4n, 8n), Nat.add(Nat.add(o, 3n), S.blen(Pb)))), Dc.r8(Nat.add(Nat.add(o, 3n), S.blen(Pb))), Dc.r8.m8(4n, Nat.add(Nat.add(o, 3n), S.blen(Pb)))),
    Equal.trans(Nat, Dc.r8(Nat.add(Nat.mul(4n, 8n), Nat.add(Nat.add(o, 3n), S.blen(Pb)))), Dc.r8(Ta.d8(Pa2)), 0n, Equal.cong(Nat, Nat, y => Dc.r8(y), Nat.add(Nat.mul(4n, 8n), Nat.add(Nat.add(o, 3n), S.blen(Pb))), Ta.d8(Pa2), h8b), R8D8(Pa2)))
  +ePad = PADR(Nat.add(o, 3n), S.blen(Pb), hPb, hr8)
  +esl = Equal.trans(U32, U32.from_nat(St.lenb(bs)), U32.from_nat(U32.to_nat(slen)), slen, Equal.cong(Nat, U32, y => U32.from_nat(y), St.lenb(bs), U32.to_nat(slen), Equal.sym(Nat, U32.to_nat(slen), St.lenb(bs), hlen)), Nt.fn.tn(slen))
  +enl = Equal.trans(U32, U32.xor(U32.from_nat(St.lenb(bs)), 65535), U32.xor(slen, 65535), nl, Equal.cong(U32, U32, y => U32.xor(y, 65535), U32.from_nat(St.lenb(bs)), slen, esl), Equal.sym(U32, nl, U32.xor(slen, 65535), hN))
  +eXp = Equal.trans(Nat, S.blen(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)))))), Nat.add(3n, Nat.add(S.blen(S.zeros(St.pad(Nat.add(o, 3n)))), 32n)), S.blen(X), XL([fin, False{}, False{}], S.zeros(St.pad(Nat.add(o, 3n))), U32.from_nat(St.lenb(bs)), U32.xor(U32.from_nat(St.lenb(bs)), 65535)),
    Equal.trans(Nat, Nat.add(3n, Nat.add(S.blen(S.zeros(St.pad(Nat.add(o, 3n)))), 32n)), Nat.add(3n, Nat.add(S.blen(Pb), 32n)), S.blen(X),
      Equal.cong(Nat, Nat, y => Nat.add(3n, Nat.add(y, 32n)), S.blen(S.zeros(St.pad(Nat.add(o, 3n)))), S.blen(Pb), Equal.trans(Nat, S.blen(S.zeros(St.pad(Nat.add(o, 3n)))), St.pad(Nat.add(o, 3n)), S.blen(Pb), RB.zeros.len(St.pad(Nat.add(o, 3n))), ePad)),
      Equal.sym(Nat, S.blen(X), Nat.add(3n, Nat.add(S.blen(Pb), 32n)), eX)))
  +eB = Equal.trans(Nat, S.blen(St.encb(fin, o, St.BS{bs})), S.blen(S.app(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535))))), S.bbits(bs))), Nat.add(S.blen(X), c),
    Equal.cong(List<&2, Bool>, Nat, y => S.blen(y), St.encb(fin, o, St.BS{bs}), S.app(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535))))), S.bbits(bs)), AS4([fin, False{}, False{}], S.zeros(St.pad(Nat.add(o, 3n))), S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs))),
    Equal.trans(Nat, S.blen(S.app(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535))))), S.bbits(bs))), Nat.add(S.blen(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)))))), c), Nat.add(S.blen(X), c), RB.app.len(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535))))), S.bbits(bs)), Equal.cong(Nat, Nat, y => Nat.add(y, c), S.blen(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)))))), S.blen(X), eXp)))
  +eo = Equal.trans(Nat, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), Nat.add(o, Nat.add(S.blen(X), c)), o2, Equal.cong(Nat, Nat, y => Nat.add(o, y), S.blen(St.encb(fin, o, St.BS{bs})), Nat.add(S.blen(X), c), eB), OFE(o, S.blen(X), S.blen(Z2), Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), c, o2, hB2, hoA))
  +MSo : Wm.Mp = Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), fs, ps}
  +eM1 = Wm.MS.enc(fin, bs, o, fs, Con{Pb, ps})
  +eM2 = Equal.cong(Wm.Mp, List<&2, Bool>, y => S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(y))))), MSo, Wm.MS{bs, fin, o2, fs, ps}, Equal.cong(Nat, Wm.Mp, y => Wm.MS{bs, fin, y, fs, ps}, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), o2, eo))
  +eM3 = Equal.cong(U32, List<&2, Bool>, y => S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, y), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), U32.from_nat(St.lenb(bs)), slen, esl)
  +eM4 = Equal.cong(U32, List<&2, Bool>, y => S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, y), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), U32.xor(U32.from_nat(St.lenb(bs)), 65535), nl, enl)
  +eM = Equal.trans(List<&2, Bool>, Wm.menc(M0), S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(MSo))))), S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), eM1,
    Equal.trans(List<&2, Bool>, S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(MSo))))), S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), eM2,
      Equal.trans(List<&2, Bool>, S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), eM3,
        Equal.trans(List<&2, Bool>, S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, nl), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))), S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), eM4,
          AS4([fin, False{}, False{}], Pb, S.bitsn(16n, slen), S.bitsn(16n, nl), Wm.menc(Wm.MS{bs, fin, o2, fs, ps}))))))
  +hvF = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, C, buf), S.app(X, Z2), S.app(Wm.menc(M0), Ze), hv1,
    Equal.trans(List<&2, Bool>, S.app(X, Z2), S.app(X, S.app(Wm.menc(Wm.MS{bs, fin, o2, fs, ps}), Ze)), S.app(Wm.menc(M0), Ze), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(X, y), Z2, S.app(Wm.menc(Wm.MS{bs, fin, o2, fs, ps}), Ze), hvA),
      Equal.trans(List<&2, Bool>, S.app(X, S.app(Wm.menc(Wm.MS{bs, fin, o2, fs, ps}), Ze)), S.app(S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), Ze), S.app(Wm.menc(M0), Ze), AS2(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps}), Ze), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, Ze), S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), Wm.menc(M0), Equal.sym(List<&2, Bool>, Wm.menc(M0), S.app(X, Wm.menc(Wm.MS{bs, fin, o2, fs, ps})), eM)))))
  +R1 = Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.onto(bs, H), Q))
  +hbk = Arr.BP.and.l(Dc.bok(bs), R1, hwA)
  +hR1 = Arr.BP.and.r(Dc.bok(bs), R1, hwA)
  +hln = Equal.trans(Bool, Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)), Nat.is_eq(St.lenb(bs), St.lenb(bs)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_eq(y, St.lenb(bs)), S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs), Equal.trans(Nat, S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), S.val(S.bitsn(16n, slen)), St.lenb(bs), Equal.cong(U32, Nat, y => S.val(S.bitsn(16n, y)), U32.from_nat(St.lenb(bs)), slen, esl), Equal.trans(Nat, S.val(S.bitsn(16n, slen)), U32.to_nat(slen), St.lenb(bs), hval, hlen))),
    Pk.eq.refl(St.lenb(bs)))
  +hok = Arr.BP.and.mk(Dc.okc(St.BS{bs}, H, Q), True{}, Arr.BP.and.mk(Dc.bok(bs), Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)), hbk, hln), {==})
  +hwF = Arr.BP.and.mk(Dc.okb(St.BS{bs}, H, Q), R1, hok, hR1)
  +hpo = Equal.trans(Bool, Nat.is_eq(S.blen(Pb), St.pad(Nat.add(o, 3n))), Nat.is_eq(S.blen(Pb), S.blen(Pb)), True{}, Equal.cong(Nat, Bool, y => Nat.is_eq(S.blen(Pb), y), St.pad(Nat.add(o, 3n)), S.blen(Pb), ePad), Pk.eq.refl(S.blen(Pb)))
  +hpF = Arr.BP.and.mk(St.pok(St.BS{bs}, o, Pb), St.padsok(fs, ps, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs})))), hpo, Equal.trans(Bool, St.padsok(fs, ps, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs})))), St.padsok(fs, ps, o2), True{}, Equal.cong(Nat, Bool, y => St.padsok(fs, ps, y), Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), o2, eo), hpA))
  S5r.RT{inb, I, hI, re, hr, hwr, hdone, hPE, M0, hvF, hwF, hpF, hB, S5r.PH{False{}, o, F0, Con{Pb, ps}, {==}, {==}, {==}}}

# Exported: a stored block's header, LEN not 0: RT in its bytes after it
# gives RT at the header
def BSH(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +L: Nat, +fin: Bool, +slen: U32, +nl: U32, +Pb: List<&2, Bool>,
    +hval: {S.val(S.bitsn(16n, slen)) == U32.to_nat(slen) : Nat}, +hN: {nl == U32.xor(slen, 65535) : U32}, +hPb: {Nat.is_lt(S.blen(Pb), 8n) == True{} : Bool},
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, nl), S5r.zv(z, k, Pa2, 0n, 0))))) : List<&2, Bool>}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}, +hP2: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa2) == False{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, 0n, 0, L, S5r.DS{slen, fin}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          +DB : S5r.SD = S5r.DS{left, finb}
          +el = Equal.cong(S5r.SD, U32, x => sds(x), S5r.DS{slen, fin}, DB, he)
          +ef = Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DS{slen, fin}, DB, he)
          +Ma : Wm.Mp = Wm.MS{bs, fin, o, fs, ps}
          +hm2 = Equal.trans(Wm.Mp, m, Wm.MS{bs, finb, o, fs, ps}, Ma, hm, Equal.sym(Wm.Mp, Ma, Wm.MS{bs, finb, o, fs, ps}, MSE(bs, fin, finb, o, fs, ps, ef)))
          +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
          +hvA = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa2, 0n, 0), S.app(Wm.menc(m), Ze), S.app(Wm.menc(Ma), Ze), hv, Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, Ma, hm2))
          +hwA = Equal.trans(Bool, Wm.mwf(Ma, S5r.Hc(L), Q), Wm.mwf(m, S5r.Hc(L), Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, S5r.Hc(L), Q), Ma, m, Equal.sym(Wm.Mp, m, Ma, hm2)), hw)
          +hpA = Equal.trans(Bool, Ws.mpk(Ma), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), Ma, m, Equal.sym(Wm.Mp, m, Ma, hm2)), hpk)
          +hoA = Equal.trans(Nat, Nat.add(S5r.mof(Ma), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Ma)), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Ma, m, Equal.sym(Wm.Mp, m, Ma, hm2)),
            Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Ma)), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(x)), m, Ma, hm2)))
          +hlen = Equal.trans(Nat, U32.to_nat(slen), U32.to_nat(left), St.lenb(bs), Equal.cong(U32, Nat, x => U32.to_nat(x), slen, left, el), hb)
          BSH.u(z, k, zn, Q, Pa, C, buf, Pa2, L, fin, slen, nl, Pb, bs, o, fs, ps, inb, I, hI, re, hr, hwr, hdone, hPE, hvA, hwA, hpA, hoA, hlen, hval, hN, hPb, hv0, hC, hPE0, hP2)
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DS{slen, fin}, S5r.DH{last}, he, {==})
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DS{slen, fin}, S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DS{slen, fin}, S5r.DE{}, he, {==})

# Exported: a stored block's header, LEN 0: RT at the header after it
# gives RT at this one
def BSZ(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +Pa2: Nat, +L: Nat, +fin: Bool, +slen: U32, +nl: U32, +Pb: List<&2, Bool>, +hs0: {slen == 0 : U32},
    +hval: {S.val(S.bitsn(16n, slen)) == U32.to_nat(slen) : Nat}, +hN: {nl == U32.xor(slen, 65535) : U32}, +hPb: {Nat.is_lt(S.blen(Pb), 8n) == True{} : Bool},
    +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app([fin, False{}, False{}], S.app(Pb, S.app(S.bitsn(16n, slen), S.app(S.bitsn(16n, nl), S5r.zv(z, k, Pa2, 0n, 0))))) : List<&2, Bool>}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE0: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}, +hP2: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa2) == False{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, 0n, 0, L, S5r.DH{fin}>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          +Ma : Wm.Mp = Wm.MS{[], fin, o, fs, ps}
          +Mh : Wm.Mp = Wm.MH{o, fs, ps}
          +H = S5r.Hc(L)
          +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
          +ef = Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DH{fin}, S5r.DH{last}, he)
          +hvA = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa2, 0n, 0), S.app(Wm.menc(m), Ze), S.app(Wm.menc(Mh), Ze), hv, Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, Mh, hm))
          +hwg = Equal.trans(Bool, Wm.mwf(Mh, H, Q), Wm.mwf(m, H, Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, H, Q), Mh, m, Equal.sym(Wm.Mp, m, Mh, hm)), hw)
          +hbq = Equal.trans(Bool, Dc.beq(fin, Dc.isnilF(fs)), Dc.beq(fin, fin), True{}, Equal.cong(Bool, Bool, x => Dc.beq(fin, x), Dc.isnilF(fs), fin, Equal.trans(Bool, Dc.isnilF(fs), last, fin, hl, Equal.sym(Bool, fin, last, ef))), BEQ(fin))
          +hwA = Arr.BP.and.mk(True{}, Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, H, Q)), {==}, Arr.BP.and.mk(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, H, Q), hbq, hwg))
          +hpA = Equal.trans(Bool, Ws.mpk(Mh), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), Mh, m, Equal.sym(Wm.Mp, m, Mh, hm)), hpk)
          +hoA = Equal.trans(Nat, Nat.add(S5r.mof(Mh), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Mh)), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Mh, m, Equal.sym(Wm.Mp, m, Mh, hm)),
            Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Mh)), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(x)), m, Mh, hm)))
          +hlen = Equal.cong(U32, Nat, x => U32.to_nat(x), slen, 0, hs0)
          BSH.u(z, k, zn, Q, Pa, C, buf, Pa2, L, fin, slen, nl, Pb, [], o, fs, ps, inb, I, hI, re, hr, hwr, hdone, hPE, hvA, hwA, hpA, hoA, hlen, hval, hN, hPb, hv0, hC, hPE0, hP2)
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DH{fin}, S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}, he, {==})
        case S5r.PS{+left, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DH{fin}, S5r.DS{left, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, C, buf, L, S5r.DH{False{}}>, S5r.DH{fin}, S5r.DE{}, he, {==})

# a stored block's bytes cp (as many as the slice copied) in front of the
# view from Pa2: RT after them gives RT before them
def BC.u(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +Pa2: Nat, +L: Nat, +fin: Bool, +left: U32, +cp: List<&2, U32>, +bs: List<&2, U32>, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool},
    +hvA: {S5r.zv(z, k, Pa2, 0n, 0) == S.app(Wm.menc(Wm.MS{bs, fin, o, fs, ps}), S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>}, +hwA: {Wm.mwf(Wm.MS{bs, fin, o, fs, ps}, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L)))), Q) == True{} : Bool}, +hpA: {St.padsok(fs, ps, o) == True{} : Bool},
    +hoA: {Nat.add(o, S.blen(S5r.zv(z, k, Pa2, 0n, 0))) == Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S.bbits(bs))) : Nat},
    +hv0: {S5r.zv(z, k, Pa, 0n, 0) == S.app(S.bbits(cp), S5r.zv(z, k, Pa2, 0n, 0)) : List<&2, Bool>}, +hbk: {Dc.bok(cp) == True{} : Bool}, +hb0: {U32.to_nat(left) == St.lenb(Lk.lapp(cp, bs)) : Nat}, +hz0: {U32.is_eq(left, 0) == False{} : Bool})
    -> S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>:
  +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
  +Z2 = S5r.zv(z, k, Pa2, 0n, 0)
  +H = S5r.Hc(L)
  +M0 : Wm.Mp = Wm.MS{Lk.lapp(cp, bs), fin, o, fs, ps}
  +a = S.bbits(cp)
  +b = S.bbits(bs)
  +p = St.encp(fs, ps, o)
  +hvF = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, 0n, 0), S.app(a, Z2), S.app(S.app(S.bbits(Lk.lapp(cp, bs)), p), Ze), hv0,
    Equal.trans(List<&2, Bool>, S.app(a, Z2), S.app(a, S.app(S.app(b, p), Ze)), S.app(S.app(S.bbits(Lk.lapp(cp, bs)), p), Ze), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(a, y), Z2, S.app(S.app(b, p), Ze), hvA),
      Equal.trans(List<&2, Bool>, S.app(a, S.app(S.app(b, p), Ze)), S.app(S.app(S.app(a, b), p), Ze), S.app(S.app(S.bbits(Lk.lapp(cp, bs)), p), Ze), Equal.trans(List<&2, Bool>, S.app(a, S.app(S.app(b, p), Ze)), S.app(S.app(a, S.app(b, p)), Ze), S.app(S.app(S.app(a, b), p), Ze), Equal.sym(List<&2, Bool>, S.app(S.app(a, S.app(b, p)), Ze), S.app(a, S.app(S.app(b, p), Ze)), RB.app.assoc(a, S.app(b, p), Ze)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, Ze), S.app(a, S.app(b, p)), S.app(S.app(a, b), p), Equal.sym(List<&2, Bool>, S.app(S.app(a, b), p), S.app(a, S.app(b, p)), RB.app.assoc(a, b, p)))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(y, p), Ze), S.app(a, b), S.bbits(Lk.lapp(cp, bs)), Equal.sym(List<&2, Bool>, S.bbits(Lk.lapp(cp, bs)), S.app(a, b), BBA(cp, bs))))))
  +R1 = Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.onto(bs, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L))))), Q))
  +hbs = Arr.BP.and.l(Dc.bok(bs), R1, hwA)
  +hR1 = Arr.BP.and.r(Dc.bok(bs), R1, hwA)
  +eH = Equal.trans(Nat, Pk.lenn(St.onto(bs, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L)))))), Pk.lenn(St.onto(bs, St.onto(cp, H))), Pk.lenn(St.onto(Lk.lapp(cp, bs), H)), S5h.ONTOE(bs, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L)))), St.onto(cp, H), HcL(Pk.lenn(St.onto(cp, S5r.Hc(L))))),
    Equal.cong(List<&2, U32>, Nat, y => Pk.lenn(y), St.onto(bs, St.onto(cp, H)), St.onto(Lk.lapp(cp, bs), H), Equal.sym(List<&2, U32>, St.onto(Lk.lapp(cp, bs), H), St.onto(bs, St.onto(cp, H)), ONA(cp, bs, H))))
  +hR2 = Equal.trans(Bool, Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.onto(Lk.lapp(cp, bs), H), Q)), R1, True{},
    Equal.cong(Bool, Bool, y => Bool.and(Dc.beq(fin, Dc.isnilF(fs)), y), Dc.wfg(fs, St.onto(Lk.lapp(cp, bs), H), Q), Dc.wfg(fs, St.onto(bs, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L))))), Q), Equal.sym(Bool, Dc.wfg(fs, St.onto(bs, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L))))), Q), Dc.wfg(fs, St.onto(Lk.lapp(cp, bs), H), Q), S5h.WFGE(fs, St.onto(bs, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L))))), St.onto(Lk.lapp(cp, bs), H), Q, eH))), hR1)
  +hwF = Arr.BP.and.mk(Dc.bok(Lk.lapp(cp, bs)), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.onto(Lk.lapp(cp, bs), H), Q)), BOKA(cp, bs, hbk, hbs), hR2)
  +eL = Equal.trans(Nat, Nat.add(S.blen(a), S.blen(b)), S.blen(S.app(a, b)), S.blen(S.bbits(Lk.lapp(cp, bs))), Equal.sym(Nat, S.blen(S.app(a, b)), Nat.add(S.blen(a), S.blen(b)), RB.app.len(a, b)),
    Equal.cong(List<&2, Bool>, Nat, y => S.blen(y), S.app(a, b), S.bbits(Lk.lapp(cp, bs)), Equal.sym(List<&2, Bool>, S.bbits(Lk.lapp(cp, bs)), S.app(a, b), BBA(cp, bs))))
  +hoF = Equal.trans(Nat, Nat.add(o, S.blen(S5r.zv(z, k, Pa, 0n, 0))), Nat.add(o, Nat.add(S.blen(a), S.blen(Z2))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S.bbits(Lk.lapp(cp, bs)))),
    Equal.cong(Nat, Nat, y => Nat.add(o, y), S.blen(S5r.zv(z, k, Pa, 0n, 0)), Nat.add(S.blen(a), S.blen(Z2)), ZLA(z, k, Pa, 0n, 0, a, Pa2, 0n, 0, hv0)),
    Equal.trans(Nat, Nat.add(o, Nat.add(S.blen(a), S.blen(Z2))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), Nat.add(S.blen(a), S.blen(b))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(S.bbits(Lk.lapp(cp, bs)))), ARI(o, S.blen(a), S.blen(Z2), Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S.blen(b), hoA),
      Equal.cong(Nat, Nat, y => Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), y), Nat.add(S.blen(a), S.blen(b)), S.blen(S.bbits(Lk.lapp(cp, bs))), eL)))
  S5r.RT{inb, I, hI, re, hr, hwr, hdone, hPE, M0, hvF, hwF, hpA, hoF, S5r.PS{left, Lk.lapp(cp, bs), fin, o, fs, ps, hb0, hz0, {==}, {==}}}

# Exported: a stored block's bytes cp, more of them left after: RT after
# gives RT before (left = |cp| + left2)
def BC(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +Pa2: Nat, +L: Nat, +fin: Bool, +left: U32, +left2: U32, +cp: List<&2, U32>,
    +hv0: {S5r.zv(z, k, Pa, 0n, 0) == S.app(S.bbits(cp), S5r.zv(z, k, Pa2, 0n, 0)) : List<&2, Bool>}, +hbk: {Dc.bok(cp) == True{} : Bool}, +hlc: {U32.to_nat(left) == Nat.add(St.lenb(cp), U32.to_nat(left2)) : Nat}, +hz0: {U32.is_eq(left, 0) == False{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, 0n, 0, Pk.lenn(St.onto(cp, S5r.Hc(L))), S5r.DS{left2, fin}>) -> S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PS{+leftb, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          +DB : S5r.SD = S5r.DS{leftb, finb}
          +el = Equal.cong(S5r.SD, U32, x => sds(x), S5r.DS{left2, fin}, DB, he)
          +ef = Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DS{left2, fin}, DB, he)
          +Ma : Wm.Mp = Wm.MS{bs, fin, o, fs, ps}
          +hm2 = Equal.trans(Wm.Mp, m, Wm.MS{bs, finb, o, fs, ps}, Ma, hm, Equal.sym(Wm.Mp, Ma, Wm.MS{bs, finb, o, fs, ps}, MSE(bs, fin, finb, o, fs, ps, ef)))
          +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
          +hvA = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa2, 0n, 0), S.app(Wm.menc(m), Ze), S.app(Wm.menc(Ma), Ze), hv, Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, Ma, hm2))
          +hwA = Equal.trans(Bool, Wm.mwf(Ma, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L)))), Q), Wm.mwf(m, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L)))), Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L)))), Q), Ma, m, Equal.sym(Wm.Mp, m, Ma, hm2)), hw)
          +hpA = Equal.trans(Bool, Ws.mpk(Ma), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), Ma, m, Equal.sym(Wm.Mp, m, Ma, hm2)), hpk)
          +hoA = Equal.trans(Nat, Nat.add(S5r.mof(Ma), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Ma)), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Ma, m, Equal.sym(Wm.Mp, m, Ma, hm2)),
            Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Ma)), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(x)), m, Ma, hm2)))
          +hb0 = Equal.trans(Nat, U32.to_nat(left), Nat.add(St.lenb(cp), U32.to_nat(left2)), St.lenb(Lk.lapp(cp, bs)), hlc,
            Equal.trans(Nat, Nat.add(St.lenb(cp), U32.to_nat(left2)), Nat.add(St.lenb(cp), St.lenb(bs)), St.lenb(Lk.lapp(cp, bs)), Equal.cong(Nat, Nat, y => Nat.add(St.lenb(cp), y), U32.to_nat(left2), St.lenb(bs), Equal.trans(Nat, U32.to_nat(left2), U32.to_nat(leftb), St.lenb(bs), Equal.cong(U32, Nat, x => U32.to_nat(x), left2, leftb, el), hb)),
              Equal.sym(Nat, St.lenb(Lk.lapp(cp, bs)), Nat.add(St.lenb(cp), St.lenb(bs)), LBA(cp, bs))))
          BC.u(z, k, zn, Q, Pa, Pa2, L, fin, left, cp, bs, o, fs, ps, inb, I, hI, re, hr, hwr, hdone, hPE, hvA, hwA, hpA, hoA, hv0, hbk, hb0, hz0)
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>, S5r.DS{left2, fin}, S5r.DH{last}, he, {==})
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>, S5r.DS{left2, fin}, S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>, S5r.DS{left2, fin}, S5r.DE{}, he, {==})

# Exported: a stored block's last bytes cp (left = |cp|): RT at the header
# after gives RT before them
def BCZ(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +Pa2: Nat, +L: Nat, +fin: Bool, +left: U32, +cp: List<&2, U32>,
    +hv0: {S5r.zv(z, k, Pa, 0n, 0) == S.app(S.bbits(cp), S5r.zv(z, k, Pa2, 0n, 0)) : List<&2, Bool>}, +hbk: {Dc.bok(cp) == True{} : Bool}, +hlc: {U32.to_nat(left) == St.lenb(cp) : Nat}, +hz0: {U32.is_eq(left, 0) == False{} : Bool},
    t: S5r.RT<z, k, zn, Q, Pa2, 0n, 0, Pk.lenn(St.onto(cp, S5r.Hc(L))), S5r.DH{fin}>) -> S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>:
  match t:
    case S5r.RT{+inb, +I, +hI, +re, +hr, +hwr, +hdone, +hPE, +m, +hv, +hw, +hpk, +ho, sh}:
      match sh:
        case S5r.PH{+last, +o, +fs, +ps, +hl, +he, +hm}:
          +Mh : Wm.Mp = Wm.MH{o, fs, ps}
          +H2 = S5r.Hc(Pk.lenn(St.onto(cp, S5r.Hc(L))))
          +Ze = S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))
          +ef = Equal.cong(S5r.SD, Bool, x => sdf(x), S5r.DH{fin}, S5r.DH{last}, he)
          +hvA = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa2, 0n, 0), S.app(Wm.menc(m), Ze), S.app(Wm.menc(Mh), Ze), hv, Equal.cong(Wm.Mp, List<&2, Bool>, x => S.app(Wm.menc(x), Ze), m, Mh, hm))
          +hwg = Equal.trans(Bool, Wm.mwf(Mh, H2, Q), Wm.mwf(m, H2, Q), True{}, Equal.cong(Wm.Mp, Bool, x => Wm.mwf(x, H2, Q), Mh, m, Equal.sym(Wm.Mp, m, Mh, hm)), hw)
          +hbq = Equal.trans(Bool, Dc.beq(fin, Dc.isnilF(fs)), Dc.beq(fin, fin), True{}, Equal.cong(Bool, Bool, x => Dc.beq(fin, x), Dc.isnilF(fs), fin, Equal.trans(Bool, Dc.isnilF(fs), last, fin, hl, Equal.sym(Bool, fin, last, ef))), BEQ(fin))
          +hwA = Arr.BP.and.mk(True{}, Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, H2, Q)), {==}, Arr.BP.and.mk(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, H2, Q), hbq, hwg))
          +hpA = Equal.trans(Bool, Ws.mpk(Mh), Ws.mpk(m), True{}, Equal.cong(Wm.Mp, Bool, x => Ws.mpk(x), Mh, m, Equal.sym(Wm.Mp, m, Mh, hm)), hpk)
          +hoA = Equal.trans(Nat, Nat.add(S5r.mof(Mh), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Mh)), Equal.cong(Wm.Mp, Nat, x => Nat.add(S5r.mof(x), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Mh, m, Equal.sym(Wm.Mp, m, Mh, hm)),
            Equal.trans(Nat, Nat.add(S5r.mof(m), S.blen(S5r.zv(z, k, Pa2, 0n, 0))), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(m)), Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(Mh)), ho, Equal.cong(Wm.Mp, Nat, x => Nat.add(Ta.d8(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)), S5r.mcur(x)), m, Mh, hm)))
          +hb0 = Equal.trans(Nat, U32.to_nat(left), St.lenb(cp), St.lenb(Lk.lapp(cp, [])), hlc, Equal.cong(List<&2, U32>, Nat, y => St.lenb(y), cp, Lk.lapp(cp, []), Equal.sym(List<&2, U32>, Lk.lapp(cp, []), cp, Lk.lapp.nil(cp))))
          +hv0b = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Pa, 0n, 0), S.app(S.bbits(cp), S5r.zv(z, k, Pa2, 0n, 0)), S.app(S.bbits(cp), S5r.zv(z, k, Pa2, 0n, 0)), hv0, {==})
          BC.u(z, k, zn, Q, Pa, Pa2, L, fin, left, cp, [], o, fs, ps, inb, I, hI, re, hr, hwr, hdone, hPE, hvA, hwA, hpA, hoA, hv0b, hbk, hb0, hz0)
        case S5r.PU{+dl1b, +Lt1b, +l1b, +nU1b, +dl2b, +Lt2b, +l2b, +nU2b, +ts, +finb, +o, +fs, +ps, +hx, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>, S5r.DH{fin}, S5r.DU{dl1b, Lt1b, l1b, nU1b, dl2b, Lt2b, l2b, nU2b, finb}, he, {==})
        case S5r.PS{+leftb, +bs, +finb, +o, +fs, +ps, +hb, +hz, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>, S5r.DH{fin}, S5r.DS{leftb, finb}, he, {==})
        case S5r.PE{+o, +ps, +he, +hm}:
          NSD(S5r.RT<z, k, zn, Q, Pa, 0n, 0, L, S5r.DS{left, fin}>, S5r.DH{fin}, S5r.DE{}, he, {==})
