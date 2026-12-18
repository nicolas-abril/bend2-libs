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
