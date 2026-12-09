# A Huffman slice's budgets and splits, for the windowed inflater
# (window.bend's sl_huf runs k symbols when the input window holds 6k + 16
# bytes past the reader and the output window 258k bytes of room):
# - enctl.le: k tokens' bits are at most 48k (code lengths at most 15,
#   extra bits at most 5 and 13);
# - tsem.le: k tokens add at most 258k bytes to the history (tlen.le, a
#   check of the 29 length codes' base + 2^extra);
# - ttk/tdp split a block's tokens at any k: its bits (encts.sp), history
#   (tsem.sp), reader (tsr.sp) and position (tsa.sp) are the first k
#   tokens' (wcodes' enctl, tsrl), then the rest's; tsw.tk / tsw.dp split
#   the tokens' validity the same way.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hdec.bend as W
import ./hcnt.bend as K
import ./hblock.bend as Hb
import ./enhist.bend as Eh
import ./wcodes.bend as Wc
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Code lengths
# ------------

def le.lt0(p: Nat) -> {Nat.is_le(1n+p, 0n) == Nat.is_lt(1n+p, 1n) : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      {==}

def le.lt1(a: Nat, b: Nat) -> {Nat.is_le(a, b) == Nat.is_lt(a, 1n+b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      le.lt0(p)
    case 1n+(+p) 1n+(+q):
      le.lt1(p, q)

# every code length is at most 15
def le15.lt(xs: List<&2, Nat>, +h: {S.all_le15(xs) == True{} : Bool}, n: Nat) -> {Nat.is_lt(S.nth(xs, n), 16n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match n:
        case 0n:
          Equal.trans(Bool, Nat.is_lt(x, 16n), Nat.is_le(x, 15n), True{}, Equal.sym(Bool, Nat.is_le(x, 15n), Nat.is_lt(x, 16n), le.lt1(x, 15n)), Arr.BP.and.l(Nat.is_le(x, 15n), S.all_le15(t), h))
        case 1n+(+p):
          le15.lt(t, Arr.BP.and.r(Nat.is_le(x, 15n), S.all_le15(t), h), p)

# a valid table's lengths are at most 15
def tbv.l15(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +h: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}) -> {S.all_le15(l) == True{} : Bool}:
  +a1 = Nat.is_lt(dl, 32n)
  +a2 = Arr.AR.perf(dl, Lt)
  +a3 = K.mirr(dl, Lt, l, 0n)
  +a4 = Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl))
  +a5 = Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))
  +a6 = Nat.is_eq(U32.to_nat(nU), S.lenl(l))
  +hv = S.hvalid(l, Q)
  +r1 = Arr.BP.and.r(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, hv))))), h)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, hv)))), r1)
  +r3 = Arr.BP.and.r(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, hv))), r2)
  +r4 = Arr.BP.and.r(a4, Bool.and(a5, Bool.and(a6, hv)), r3)
  +r5 = Arr.BP.and.r(a5, Bool.and(a6, hv), r4)
  +r6 = Arr.BP.and.r(a6, hv, r5)
  Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), Q), r6)

# Bits per token
# --------------

def app.le(+a: List<&2, Bool>, +b: List<&2, Bool>, +A: Nat, +B: Nat, +ha: {Nat.is_lt(S.blen(a), 1n+A) == True{} : Bool}, +hb: {Nat.is_lt(S.blen(b), 1n+B) == True{} : Bool}) -> {Nat.is_lt(S.blen(S.app(a, b)), 1n+Nat.add(A, B)) == True{} : Bool}:
  Nt.le.rw(S.blen(S.app(a, b)), Nat.add(S.blen(a), S.blen(b)), Nat.add(A, B), RB.app.len(a, b), Nt.add.le(S.blen(a), S.blen(b), A, B, ha, hb))

def hb.le(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +s: Nat) -> {Nat.is_lt(S.blen(S.hbits(l, s)), 16n) == True{} : Bool}:
  Nt.le.rw(S.blen(S.hbits(l, s)), S.nth(l, s), 15n, W.blen.msb(S.nth(l, s), S.hcode(l, s)), le15.lt(l, hl, s))

def tl.le(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: {S.all_le15(l1) == True{} : Bool}, +b: U32) -> {Nat.is_lt(S.blen(St.enct(l1, l2, St.TL{b})), 49n) == True{} : Bool}:
  Nt.le.lt(S.blen(S.hbits(l1, U32.to_nat(b))), 15n, 49n, hb.le(l1, h1, U32.to_nat(b)), {==})

def tc.le(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: {S.all_le15(l1) == True{} : Bool}, +h2: {S.all_le15(l2) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +hlc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Nat.is_lt(S.blen(St.enct(l1, l2, St.TC{lc, lx, dc, dx})), 49n) == True{} : Bool}:
  +LE = U32.to_nat(D.len_extra(lc))
  +DE = U32.to_nat(D.dist_extra(dc))
  +x1 = hb.le(l1, h1, Nat.add(257n, U32.to_nat(lc)))
  +x2 = Nt.le.rw(S.blen(S.bitsn(LE, lx)), LE, 5n, RB.bits.len(LE, lx), Arr.BP.and.l(Nat.is_lt(LE, 6n), Nat.is_lt(0n, U32.to_nat(D.len_base(lc))), Hb.lcok(lc, hlc)))
  +x3 = hb.le(l2, h2, U32.to_nat(dc))
  +x4 = Nt.le.rw(S.blen(S.bitsn(DE, dx)), DE, 13n, RB.bits.len(DE, dx), Hb.dcok(dc, hdc))
  app.le(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(LE, lx), S.app(S.hbits(l2, U32.to_nat(dc)), S.bitsn(DE, dx))), 15n, 33n, x1,
    app.le(S.bitsn(LE, lx), S.app(S.hbits(l2, U32.to_nat(dc)), S.bitsn(DE, dx)), 5n, 28n, x2,
      app.le(S.hbits(l2, U32.to_nat(dc)), S.bitsn(DE, dx), 15n, 13n, x3, x4)))

# a copy token's conjuncts
def tkC.lc(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}:
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +a7 = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  Arr.BP.and.l(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7))))), hk)

def tkC.dc(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}:
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +a7 = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +r1 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7))))), hk)
  Arr.BP.and.l(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7)))), r1)

def tkC.lx(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}:
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +a7 = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +r1 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7))))), hk)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7)))), r1)
  Arr.BP.and.l(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7))), r2)

# Exported: k tokens' bits are at most 48k
def enctl.le(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: {S.all_le15(l1) == True{} : Bool}, +h2: {S.all_le15(l2) == True{} : Bool}, +h: List<&2, U32>, +hw: {Wc.tswl(ts, l1, l2, h) == True{} : Bool}) -> {Nat.is_lt(S.blen(Wc.enctl(l1, l2, ts)), 1n+Nat.mul(Hb.lent(ts), 48n)) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          app.le(St.enct(l1, l2, St.TL{b}), Wc.enctl(l1, l2, q), 48n, Nat.mul(Hb.lent(q), 48n), tl.le(l1, l2, h1, b),
            enctl.le(q, l1, l2, h1, h2, Con{b, h}, Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h}), hw)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), hw)
          app.le(St.enct(l1, l2, St.TC{lc, lx, dc, dx}), Wc.enctl(l1, l2, q), 48n, Nat.mul(Hb.lent(q), 48n), tc.le(l1, l2, h1, h2, lc, lx, dc, dx, tkC.lc(l1, l2, lc, lx, dc, dx, h, hk), tkC.dc(l1, l2, lc, lx, dc, dx, h, hk)),
            enctl.le(q, l1, l2, h1, h2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h), hr))

# Bytes per token
# ---------------

# length code k's base plus 2^extra is at most 259
def lk(+k: Nat) -> Bool:
  Nat.is_lt(Nat.add(U32.to_nat(D.len_base(U32.from_nat(k))), S.p2(U32.to_nat(D.len_extra(U32.from_nat(k))))), 260n)

def lall(n: Nat, +k: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(lk(k), lall(p, 1n+k))

def lall.at(n: Nat, +k: Nat, +h: {lall(n, k) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, n) == True{} : Bool}) -> {lk(Nat.add(m, k)) == True{} : Bool}:
  match n m:
    case 0n m:
      Nt.nolt0({lk(Nat.add(m, k)) == True{} : Bool}, m, hm)
    case 1n+(+p) 0n:
      Arr.BP.and.l(lk(k), lall(p, 1n+k), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, lk(1n+Nat.add(q, k)), lk(Nat.add(q, 1n+k)), True{}, Equal.cong(Nat, Bool, z => lk(z), 1n+Nat.add(q, k), Nat.add(q, 1n+k), Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), Arr.C4.Nat.add_succ(q, k))),
        lall.at(p, 1n+k, Arr.BP.and.r(lk(k), lall(p, 1n+k), h), q, hm))

def lchk() -> {lall(29n, 0n) == True{} : Bool}:
  {==}

def lkd(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(D.len_base(lc)), S.p2(U32.to_nat(D.len_extra(lc)))), 260n) == True{} : Bool}:
  +k = U32.to_nat(lc)
  +w = Equal.trans(Bool, lk(k), lk(Nat.add(k, 0n)), True{}, Equal.cong(Nat, Bool, z => lk(z), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k))),
    lall.at(29n, 0n, lchk(), k, h))
  Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(D.len_base(lc)), S.p2(U32.to_nat(D.len_extra(lc)))), 260n), lk(k), True{},
    Equal.cong(U32, Bool, u => Nat.is_lt(Nat.add(U32.to_nat(D.len_base(u)), S.p2(U32.to_nat(D.len_extra(u)))), 260n), lc, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), lc, Nt.fn.tn(lc))),
    w)

# Exported: a copy is at most 258 bytes long
def tlen.le(+lc: U32, +lx: U32, +hlc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}) -> {Nat.is_lt(St.tlen(lc, lx), 259n) == True{} : Bool}:
  +B = U32.to_nat(D.len_base(lc))
  +X = U32.to_nat(lx)
  +PE = S.p2(U32.to_nat(D.len_extra(lc)))
  +a = Nt.add.le.r(B, 1n+X, PE, hx)
  +b = Nt.le.lt(Nat.add(B, 1n+X), Nat.add(B, PE), 260n, a, lkd(lc, hlc))
  Nt.lt.rw(1n+Nat.add(B, X), Nat.add(B, 1n+X), 260n, Equal.sym(Nat, Nat.add(B, 1n+X), 1n+Nat.add(B, X), Arr.C4.Nat.add_succ(B, X)), b)

# Exported: k tokens add at most 258k bytes to the history
def tsem.le(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Wc.tswl(ts, l1, l2, h) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.tsem(ts, h)), 1n+Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(h))) == True{} : Bool}:
  match ts:
    case Nil{}:
      Nt.le.refl(Pk.lenn(h))
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +M = Nat.mul(Hb.lent(q), 258n)
          +H = Pk.lenn(h)
          +ih = tsem.le(q, l1, l2, Con{b, h}, Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, h}), hw))
          +s1 = Nt.le.rw(Nat.add(M, 1n+H), 1n+Nat.add(M, H), Nat.add(Nat.add(258n, M), H), Arr.C4.Nat.add_succ(M, H),
            Nt.le.rwb(1n+Nat.add(M, H), Nat.add(258n, Nat.add(M, H)), Nat.add(Nat.add(258n, M), H), Equal.sym(Nat, Nat.add(Nat.add(258n, M), H), Nat.add(258n, Nat.add(M, H)), Arr.C4.Nat.add_assoc(258n, M, H)),
              Nt.add.le.l(1n, 258n, Nat.add(M, H), {==})))
          Nt.le.trans(Pk.lenn(St.tsem(q, Con{b, h})), Nat.add(M, 1n+H), Nat.add(Nat.add(258n, M), H), ih, s1)
        case St.TC{+lc, +lx, +dc, +dx}:
          +T = St.tlen(lc, lx)
          +Dd = St.tdist(dc, dx)
          +M = Nat.mul(Hb.lent(q), 258n)
          +H = Pk.lenn(h)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(T, Dd, h)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(q, l1, l2, St.rep(T, Dd, h)), hw)
          +ih = tsem.le(q, l1, l2, St.rep(T, Dd, h), hr)
          +ih2 = Nt.le.rwb(Pk.lenn(St.tsem(q, St.rep(T, Dd, h))), Nat.add(M, Pk.lenn(St.rep(T, Dd, h))), Nat.add(M, Nat.add(T, H)), Equal.cong(Nat, Nat, z => Nat.add(M, z), Pk.lenn(St.rep(T, Dd, h)), Nat.add(T, H), Hb.rep.len(T, Dd, h)), ih)
          +tl = tlen.le(lc, lx, tkC.lc(l1, l2, lc, lx, dc, dx, h, hk), tkC.lx(l1, l2, lc, lx, dc, dx, h, hk))
          +s1 = Nt.add.le.r(M, Nat.add(T, H), Nat.add(258n, H), Nt.add.le.l(T, 258n, H, tl))
          +e2 = Equal.trans(Nat, Nat.add(M, Nat.add(258n, H)), Nat.add(Nat.add(M, 258n), H), Nat.add(Nat.add(258n, M), H), Equal.sym(Nat, Nat.add(Nat.add(M, 258n), H), Nat.add(M, Nat.add(258n, H)), Arr.C4.Nat.add_assoc(M, 258n, H)),
            Equal.cong(Nat, Nat, z => Nat.add(z, H), Nat.add(M, 258n), Nat.add(258n, M), Arr.C4.Nat.add_comm(M, 258n)))
          Nt.le.rwb(Pk.lenn(St.tsem(q, St.rep(T, Dd, h))), Nat.add(M, Nat.add(258n, H)), Nat.add(Nat.add(258n, M), H), e2,
            Nt.le.trans(Pk.lenn(St.tsem(q, St.rep(T, Dd, h))), Nat.add(M, Nat.add(T, H)), Nat.add(M, Nat.add(258n, H)), ih2, s1))

# Splits
# ------

# the first n tokens, and the rest
def ttk(n: Nat, +ts: List<&2, St.Tk>) -> List<&2, St.Tk>:
  match n ts:
    case 0n ts:
      []
    case 1n+(+p) Nil{}:
      []
    case 1n+(+p) Con{+t, +q}:
      Con{t, ttk(p, q)}

def tdp(n: Nat, +ts: List<&2, St.Tk>) -> List<&2, St.Tk>:
  match n ts:
    case 0n ts:
      ts
    case 1n+(+p) Nil{}:
      []
    case 1n+(+p) Con{+t, +q}:
      tdp(p, q)

def ttk.len(n: Nat, +ts: List<&2, St.Tk>, +h: {Nat.is_lt(Hb.lent(ts), n) == False{} : Bool}) -> {Hb.lent(ttk(n, ts)) == n : Nat}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      Nt.clash.ft({0n == 1n+p : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+p) Con{+t, +q}:
      Equal.cong(Nat, Nat, z => 1n+z, Hb.lent(ttk(p, q)), p, ttk.len(p, q, h))

# Exported: the bits split
def encts.sp(n: Nat, +ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>) -> {St.encts(l1, l2, ts) == S.app(Wc.enctl(l1, l2, ttk(n, ts)), St.encts(l1, l2, tdp(n, ts))) : List<&2, Bool>}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      Equal.trans(List<&2, Bool>, S.app(St.enct(l1, l2, t), St.encts(l1, l2, q)), S.app(St.enct(l1, l2, t), S.app(Wc.enctl(l1, l2, ttk(p, q)), St.encts(l1, l2, tdp(p, q)))), S.app(S.app(St.enct(l1, l2, t), Wc.enctl(l1, l2, ttk(p, q))), St.encts(l1, l2, tdp(p, q))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(St.enct(l1, l2, t), z), St.encts(l1, l2, q), S.app(Wc.enctl(l1, l2, ttk(p, q)), St.encts(l1, l2, tdp(p, q))), encts.sp(p, q, l1, l2)),
        Equal.sym(List<&2, Bool>, S.app(S.app(St.enct(l1, l2, t), Wc.enctl(l1, l2, ttk(p, q))), St.encts(l1, l2, tdp(p, q))), S.app(St.enct(l1, l2, t), S.app(Wc.enctl(l1, l2, ttk(p, q)), St.encts(l1, l2, tdp(p, q)))), RB.app.assoc(St.enct(l1, l2, t), Wc.enctl(l1, l2, ttk(p, q)), St.encts(l1, l2, tdp(p, q)))))

# Exported: the history splits
def tsem.sp(n: Nat, +ts: List<&2, St.Tk>, +h: List<&2, U32>) -> {St.tsem(ts, h) == St.tsem(tdp(n, ts), St.tsem(ttk(n, ts), h)) : List<&2, U32>}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsem.sp(p, q, Con{b, h})
        case St.TC{+lc, +lx, +dc, +dx}:
          tsem.sp(p, q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h))

# Exported: the reader splits
def tsr.sp(n: Nat, +ts: List<&2, St.Tk>, +rs: List<&2, U32>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +r: Hb.RS) -> {Hb.tsr(ts, rs, l1, l2, r) == Hb.tsr(tdp(n, ts), rs, l1, l2, Wc.tsrl(ttk(n, ts), rs, l1, l2, r)) : Hb.RS}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsr.sp(p, q, rs, l1, l2, Hb.rk(rs, 15n, S.nth(l1, U32.to_nat(b)), r))
        case St.TC{+lc, +lx, +dc, +dx}:
          tsr.sp(p, q, rs, l1, l2, Hb.rk(rs, U32.to_nat(D.dist_extra(dc)), U32.to_nat(D.dist_extra(dc)), Hb.rk(rs, 15n, S.nth(l2, U32.to_nat(dc)), Hb.rk(rs, U32.to_nat(D.len_extra(lc)), U32.to_nat(D.len_extra(lc)), Hb.rk(rs, 15n, S.nth(l1, Nat.add(257n, U32.to_nat(lc))), r)))))

# Exported: the output position splits
def tsa.sp(n: Nat, +ts: List<&2, St.Tk>, +at: U32) -> {Hb.tsa(ts, at) == Hb.tsa(tdp(n, ts), Hb.tsa(ttk(n, ts), at)) : U32}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsa.sp(p, q, (at + 1 : U32))
        case St.TC{+lc, +lx, +dc, +dx}:
          tsa.sp(p, q, (at + (D.len_base(lc) + lx : U32) : U32))

# Exported: the first n tokens are valid without the end of block
def tsw.tk(n: Nat, +ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Wc.tswl(ttk(n, ts), l1, l2, h) == True{} : Bool}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Eh.and.tt(Hb.tkL(l1, b), Wc.tswl(ttk(p, q), l1, l2, Con{b, h}), Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw),
            tsw.tk(p, q, l1, l2, Con{b, h}, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +H2 = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)
          Eh.and.tt(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wc.tswl(ttk(p, q), l1, l2, H2), Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, H2), hw),
            tsw.tk(p, q, l1, l2, H2, Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, H2), hw)))

# Exported: the rest is valid over the history after the first n
def tsw.dp(n: Nat, +ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Hb.tsw(tdp(n, ts), l1, l2, St.tsem(ttk(n, ts), h)) == True{} : Bool}:
  match n ts:
    case 0n ts:
      hw
    case 1n+(+p) Nil{}:
      hw
    case 1n+(+p) Con{+t, +q}:
      match t:
        case St.TL{+b}:
          tsw.dp(p, q, l1, l2, Con{b, h}, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw))
        case St.TC{+lc, +lx, +dc, +dx}:
          +H2 = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)
          tsw.dp(p, q, l1, l2, H2, Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, H2), hw))
