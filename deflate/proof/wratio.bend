# The output's size against the input's, for the drive's fuel (wtop2's
# CORE): a Huffman block's tokens are a bit or more each (their codes are
# live) and add at most 258 bytes each (wbud's tsem.le); a stored block's
# bytes are 8 bits each. So a stream adds at most 258 bytes per bit (SEM),
# and out is at most 2064 bytes per input byte, below Q = 2^15 (RAT).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../SPEC.bend as Sp
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./decoder.bend as Dc
import ./hdyn.bend as Hy
import ./wcodes.bend as Wk
import ./wbud.bend as Wb
import ./cost1.bend as Co
import ./topa.bend as Ta
import ./cs1.bend as C1
import ./wacc.bend as Wc
import ./wfill.bend as Wf
import ./wlim.bend as Wl
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Nats
# ----

def MQ(n: Nat) -> {Nat.mul(n, 258n) == Wc.qm(258n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, v => Nat.add(258n, v), Nat.mul(p, 258n), Wc.qm(258n, p), MQ(p))

# x <= 258 x
def QX(x: Nat) -> {Nat.is_lt(x, 1n+Wc.qm(258n, x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(p, Wc.qm(258n, p), Nat.add(257n, Wc.qm(258n, p)), QX(p), Nt.le.addl(257n, Wc.qm(258n, p)))

# x <= 2 x
def DB(x: Nat) -> {Nat.is_lt(x, 1n+Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.lt.succ(p, 1n+Nat.double(p), DB(p))

def D8(+x: Nat) -> {Nat.is_lt(x, 1n+Ta.d8(x)) == True{} : Bool}:
  Nt.le.trans(x, Nat.double(x), Ta.d8(x), DB(x), Nt.le.trans(Nat.double(x), Nat.double(Nat.double(x)), Ta.d8(x), DB(Nat.double(x)), DB(Nat.double(Nat.double(x)))))

# 258 per bit is 2064 per byte
def Q8(x: Nat) -> {Wc.qm(258n, Ta.d8(x)) == Wc.qm(2064n, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, v => Nat.add(2064n, v), Wc.qm(258n, Ta.d8(p)), Wc.qm(2064n, p), Q8(p))

# a larger factor
def QK(+K: Nat, +Q: Nat, +hKQ: {Nat.is_lt(K, 1n+Q) == True{} : Bool}, x: Nat) -> {Nat.is_lt(Wc.qm(K, x), 1n+Wc.qm(Q, x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(Nat.add(K, Wc.qm(K, p)), Nat.add(Q, Wc.qm(K, p)), Nat.add(Q, Wc.qm(Q, p)), Nt.add.le.l(K, Q, Wc.qm(K, p), hKQ), Nt.add.le.r(Q, Wc.qm(K, p), Wc.qm(Q, p), QK(K, Q, hKQ, p)))

# Bits
# ----

# a suffix's bits are at most the whole's
def SUF(+a: List<&2, Bool>, +b: List<&2, Bool>, +X: Nat, +h: {Nat.is_lt(X, 1n+S.blen(b)) == True{} : Bool}) -> {Nat.is_lt(X, 1n+S.blen(S.app(a, b))) == True{} : Bool}:
  Wf.RWR(X, 1n+S.blen(S.app(a, b)), 1n+Nat.add(S.blen(a), S.blen(b)), True{}, Equal.cong(Nat, Nat, v => 1n+v, S.blen(S.app(a, b)), Nat.add(S.blen(a), S.blen(b)), Ta.blen.app(a, b)),
    Nt.le.trans(X, S.blen(b), Nat.add(S.blen(a), S.blen(b)), h, Nt.le.addl(S.blen(a), S.blen(b))))

# a live code is a bit or more
def NZ(+l: List<&2, Nat>, +s: Nat, +hl: {Hb.live(l, s) == True{} : Bool}) -> {S.blen(S.hbits(l, s)) == 1n+RB.npred(S.nth(l, s)) : Nat}:
  Equal.trans(Nat, S.blen(S.hbits(l, s)), S.nth(l, s), 1n+RB.npred(S.nth(l, s)), Co.blen.hb(l, s), Hb.nzp(S.nth(l, s), Arr.BP.and.r(Nat.is_lt(s, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, s), 0n)), hl)))

# a token of a bit or more before the rest
def BIT1(+e: List<&2, Bool>, +r: List<&2, Bool>, +k: Nat, +he: {S.blen(e) == 1n+k : Nat}, +L: Nat, +ih: {Nat.is_lt(L, 1n+S.blen(r)) == True{} : Bool}) -> {Nat.is_lt(L, S.blen(S.app(e, r))) == True{} : Bool}:
  +eA = Equal.trans(Nat, S.blen(S.app(e, r)), Nat.add(S.blen(e), S.blen(r)), 1n+Nat.add(k, S.blen(r)), Ta.blen.app(e, r), Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(r)), S.blen(e), 1n+k, he))
  Wf.RWR(L, S.blen(S.app(e, r)), 1n+Nat.add(k, S.blen(r)), True{}, eA, Nt.le.trans(L, S.blen(r), Nat.add(k, S.blen(r)), ih, Nt.le.addl(k, S.blen(r))))

def tkL.lv(+l1: List<&2, Nat>, +b: U32, +hk: {Hb.tkL(l1, b) == True{} : Bool}) -> {Hb.live(l1, U32.to_nat(b)) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b)), Arr.BP.and.r(U32.is_eq(U32.shrn(b, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b))), hk))

def tkC.lv(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +hk: {Hb.tkC(l1, l2, lc, lx, dc, dx, h) == True{} : Bool}) -> {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}:
  +a1 = Nat.is_lt(U32.to_nat(lc), 29n)
  +a2 = Nat.is_lt(U32.to_nat(dc), 30n)
  +a3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
  +a4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
  +a5 = Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))
  +a6 = Hb.live(l2, U32.to_nat(dc))
  +a7 = Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))
  +r1 = Arr.BP.and.r(a1, Bool.and(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7))))), hk)
  +r2 = Arr.BP.and.r(a2, Bool.and(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7)))), r1)
  +r3 = Arr.BP.and.r(a3, Bool.and(a4, Bool.and(a5, Bool.and(a6, a7))), r2)
  +r4 = Arr.BP.and.r(a4, Bool.and(a5, Bool.and(a6, a7)), r3)
  Arr.BP.and.l(a5, Bool.and(a6, a7), r4)

# Tokens
# ------

def TSWL(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Wk.tswl(ts, l1, l2, h) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Wc.ANDT(Hb.tkL(l1, b), Wk.tswl(q, l1, l2, Con{b, h}), Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw),
            TSWL(q, l1, l2, Con{b, h}, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw)))
        case St.TC{+lc, +lx, +dc, +dx}:
          +h2 = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)
          Wc.ANDT(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Wk.tswl(q, l1, l2, h2), Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, h2), hw),
            TSWL(q, l1, l2, h2, Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, h2), hw)))

# k tokens are k bits or more
def TB(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Nat.is_lt(Hb.lent(ts), 1n+S.blen(St.encts(l1, l2, ts))) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +hk = Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw)
          +hr = Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw)
          BIT1(S.hbits(l1, U32.to_nat(b)), St.encts(l1, l2, q), RB.npred(S.nth(l1, U32.to_nat(b))), NZ(l1, U32.to_nat(b), tkL.lv(l1, b, hk)), Hb.lent(q), TB(q, l1, l2, Con{b, h}, hr))
        case St.TC{+lc, +lx, +dc, +dx}:
          +h2 = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, h2), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, h2), hw)
          +hb = S.hbits(l1, Nat.add(257n, U32.to_nat(lc)))
          +rest = S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), S.app(S.hbits(l2, U32.to_nat(dc)), S.bitsn(U32.to_nat(D.dist_extra(dc)), dx)))
          +np = RB.npred(S.nth(l1, Nat.add(257n, U32.to_nat(lc))))
          +he = Equal.trans(Nat, S.blen(S.app(hb, rest)), Nat.add(S.blen(hb), S.blen(rest)), 1n+Nat.add(np, S.blen(rest)), Ta.blen.app(hb, rest),
            Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(rest)), S.blen(hb), 1n+np, NZ(l1, Nat.add(257n, U32.to_nat(lc)), tkC.lv(l1, l2, lc, lx, dc, dx, h, hk))))
          BIT1(S.app(hb, rest), St.encts(l1, l2, q), Nat.add(np, S.blen(rest)), he, Hb.lent(q), TB(q, l1, l2, h2, hr))

# a block's tokens add at most 258 bytes per bit of E, E's bits at least theirs
def TSB(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}, +E: List<&2, Bool>, +hE: {Nat.is_lt(S.blen(St.encts(l1, l2, ts)), 1n+S.blen(E)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.tsem(ts, h)), 1n+Nat.add(Wc.qm(258n, S.blen(E)), Pk.lenn(h))) == True{} : Bool}:
  +H = Pk.lenn(h)
  +a = Wb.tsem.le(ts, l1, l2, h, TSWL(ts, l1, l2, h, hw))
  +a2 = Wf.RWR(Pk.lenn(St.tsem(ts, h)), 1n+Nat.add(Wc.qm(258n, Hb.lent(ts)), H), 1n+Nat.add(Nat.mul(Hb.lent(ts), 258n), H), True{},
    Equal.cong(Nat, Nat, v => 1n+Nat.add(v, H), Wc.qm(258n, Hb.lent(ts)), Nat.mul(Hb.lent(ts), 258n), Equal.sym(Nat, Nat.mul(Hb.lent(ts), 258n), Wc.qm(258n, Hb.lent(ts)), MQ(Hb.lent(ts)))), a)
  +b = Nt.le.trans(Hb.lent(ts), S.blen(St.encts(l1, l2, ts)), S.blen(E), TB(ts, l1, l2, h, hw), hE)
  Nt.le.trans(Pk.lenn(St.tsem(ts, h)), Nat.add(Wc.qm(258n, Hb.lent(ts)), H), Nat.add(Wc.qm(258n, S.blen(E)), H), a2, Nt.add.le.l(Wc.qm(258n, Hb.lent(ts)), Wc.qm(258n, S.blen(E)), H, Wc.QMM(258n, Hb.lent(ts), S.blen(E), b)))

# Blocks
# ------

def BLK(b: St.Blk, +h: List<&2, U32>, +Q: Nat, +fin: Bool, +o: Nat, +p: List<&2, Bool>, +hk: {Dc.okc(b, h, Q) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.bsem(b, h)), 1n+Nat.add(Wc.qm(258n, S.blen(St.encbp(fin, o, b, p))), Pk.lenn(h))) == True{} : Bool}:
  match b:
    case St.BS{+bs}:
      +n = St.lenb(bs)
      +BB = S.blen(St.encbp(fin, o, St.BS{bs}, p))
      +x1 = S.app(S.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), S.bbits(bs))
      +x2 = S.app(S.bitsn(16n, U32.from_nat(n)), x1)
      +x3 = S.app(p, x2)
      +hb = Wf.RWL(n, Pk.lenn(bs), 1n+S.blen(S.bbits(bs)), True{}, Ta.lenb.lenn(bs), Nt.le.rwb(Pk.lenn(bs), Ta.d8(Pk.lenn(bs)), S.blen(S.bbits(bs)), Equal.sym(Nat, S.blen(S.bbits(bs)), Ta.d8(Pk.lenn(bs)), Ta.blen.bb(bs)), D8(Pk.lenn(bs))))
      +hB = SUF([fin, False{}, False{}], x3, n, SUF(p, x2, n, SUF(S.bitsn(16n, U32.from_nat(n)), x1, n, SUF(S.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), S.bbits(bs), n, hb))))
      +hq = Nt.le.trans(n, BB, Wc.qm(258n, BB), hB, QX(BB))
      Wf.RWL(Pk.lenn(St.onto(bs, h)), Nat.add(n, Pk.lenn(h)), 1n+Nat.add(Wc.qm(258n, BB), Pk.lenn(h)), True{}, Ta.onto.len(bs, h), Nt.add.le.l(n, Wc.qm(258n, BB), Pk.lenn(h), hq))
    case St.BF{+ts}:
      TSB(ts, St.fixlit(), St.fixdst(), h, hk, St.encbp(fin, o, St.BF{ts}, p), SUF([fin, True{}, False{}], St.encts(St.fixlit(), St.fixdst(), ts), S.blen(St.encts(St.fixlit(), St.fixdst(), ts)), Nt.le.refl(S.blen(St.encts(St.fixlit(), St.fixdst(), ts)))))
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      +hw = Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), hk)
      +et = St.encts(lit, dst, ts)
      +B = S.blen(et)
      +x1 = S.app(St.encr(cl, rle), et)
      +x2 = S.app(St.enccl(nc, 0n, cl), x1)
      +x3 = S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), x2)
      +x4 = S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), x3)
      +x5 = S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), x4)
      TSB(ts, lit, dst, h, hw, St.encbp(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, p),
        SUF([fin, False{}, True{}], x5, B, SUF(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), x4, B, SUF(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), x3, B, SUF(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), x2, B,
          SUF(St.enccl(nc, 0n, cl), x1, B, SUF(St.encr(cl, rle), et, B, Nt.le.refl(B))))))))

# qm(K, _) over the bits of eb ++ er
def QE4(+K: Nat, +eb: List<&2, Bool>, +er: List<&2, Bool>) -> {Nat.add(Wc.qm(K, S.blen(eb)), Wc.qm(K, S.blen(er))) == Wc.qm(K, S.blen(S.app(eb, er))) : Nat}:
  Equal.trans(Nat, Nat.add(Wc.qm(K, S.blen(eb)), Wc.qm(K, S.blen(er))), Wc.qm(K, Nat.add(S.blen(eb), S.blen(er))), Wc.qm(K, S.blen(S.app(eb, er))), Equal.sym(Nat, Wc.qm(K, Nat.add(S.blen(eb), S.blen(er))), Nat.add(Wc.qm(K, S.blen(eb)), Wc.qm(K, S.blen(er))), Wl.QADD(K, S.blen(eb), S.blen(er))),
    Equal.cong(Nat, Nat, x => Wc.qm(K, x), Nat.add(S.blen(eb), S.blen(er)), S.blen(S.app(eb, er)), Equal.sym(Nat, S.blen(S.app(eb, er)), Nat.add(S.blen(eb), S.blen(er)), Ta.blen.app(eb, er))))

def QE3(+K: Nat, +eb: List<&2, Bool>, +er: List<&2, Bool>) -> {Nat.add(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))) == Wc.qm(K, S.blen(S.app(eb, er))) : Nat}:
  Equal.trans(Nat, Nat.add(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))), Nat.add(Wc.qm(K, S.blen(eb)), Wc.qm(K, S.blen(er))), Wc.qm(K, S.blen(S.app(eb, er))), Arr.C4.Nat.add_comm(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))), QE4(K, eb, er))

def QE2(+K: Nat, +eb: List<&2, Bool>, +er: List<&2, Bool>, +H: Nat) -> {Nat.add(Nat.add(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))), H) == Nat.add(Wc.qm(K, S.blen(S.app(eb, er))), H) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(x, H), Nat.add(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))), Wc.qm(K, S.blen(S.app(eb, er))), QE3(K, eb, er))

def QE1(+K: Nat, +eb: List<&2, Bool>, +er: List<&2, Bool>, +H: Nat) -> {Nat.add(Wc.qm(K, S.blen(er)), Nat.add(Wc.qm(K, S.blen(eb)), H)) == Nat.add(Wc.qm(K, S.blen(S.app(eb, er))), H) : Nat}:
  Equal.trans(Nat, Nat.add(Wc.qm(K, S.blen(er)), Nat.add(Wc.qm(K, S.blen(eb)), H)), Nat.add(Nat.add(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))), H), Nat.add(Wc.qm(K, S.blen(S.app(eb, er))), H), Equal.sym(Nat, Nat.add(Nat.add(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb))), H), Nat.add(Wc.qm(K, S.blen(er)), Nat.add(Wc.qm(K, S.blen(eb)), H)), Arr.C4.Nat.add_assoc(Wc.qm(K, S.blen(er)), Wc.qm(K, S.blen(eb)), H)),
    QE2(K, eb, er, H))

# Exported: a stream adds at most 258 bytes per bit
def SEM(fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +o: Nat, +h: List<&2, U32>, +Q: Nat, +hw: {Dc.wfg(fs, h, Q) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.sem(fs, h)), 1n+Nat.add(Wc.qm(258n, S.blen(St.encp(fs, ps, o))), Pk.lenn(h))) == True{} : Bool}:
  match fs:
    case Nil{}:
      Nt.le.refl(Pk.lenn(h))
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +H = Pk.lenn(h)
          +h1 = St.bsem(b, h)
          +eb = St.encbp(fin, o, b, St.hdP(ps))
          +o2 = Nat.add(o, S.blen(St.encb(fin, o, b)))
          +er = St.encp(r, St.tlP(ps), o2)
          +qB = Wc.qm(258n, S.blen(eb))
          +qR = Wc.qm(258n, S.blen(er))
          +hk = Arr.BP.and.l(Dc.okb(b, h, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, h1, Q)), hw)
          +hr = Arr.BP.and.r(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, h1, Q), Arr.BP.and.r(Dc.okb(b, h, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, h1, Q)), hw))
          +iB = BLK(b, h, Q, fin, o, St.hdP(ps), Arr.BP.and.l(Dc.okc(b, h, Q), St.bx(b), hk))
          +iR = SEM(r, St.tlP(ps), o2, h1, Q, hr)
          +s1 = Nt.le.trans(Pk.lenn(St.sem(r, h1)), Nat.add(qR, Pk.lenn(h1)), Nat.add(qR, Nat.add(qB, H)), iR, Nt.add.le.r(qR, Pk.lenn(h1), Nat.add(qB, H), iB))
          +e1 = QE1(258n, eb, er, H)
          Nt.le.rwb(Pk.lenn(St.sem(r, h1)), Nat.add(qR, Nat.add(qB, H)), Nat.add(Wc.qm(258n, S.blen(S.app(eb, er))), H), e1, s1)

# Exported: out, the stream's bytes from the first n0 bytes of z, is at
# most 2064 |z| <= Q |z| bytes
def RAT(+z: List<&2, U32>, +out: List<&2, U32>, +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hz0: {Sp.bits_of(List.take(&2, U32, z, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>},
    +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hw: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool},
    +hs: {St.sem(fs, St.onto([], [])) == St.onto(out, []) : List<&2, U32>},
    +L: Nat, +hL: {Nat.is_lt(Pk.lenn(List.take(&2, U32, z, n0)), 1n+L) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.onto(out, [])), 1n+Wc.qm(Q, L)) == True{} : Bool}:
  +tk = List.take(&2, U32, z, n0)
  +E = St.encp(fs, ps, 0n)
  +BE = S.blen(E)
  +a = SEM(fs, ps, 0n, St.onto([], []), Q, hw)
  +a1 = Nt.le.rwb(Pk.lenn(St.sem(fs, St.onto([], []))), Nat.add(Wc.qm(258n, BE), 0n), Wc.qm(258n, BE), Arr.C4.Nat.add_zero(Wc.qm(258n, BE)), a)
  +a2 = Nt.le.rw(Pk.lenn(St.onto(out, [])), Pk.lenn(St.sem(fs, St.onto([], []))), Wc.qm(258n, BE), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.onto(out, []), St.sem(fs, St.onto([], [])), Equal.sym(List<&2, U32>, St.sem(fs, St.onto([], [])), St.onto(out, []), hs)), a1)
  +eb = Equal.trans(Nat, S.blen(S.app(E, pad)), S.blen(Sp.bits_of(tk)), Ta.d8(Pk.lenn(tk)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(E, pad), Sp.bits_of(tk), Equal.sym(List<&2, Bool>, Sp.bits_of(tk), S.app(E, pad), hz0)),
    Equal.trans(Nat, S.blen(Sp.bits_of(tk)), S.blen(S.bbits(tk)), Ta.d8(Pk.lenn(tk)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Sp.bits_of(tk), S.bbits(tk), C1.bo.eq(tk)), Ta.blen.bb(tk)))
  +b1 = Nt.le.rwb(BE, Nat.add(BE, S.blen(pad)), Ta.d8(Pk.lenn(tk)), Equal.trans(Nat, Nat.add(BE, S.blen(pad)), S.blen(S.app(E, pad)), Ta.d8(Pk.lenn(tk)), Equal.sym(Nat, S.blen(S.app(E, pad)), Nat.add(BE, S.blen(pad)), Ta.blen.app(E, pad)), eb), Nt.le.addr(BE, S.blen(pad)))
  +b2 = Nt.le.rwb(Wc.qm(258n, BE), Wc.qm(258n, Ta.d8(Pk.lenn(tk))), Wc.qm(2064n, Pk.lenn(tk)), Q8(Pk.lenn(tk)), Wc.QMM(258n, BE, Ta.d8(Pk.lenn(tk)), b1))
  +hKQ = Wf.RWR(2064n, 1n+Q, 1n+S.p2(15n), True{}, Equal.cong(Nat, Nat, v => 1n+v, Q, S.p2(15n), Equal.sym(Nat, S.p2(15n), Q, hQ)), {==})
  +b3 = Nt.le.trans(Wc.qm(2064n, Pk.lenn(tk)), Wc.qm(Q, Pk.lenn(tk)), Wc.qm(Q, L), QK(2064n, Q, hKQ, Pk.lenn(tk)), Wc.QMM(Q, Pk.lenn(tk), L, hL))
  Nt.le.trans(Pk.lenn(St.onto(out, [])), Wc.qm(258n, BE), Wc.qm(Q, L), a2, Nt.le.trans(Wc.qm(258n, BE), Wc.qm(2064n, Pk.lenn(tk)), Wc.qm(Q, L), b2, b3))

# Exported: Q and P above 0: qm(Q, P) above 0
def QPOS(+Q: Nat, P: Nat, +hQ: {Nat.is_lt(0n, Q) == True{} : Bool}, +hP: {Nat.is_lt(0n, P) == True{} : Bool}) -> {Nat.is_lt(0n, Wc.qm(Q, P)) == True{} : Bool}:
  match P:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Wc.qm(Q, 0n)) == True{} : Bool}, hP)
    case 1n+(+p):
      Nt.lt.le(Q, 0n, Nat.add(Q, Wc.qm(Q, p)), hQ, Nt.le.addr(Q, Wc.qm(Q, p)))
