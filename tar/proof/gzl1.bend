# tar cz's create loop, part 1: what a gzip batch's fill is in the model's
# terms. The machine fills a batch from the window (the history's carry,
# as a list most recent first) at dc; the fill from [] at dc gives the
# batch's payload pb, and the machine's buffer is pb onto the window (FA).
# With the window's and payload's lengths (EDC, EP, HL) the model's batch
# parts are the machine's (MB). Also: the batch depth is above 12 (d12)
# and below 30 (d30) for every thread count, and small Nat and list facts.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/hft.bend as Hf
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./fm.bend as M
import ./pa.bend as PA
import ./wk1.bend as W1
import ./gzm.bend as GZM
import ./gzb.bend as GB
import ./pc.bend as PC
import ./cf.bend as CF

# The batch depth's bounds
# ------------------------

def lo(+d: U32) -> Bool:
  U32.is_lt(12, d)

# th is a small literal k
def TK(+th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {lo(PC.dep(k)) == True{} : Bool}) -> {lo(PC.dep(th)) == True{} : Bool}:
  +ek = Hf.uinj(th, k, e)
  Equal.trans(Bool, lo(PC.dep(th)), lo(PC.dep(k)), True{}, Equal.cong(U32, Bool, t => lo(PC.dep(t)), th, k, ek), hk)

def LO(n: Nat, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {lo(PC.dep(th)) == True{} : Bool}:
  match n:
    case 0n:
      TK(th, 0, e, {==})
    case 1n:
      TK(th, 1, e, {==})
    case 2n:
      TK(th, 2, e, {==})
    case 3n:
      TK(th, 3, e, {==})
    case 4n:
      TK(th, 4, e, {==})
    case 5n:
      TK(th, 5, e, {==})
    case 6n:
      TK(th, 6, e, {==})
    case 7n:
      TK(th, 7, e, {==})
    case 8n:
      TK(th, 8, e, {==})
    case 9n:
      TK(th, 9, e, {==})
    case 10n:
      TK(th, 10, e, {==})
    case 11n:
      TK(th, 11, e, {==})
    case 12n:
      TK(th, 12, e, {==})
    case 13n:
      TK(th, 13, e, {==})
    case 14n:
      TK(th, 14, e, {==})
    case 15n:
      TK(th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({lo(PC.dep(th)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def HI(+th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {lo(PC.dep(th)) == True{} : Bool}:
  +e = Equal.cong(U32, Bool, c => lo(Tar.batch_depth(c)), Tar.batch_chunk_budget(th), 60, CF.B60(th, hb))
  Equal.trans(Bool, lo(PC.dep(th)), lo(Tar.batch_depth(60)), True{}, e, {==})

def SP(b: Bool, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {lo(PC.dep(th)) == True{} : Bool}:
  match b:
    case True{}:
      LO(U32.to_nat(th), th, {==}, hb)
    case False{}:
      HI(th, hb)

def d12(+th: U32) -> {Nat.is_lt(12n, U32.to_nat(PC.dep(th))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(12), U32.to_nat(PC.dep(th))), U32.is_lt(12, PC.dep(th)), True{}, Lk.u.lt(12, PC.dep(th)), SP(Nat.is_lt(U32.to_nat(th), 16n), th, {==}))

def d30(+th: U32) -> {Nat.is_lt(U32.to_nat(PC.dep(th)), 30n) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(PC.dep(th)), 29n, 30n, CF.d29(th), {==})

# Small facts
# -----------

def nsub(y: Nat, +x: Nat) -> {Nat.sub(Nat.add(y, x), y) == x : Nat}:
  match y:
    case 0n:
      PC.sub0(x)
    case 1n+p:
      nsub(p, x)

def nlt(y: Nat, +x: Nat) -> {Nat.is_lt(Nat.add(y, x), y) == False{} : Bool}:
  match y:
    case 0n:
      Arr.V.Lt.no0(x)
    case 1n+p:
      nlt(p, x)

def tl(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      t

# rev_onto acc cancels
def rcan(acc: List<&2, U32>, +X: List<&2, U32>, +Y: List<&2, U32>, e: {Lk.rev_onto(acc, X) == Lk.rev_onto(acc, Y) : List<&2, U32>}) -> {X == Y : List<&2, U32>}:
  match acc:
    case Nil{}:
      e
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => tl(z), Con{h, X}, Con{h, Y}, rcan(t, Con{h, X}, Con{h, Y}, e))

def capp(+x: List<&2, U32>, +y: List<&2, U32>) -> {R.cat_bytes(x, y) == T.app(x, y) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, R.cat_bytes(x, y), Lk.rev_onto(Lk.rev_onto(x, []), y), T.app(x, y),
    Equal.trans(L, R.cat_bytes(x, y), R.push_bytes(Lk.rev_onto(x, []), y), Lk.rev_onto(Lk.rev_onto(x, []), y),
      Equal.cong(L, L, z => R.push_bytes(z, y), R.push_bytes(x, []), Lk.rev_onto(x, []), GZM.PB(x, [])),
      GZM.PB(Lk.rev_onto(x, []), y)),
    W1.roro(x, [], y))

def lnapp(x: List<&2, U32>, +y: List<&2, U32>) -> {Pk.lenn(T.app(x, y)) == Nat.add(Pk.lenn(x), Pk.lenn(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(T.app(t, y)), Nat.add(Pk.lenn(t), Pk.lenn(y)), lnapp(t, y))

def tt(a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(False{}, b) == True{} : Bool}, ha)

def notf(x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# The batch's fill
# ----------------

# the machine's fill from the window of H at dc
def fr(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> M.PfR:
  M.pf(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W)

# the same fill from nothing
def f0(+g: M.GsD, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> M.PfR:
  M.pf(16384n, True{}, g, [], dc, (dc + pay : U32), W)

# the batch's payload, oldest first
def pb(+g: M.GsD, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> List<&2, U32>:
  Lk.rev_onto(M.pf.acc(f0(g, dc, pay, W)), [])

def pfa(r: M.PfR, +acc: List<&2, U32>) -> {M.pf.acc(PA.pfx(r, acc)) == T.app(M.pf.acc(r), acc) : List<&2, U32>}:
  match r:
    case M.PfR{g, a, p, d, k}:
      {==}

# the machine's buffer: the payload onto the window
def FA(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> {M.pf.acc(fr(g, H, dc, pay, W)) == Lk.rev_onto(pb(g, dc, pay, W), Lk.rev_onto(R.carry(H), [])) : List<&2, U32>}:
  -L = List<&2, U32>
  +w = Lk.rev_onto(R.carry(H), [])
  +lim = (dc + pay : U32)
  +A0 = M.pf.acc(f0(g, dc, pay, W))
  +e1 = Equal.cong(M.PfR, L, z => M.pf.acc(z), M.pf(16384n, True{}, g, w, dc, lim, W), PA.pfx(M.pf(16384n, True{}, g, [], dc, lim, W), w), PA.PFA(16384n, True{}, g, w, dc, lim, W))
  +e2 = pfa(M.pf(16384n, True{}, g, [], dc, lim, W), w)
  +e3 = Equal.sym(L, Lk.rev_onto(Lk.rev_onto(A0, []), w), T.app(A0, w), W1.roro(A0, [], w))
  Equal.trans(L, M.pf.acc(fr(g, H, dc, pay, W)), M.pf.acc(PA.pfx(f0(g, dc, pay, W), w)), Lk.rev_onto(pb(g, dc, pay, W), w), e1,
    Equal.trans(L, M.pf.acc(PA.pfx(f0(g, dc, pay, W), w)), T.app(A0, w), Lk.rev_onto(pb(g, dc, pay, W), w), e2, e3))

# Lengths
# -------

# dc is the window's length
def EDC(+dc: U32, +c: List<&2, U32>, +c7: {Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(c, []))) == True{} : Bool}, +c9: {Nat.is_eq(U32.to_nat(R.len(c)), Pk.lenn(c)) == True{} : Bool}) -> {dc == R.len(c) : U32}:
  +e7 = Pk.eq.true(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(c, [])), c7)
  +e9 = Pk.eq.true(U32.to_nat(R.len(c)), Pk.lenn(c), c9)
  +en = Equal.trans(Nat, U32.to_nat(dc), Pk.lenn(Lk.rev_onto(c, [])), U32.to_nat(R.len(c)), e7, Equal.trans(Nat, Pk.lenn(Lk.rev_onto(c, [])), Pk.lenn(c), U32.to_nat(R.len(c)), GZM.lenro(c), Equal.sym(Nat, U32.to_nat(R.len(c)), Pk.lenn(c), e9)))
  Hf.uinj(dc, R.len(c), en)

# the buffer's length, as the model counts it
def HL(+c: List<&2, U32>, +b: List<&2, U32>, +c8: {Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)) == True{} : Bool}, +c9: {Nat.is_eq(U32.to_nat(R.len(c)), Pk.lenn(c)) == True{} : Bool}) -> {Nat.add(U32.to_nat(R.len(c)), U32.to_nat(R.len(b))) == Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))) : Nat}:
  +Lc = Pk.lenn(c)
  +Lb = Pk.lenn(b)
  +Lw = Pk.lenn(Lk.rev_onto(c, []))
  +e1 = T5.uaeq(R.len(c), R.len(b), Lc, Lb, Pk.eq.true(U32.to_nat(R.len(c)), Lc, c9), Pk.eq.true(U32.to_nat(R.len(b)), Lb, c8))
  +e2 = Arr.C4.Nat.add_comm(Lc, Lb)
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(Lb, z), Lc, Lw, Equal.sym(Nat, Lw, Lc, GZM.lenro(c)))
  +e4 = Equal.sym(Nat, Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), Nat.add(Lb, Lw), GZM.lro(b, Lk.rev_onto(c, [])))
  Equal.trans(Nat, Nat.add(U32.to_nat(R.len(c)), U32.to_nat(R.len(b))), Nat.add(Lc, Lb), Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), e1,
    Equal.trans(Nat, Nat.add(Lc, Lb), Nat.add(Lb, Lc), Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), e2,
      Equal.trans(Nat, Nat.add(Lb, Lc), Nat.add(Lb, Lw), Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(c, []))), e3, e4)))

# p - dc is the payload's length
def EP(+p: U32, +dc: U32, +a: List<&2, U32>, +b: List<&2, U32>, +w: List<&2, U32>, +ea: {a == Lk.rev_onto(b, w) : List<&2, U32>},
    +c1: {Nat.is_eq(U32.to_nat(p), Pk.lenn(a)) == True{} : Bool}, +c7: {Nat.is_eq(U32.to_nat(dc), Pk.lenn(w)) == True{} : Bool}, +c8: {Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)) == True{} : Bool})
    -> {(p - dc : U32) == R.len(b) : U32}:
  +Lb = Pk.lenn(b)
  +Lw = Pk.lenn(w)
  +P = U32.to_nat(p)
  +Q = U32.to_nat(dc)
  +e1 = Pk.eq.true(P, Pk.lenn(a), c1)
  +e7 = Pk.eq.true(Q, Lw, c7)
  +e8 = Pk.eq.true(U32.to_nat(R.len(b)), Lb, c8)
  +ea2 = Equal.trans(Nat, Pk.lenn(a), Pk.lenn(Lk.rev_onto(b, w)), Nat.add(Lb, Lw), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), a, Lk.rev_onto(b, w), ea), GZM.lro(b, w))
  +ep1 = Equal.trans(Nat, P, Pk.lenn(a), Nat.add(Lw, Lb), e1, Equal.trans(Nat, Pk.lenn(a), Nat.add(Lb, Lw), Nat.add(Lw, Lb), ea2, Arr.C4.Nat.add_comm(Lb, Lw)))
  +hnl = Equal.trans(Bool, Nat.is_lt(P, Q), Nat.is_lt(Nat.add(Lw, Lb), Q), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Q), P, Nat.add(Lw, Lb), ep1),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Lw, Lb), Q), Nat.is_lt(Nat.add(Lw, Lb), Lw), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Lw, Lb), z), Q, Lw, e7), nlt(Lw, Lb)))
  +es = Arr.BP.U.sub(p, dc, hnl)
  +e2 = Equal.trans(Nat, Nat.sub(P, Q), Nat.sub(Nat.add(Lw, Lb), Q), Nat.sub(Nat.add(Lw, Lb), Lw), Equal.cong(Nat, Nat, z => Nat.sub(z, Q), P, Nat.add(Lw, Lb), ep1), Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Lw, Lb), z), Q, Lw, e7))
  +e3 = Equal.trans(Nat, Nat.sub(Nat.add(Lw, Lb), Lw), Lb, U32.to_nat(R.len(b)), nsub(Lw, Lb), Equal.sym(Nat, U32.to_nat(R.len(b)), Lb, e8))
  Hf.uinj((p - dc : U32), R.len(b), Equal.trans(Nat, U32.to_nat((p - dc : U32)), Nat.sub(P, Q), U32.to_nat(R.len(b)), es, Equal.trans(Nat, Nat.sub(P, Q), Nat.sub(Nat.add(Lw, Lb), Lw), U32.to_nat(R.len(b)), e2, e3)))

# The model's batch parts are the machine's
# -----------------------------------------

def MB(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +fin: Bool, +dep: U32, +a: List<&2, U32>, +p: U32, +dc: U32,
    +ea: {a == Lk.rev_onto(b, Lk.rev_onto(R.carry(H), [])) : List<&2, U32>}, +edc: {dc == R.len(R.carry(H)) : U32}, +ep: {(p - dc : U32) == R.len(b) : U32},
    +h31: {Nat.is_lt(2n+U32.to_nat(dep), 31n) == True{} : Bool},
    +hL: {Nat.add(U32.to_nat(R.len(R.carry(H))), U32.to_nat(R.len(b))) == Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(R.carry(H), []))) : Nat},
    +c2: {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(U32.to_nat(dep))) == True{} : Bool},
    +c3: {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(23n)) == True{} : Bool},
    +c5: {Nat.is_lt(0n, Pk.lenn(a)) == True{} : Bool},
    +c6: {Nat.is_lt(Pk.lenn(a), 1n+Arr.AR.P2(24n)) == True{} : Bool})
    -> {D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []) == GB.bps(dep, a, dc, p, level, fin) : List<&1, Words.Sink>}:
  -L = List<&2, U32>
  -S = List<&1, Words.Sink>
  +Dp = U32.to_nat(dep)
  +c = R.carry(H)
  +rs = Lk.rev_onto(b, Lk.rev_onto(c, []))
  +er = Equal.sym(L, a, rs, ea)
  +eln = Equal.cong(L, Nat, z => Pk.lenn(z), rs, a, er)
  +hne = T2.lt.sub2(0n, Pk.lenn(rs), Pk.lenn(a), eln, c5)
  +hDN = T2.lt.sub(Nat.add(U32.to_nat(R.len(c)), U32.to_nat(R.len(b))), Pk.lenn(a), 1n+Arr.AR.P2(24n), Equal.trans(Nat, Nat.add(U32.to_nat(R.len(c)), U32.to_nat(R.len(b))), Pk.lenn(rs), Pk.lenn(a), hL, eln), c6)
  +hP = T2.lt.sub(Pk.lenn(rs), Pk.lenn(a), Lk.Bd(23n), eln, Arr.V.Lt.mono(Pk.lenn(a), 16n, Lk.Bd(23n), c3))
  +e16 = Equal.cong(Nat, Nat, z => Nat.add(z, 16n), Pk.lenn(rs), Pk.lenn(a), eln)
  +hB = T2.lt.sub(Nat.add(Pk.lenn(rs), 16n), Nat.add(Pk.lenn(a), 16n), Lk.Bd(Dp), e16, c2)
  +hB23 = T2.lt.sub(Nat.add(Pk.lenn(rs), 16n), Nat.add(Pk.lenn(a), 16n), Lk.Bd(23n), e16, c3)
  +e0 = GZM.BPM(level, c, b, fin, [], Dp, h31, hne, hL, hDN, hP, hB, hB23)
  -X0 = D.parts_list(R.batch_parts(level, c, b, fin), [])
  -X1 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), R.len(c), R.len(b), level, fin), [])
  -X2 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, a)), R.len(c), R.len(b), level, fin), [])
  -X3 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, a)), dc, R.len(b), level, fin), [])
  -X4 = D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, a)), dc, (p - dc : U32), level, fin), [])
  +e1 = Equal.cong(L, S, z => D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, z)), R.len(c), R.len(b), level, fin), []), rs, a, er)
  +e2 = Equal.cong(U32, S, z => D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, a)), z, R.len(b), level, fin), []), R.len(c), dc, Equal.sym(U32, dc, R.len(c), edc))
  +e3 = Equal.cong(U32, S, z => D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, a)), dc, z, level, fin), []), R.len(b), (p - dc : U32), Equal.sym(U32, (p - dc : U32), R.len(b), ep))
  Equal.trans(S, X0, X1, X4, e0, Equal.trans(S, X1, X2, X4, e1, Equal.trans(S, X2, X3, X4, e2, e3)))
