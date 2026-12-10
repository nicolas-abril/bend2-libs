# Step 5 of PROOF-PLAN.md's "Streaming", the drive's bookkeeping: the
# windows shown so far (aok: each holds out's bytes from its base; WINS:
# then the drive's list of them, the last ending out, is wins_ok); the
# drop requests (ASK: each at least 32768); the bytes a full window drops
# (DB: at least Q = 2^15 and at most its bytes less Q, the window holding
# more than 2Q + 3); the fuel measure qm(Q, input bytes not yet in a
# window) + output bytes not yet dropped (QML, FUELA, FUELB, SUBQ).
import Base
import ./spec.bend as S
import ./outbuf.bend as Ob
import ./outcopy.bend as Oc
import ./hufflens.bend as Hl
import ./wdrv.bend as Wdr
import ./wget.bend as Wg
import ./wdi.bend as Wi
import ./wfill.bend as Wf
import ./wend.bend as Wn
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Bools and small Nat facts
# -------------------------

def NOTT(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ANDT(a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(False{}, b) == True{} : Bool}, ha)

def NL0(x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def NEQR(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      NEQR(p)

# a + c < b + c, c on the left, is a < b
def ADDLT(Q: Nat, +A: Nat, +H: Nat) -> {Nat.is_lt(Nat.add(Q, A), Nat.add(Q, H)) == Nat.is_lt(A, H) : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      ADDLT(q, A, H)

# U32s equal by value
def UEQ(+a: U32, +b: U32, +X: Nat, +ha: {U32.to_nat(a) == X : Nat}, +hb: {U32.to_nat(b) == X : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), True{}, Wf.ueqn(a, b),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), Nat.is_eq(X, X), True{},
      Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), Nat.is_eq(X, U32.to_nat(b)), Nat.is_eq(X, X), Equal.cong(Nat, Bool, v => Nat.is_eq(v, U32.to_nat(b)), U32.to_nat(a), X, ha), Equal.cong(Nat, Bool, v => Nat.is_eq(X, v), U32.to_nat(b), X, hb)),
      NEQR(X)))

# The windows shown
# -----------------

def aok(ws: List<&2, Wd.Wv>, +out: List<&2, U32>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{+w, +t}:
      Bool.and(Wd.win_ok(out, w), aok(t, out))

def WR(acc: List<&2, Wd.Wv>, +out: List<&2, U32>, +y: Wd.Wv, +ys: List<&2, Wd.Wv>, +h: {Wd.wins_ok(Con{y, ys}, out) == True{} : Bool}, +ha: {aok(acc, out) == True{} : Bool}) -> {Wd.wins_ok(List.reverse.go(&2, Wd.Wv, acc, Con{y, ys}), out) == True{} : Bool}:
  match acc:
    case Nil{}:
      h
    case Con{+a, +t}:
      match a:
        case Wd.Wv{+b, +bs}:
          WR(t, out, Wd.Wv{b, bs}, Con{y, ys}, ANDT(Wd.win_ok(out, Wd.Wv{b, bs}), Wd.wins_ok(Con{y, ys}, out), Arr.BP.and.l(Wd.win_ok(out, Wd.Wv{b, bs}), aok(t, out), ha), h), Arr.BP.and.r(Wd.win_ok(out, Wd.Wv{b, bs}), aok(t, out), ha))

# Exported: the last window shown ends out, the ones before are aok: the
# drive's windows, in order, are wins_ok
def WINS(+acc: List<&2, Wd.Wv>, +out: List<&2, U32>, +b: U64.U64, +bs: List<&2, U32>, +hw: {Wd.win_ok(out, Wd.Wv{b, bs}) == True{} : Bool}, +he: {Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)) == True{} : Bool}, +ha: {aok(acc, out) == True{} : Bool}) -> {Wd.wins_ok(List.reverse(&2, Wd.Wv, Con{Wd.Wv{b, bs}, acc}), out) == True{} : Bool}:
  WR(acc, out, Wd.Wv{b, bs}, [], ANDT(Wd.win_ok(out, Wd.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out)), hw, he), ha)

# Exported: two Nats equal to X are is_eq
def NEQ(+a: Nat, +b: Nat, +X: Nat, +ha: {a == X : Nat}, +hb: {b == X : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(X, X), True{},
    Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(X, b), Nat.is_eq(X, X), Equal.cong(Nat, Bool, v => Nat.is_eq(v, b), a, X, ha), Equal.cong(Nat, Bool, v => Nat.is_eq(X, v), b, X, hb)),
    NEQR(X))

# Exported: a window's bytes, as shown, count its bytes
def WLEN(+os: List<&2, U32>, +hos: {Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(BL.len(Lk.rev_onto(Wg.MM(os), []))) == Pk.lenn(os) : Nat}:
  +bs = Lk.rev_onto(Wg.MM(os), [])
  +eLn = Equal.trans(Nat, Pk.lenn(bs), Pk.lenn(Wg.MM(os)), Pk.lenn(os), Lk.ro.len0(Wg.MM(os)), Wi.MML(os))
  +e0 = Equal.trans(Nat, Nat.add(Pk.lenn(bs), 0n), Pk.lenn(bs), Pk.lenn(os), Arr.C4.Nat.add_zero(Pk.lenn(bs)), eLn)
  Equal.trans(Nat, U32.to_nat(BL.len(bs)), Nat.add(Pk.lenn(bs), 0n), Pk.lenn(os), Wi.LEN(bs, 0, 0n, {==}, Arr.C4.Nat.up(32n, 1n), {==}, Wf.RWL(Nat.add(Pk.lenn(bs), 0n), Pk.lenn(os), Arr.C4.Nat.up(32n, 1n), True{}, e0, hos)), e0)

# The drop requests
# -----------------

# Exported: the next request, at least 32768, and the rest
def ASK(ss: List<&2, U32>, +h: {Wd.all_ge(ss, 32768) == True{} : Bool}) -> Sigma<&2, &2, U32, w => Sigma<&2, &2, List<&2, U32>, s2 => Sigma<&2, &2, {Wd.ask(ss) == (w, s2) : U32 & List<&2, U32>}, _ => Sigma<&2, &2, {U32.is_le(32768, w) == True{} : Bool}, _ => {Wd.all_ge(s2, 32768) == True{} : Bool}>>>>:
  match ss:
    case Nil{}:
      (4294967295, ([], ({==}, ({==}, {==}))))
    case Con{+x, +t}:
      (x, (t, ({==}, (Arr.BP.and.l(U32.is_le(32768, x), Wd.all_ge(t, 32768), h), Arr.BP.and.r(U32.is_le(32768, x), Wd.all_ge(t, 32768), h)))))

# The bytes a full window drops
# -----------------------------

# 4 m <= x: 4 m <= 4 (x / 4)
def QG(m: Nat, x: Nat, +h: {Nat.is_lt(x, Ob.dd(m)) == False{} : Bool}) -> {Nat.is_lt(Ob.dd(Pk.q4(x)), Ob.dd(m)) == False{} : Bool}:
  match m x:
    case 0n x:
      NL0(Ob.dd(Pk.q4(x)))
    case 1n+mp 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Ob.dd(Pk.q4(0n)), Ob.dd(1n+mp)) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+mp 1n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Ob.dd(Pk.q4(1n)), Ob.dd(1n+mp)) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+mp 2n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Ob.dd(Pk.q4(2n)), Ob.dd(1n+mp)) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+mp 3n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Ob.dd(Pk.q4(3n)), Ob.dd(1n+mp)) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+mp 4n+xp:
      QG(mp, xp, h)

# the oldest bytes before the history: Q + h = the window's bytes
def HQ(c: Bool, +p: U32, +Pn: Nat, +hp: {U32.to_nat(p) == Pn : Nat}, +Q: Nat, +eq: {U32.to_nat(32768) == Q : Nat}, +ec: {U32.is_lt(32768, p) == c : Bool}, +hQP: {Nat.is_lt(Q, Pn) == True{} : Bool}) -> {Nat.add(Q, U32.to_nat(Wd.pick(c, (p - 32768 : U32), 0))) == Pn : Nat}:
  match c:
    case True{}:
      +h1 = Wf.RWL(U32.to_nat(32768), Q, U32.to_nat(p), True{}, eq, Wf.RWR(Q, U32.to_nat(p), Pn, True{}, hp, hQP))
      +e1 = Arr.BP.U.sub(p, 32768, Arr.V.Lt.asym(U32.to_nat(32768), U32.to_nat(p), h1))
      +e2 = Equal.trans(Nat, U32.to_nat((p - 32768 : U32)), Nat.sub(U32.to_nat(p), U32.to_nat(32768)), Nat.sub(Pn, Q), e1,
        Equal.trans(Nat, Nat.sub(U32.to_nat(p), U32.to_nat(32768)), Nat.sub(Pn, U32.to_nat(32768)), Nat.sub(Pn, Q), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(32768)), U32.to_nat(p), Pn, hp), Equal.cong(Nat, Nat, y => Nat.sub(Pn, y), U32.to_nat(32768), Q, eq)))
      Equal.trans(Nat, Nat.add(Q, U32.to_nat((p - 32768 : U32))), Nat.add(Q, Nat.sub(Pn, Q)), Pn, Equal.cong(Nat, Nat, x => Nat.add(Q, x), U32.to_nat((p - 32768 : U32)), Nat.sub(Pn, Q), e2), DM.add_sub(Q, Pn, Arr.V.Lt.asym(Q, Pn, hQP)))
    case False{}:
      +h1 = Wf.RWL(U32.to_nat(32768), Q, U32.to_nat(p), True{}, eq, Wf.RWR(Q, U32.to_nat(p), Pn, True{}, hp, hQP))
      Arr.C1.Bool.clash.ft({Nat.add(Q, U32.to_nat(Wd.pick(False{}, (p - 32768 : U32), 0))) == Pn : Nat}, Equal.trans(Bool, False{}, U32.is_lt(32768, p), True{}, Equal.sym(Bool, U32.is_lt(32768, p), False{}, ec), Equal.trans(Bool, U32.is_lt(32768, p), Nat.is_lt(U32.to_nat(32768), U32.to_nat(p)), True{}, Arr.AR.u32.lt(32768, p), h1)))

def XL(c: Bool, +a: U32, +b: U32, +Q: Nat, +ha: {Nat.is_lt(U32.to_nat(a), Q) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), Q) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(Wd.pick(c, a, b)), Q) == False{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

# Exported: a window of Pn > 2Q + 3 bytes drops D bytes, Q <= D and
# D + Q <= Pn, on a request of at least 32768
def DB(+p: U32, +Pn: Nat, +hp: {U32.to_nat(p) == Pn : Nat}, +want: U32, +hw: {U32.is_le(32768, want) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat}, +hbig: {Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), Pn) == True{} : Bool})
    -> Sigma<&2, &2, {Nat.is_lt(U32.to_nat(Wd.drop_for(p, want)), Q) == False{} : Bool}, _ => {Nat.is_lt(Nat.add(U32.to_nat(Wd.drop_for(p, want)), Q), 1n+Pn) == True{} : Bool}>:
  +eq = Hl.e32768(Q, hQ)
  +hQP = Nt.lelt(Q, Nat.add(Q, Nat.add(Q, 3n)), Pn, Nt.le.addr(Q, Nat.add(Q, 3n)), hbig)
  +h = Wd.pick(U32.is_lt(32768, p), (p - 32768 : U32), 0)
  +H = U32.to_nat(h)
  +eH = HQ(U32.is_lt(32768, p), p, Pn, hp, Q, eq, {==}, hQP)
  +hH = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, 3n), H), Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), Nat.add(Q, H)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), Nat.add(Q, H)), Nat.is_lt(Nat.add(Q, 3n), H), ADDLT(Q, Nat.add(Q, 3n), H)),
    Wf.RWR(Nat.add(Q, Nat.add(Q, 3n)), Nat.add(Q, H), Pn, True{}, eH, hbig))
  +hHQ = Arr.V.Lt.asym(Q, H, Nt.lelt(Q, Nat.add(Q, 3n), H, Nt.le.addr(Q, 3n), hH))
  +hWQ = Wf.RWR(U32.to_nat(want), Q, U32.to_nat(32768), False{}, Equal.sym(Nat, U32.to_nat(32768), Q, eq), NOTT(Nat.is_lt(U32.to_nat(want), U32.to_nat(32768)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(want), U32.to_nat(32768))), U32.is_le(32768, want), True{}, Equal.sym(Bool, U32.is_le(32768, want), Bool.not(Nat.is_lt(U32.to_nat(want), U32.to_nat(32768))), Arr.BP.U.le(32768, want)), hw)))
  +x = Wdr.dx(p, want)
  +X = U32.to_nat(x)
  +xlo = XL(U32.is_lt(want, h), want, h, Q, hWQ, hHQ)
  +xhi = Wdr.PK1.go(U32.is_lt(want, h), want, h, {==})
  +eD = Equal.trans(Nat, U32.to_nat(U32.and(x, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(x, 2n))), Ob.dd(Pk.q4(X)), Oc.andm3(x),
    Equal.cong(Nat, Nat, y => Ob.dd(y), U32.to_nat(U32.shrn(x, 2n)), Pk.q4(X), Pk.idx.q(x)))
  +lo = Wf.RWL(U32.to_nat(U32.and(x, 4294967292)), Ob.dd(Pk.q4(X)), Q, False{}, eD, Wf.RWR(Ob.dd(Pk.q4(X)), Q, Ob.dd(Q4), False{}, Equal.sym(Nat, Ob.dd(Q4), Q, hQ4), QG(Q4, X, Wf.RWR(X, Ob.dd(Q4), Q, False{}, hQ4, xlo))))
  +dX = Nt.le.rw(U32.to_nat(U32.and(x, 4294967292)), Ob.dd(Pk.q4(X)), X, eD, Wdr.QLE(X))
  +dH = Nt.le.trans(U32.to_nat(U32.and(x, 4294967292)), X, H, dX, xhi)
  +hi = Nt.le.rwb(Nat.add(U32.to_nat(U32.and(x, 4294967292)), Q), Nat.add(H, Q), Pn, Equal.trans(Nat, Nat.add(H, Q), Nat.add(Q, H), Pn, Arr.C4.Nat.add_comm(H, Q), eH), Nt.add.le.l(U32.to_nat(U32.and(x, 4294967292)), H, Q, dH))
  (lo, hi)

# The fuel measure
# ----------------

def qm(+Q: Nat, x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+(+p):
      Nat.add(Q, qm(Q, p))

def QMM(+Q: Nat, a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(qm(Q, a), 1n+qm(Q, b)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+ap):
      match b:
        case 0n:
          Nt.lt0.no({Nat.is_lt(qm(Q, 1n+ap), 1n+qm(Q, 0n)) == True{} : Bool}, ap, h)
        case 1n+(+bp):
          Nt.add.le.r(Q, qm(Q, ap), qm(Q, bp), QMM(Q, ap, bp, h))

# Exported: a < b, Q + qm(a) <= qm(b)
def QML(+Q: Nat, +a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, qm(Q, a)), 1n+qm(Q, b)) == True{} : Bool}:
  match b:
    case 0n:
      Nt.lt0.no({Nat.is_lt(Nat.add(Q, qm(Q, a)), 1n+qm(Q, 0n)) == True{} : Bool}, a, h)
    case 1n+(+bp):
      Nt.add.le.r(Q, qm(Q, a), qm(Q, bp), QMM(Q, a, bp, h))

# Exported: the measure's first part falls by Q, the fuel by one
def FUELA(+Q: Nat, +A: Nat, +A2: Nat, +Y: Nat, +Pf: Nat, +h1: {Nat.is_lt(Nat.add(Q, A2), 1n+A) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(A, Y), Nat.add(Q, Pf)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(A2, Y), Pf) == True{} : Bool}:
  +s2 = Nt.lelt(Nat.add(Nat.add(Q, A2), Y), Nat.add(A, Y), Nat.add(Q, Pf), Nt.add.le.l(Nat.add(Q, A2), A, Y, h1), h2)
  +s3 = Wf.RWL(Nat.add(Q, Nat.add(A2, Y)), Nat.add(Nat.add(Q, A2), Y), Nat.add(Q, Pf), True{}, Equal.sym(Nat, Nat.add(Nat.add(Q, A2), Y), Nat.add(Q, Nat.add(A2, Y)), Arr.C4.Nat.add_assoc(Q, A2, Y)), s2)
  Equal.trans(Bool, Nat.is_lt(Nat.add(A2, Y), Pf), Nat.is_lt(Nat.add(Q, Nat.add(A2, Y)), Nat.add(Q, Pf)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Q, Nat.add(A2, Y)), Nat.add(Q, Pf)), Nat.is_lt(Nat.add(A2, Y), Pf), ADDLT(Q, Nat.add(A2, Y), Pf)), s3)

# Exported: the measure's second part falls by Q, the fuel by one
def FUELB(+Q: Nat, +A: Nat, +Y: Nat, +Y2: Nat, +Pf: Nat, +h1: {Nat.is_lt(Nat.add(Q, Y2), 1n+Y) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(A, Y), Nat.add(Q, Pf)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(A, Y2), Pf) == True{} : Bool}:
  +eC = Equal.trans(Nat, Nat.add(Q, Nat.add(A, Y2)), Nat.add(Nat.add(Q, A), Y2), Nat.add(A, Nat.add(Q, Y2)), Equal.sym(Nat, Nat.add(Nat.add(Q, A), Y2), Nat.add(Q, Nat.add(A, Y2)), Arr.C4.Nat.add_assoc(Q, A, Y2)),
    Equal.trans(Nat, Nat.add(Nat.add(Q, A), Y2), Nat.add(Nat.add(A, Q), Y2), Nat.add(A, Nat.add(Q, Y2)), Equal.cong(Nat, Nat, v => Nat.add(v, Y2), Nat.add(Q, A), Nat.add(A, Q), Arr.C4.Nat.add_comm(Q, A)), Arr.C4.Nat.add_assoc(A, Q, Y2)))
  +s1 = Nt.le.rw(Nat.add(Q, Nat.add(A, Y2)), Nat.add(A, Nat.add(Q, Y2)), Nat.add(A, Y), eC, Nt.add.le.r(A, Nat.add(Q, Y2), Y, h1))
  +s2 = Nt.lelt(Nat.add(Q, Nat.add(A, Y2)), Nat.add(A, Y), Nat.add(Q, Pf), s1, h2)
  Equal.trans(Bool, Nat.is_lt(Nat.add(A, Y2), Pf), Nat.is_lt(Nat.add(Q, Nat.add(A, Y2)), Nat.add(Q, Pf)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Q, Nat.add(A, Y2)), Nat.add(Q, Pf)), Nat.is_lt(Nat.add(A, Y2), Pf), ADDLT(Q, Nat.add(A, Y2), Pf)), s2)

# Exported: Q <= D <= Y: Q + (Y - D) <= Y
def SUBQ(+Y: Nat, +D: Nat, +Q: Nat, +hDY: {Nat.is_lt(Y, D) == False{} : Bool}, +hQD: {Nat.is_lt(D, Q) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Q, Nat.sub(Y, D)), 1n+Y) == True{} : Bool}:
  Nt.le.rwb(Nat.add(Q, Nat.sub(Y, D)), Nat.add(D, Nat.sub(Y, D)), Y, DM.add_sub(D, Y, hDY), Nt.add.le.l(Q, D, Nat.sub(Y, D), Nt.nlt.le(Q, D, hQD)))

# Exported: G + Y = Y0 + (O + G): O <= Y
def OSY(+G: Nat, +Y: Nat, +Y0: Nat, +O: Nat, +h: {Nat.add(G, Y) == Nat.add(Y0, Nat.add(O, G)) : Nat}) -> {Nat.is_lt(O, 1n+Y) == True{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.add(Y0, Nat.add(O, G)), Nat.add(Nat.add(Y0, O), G), Nat.add(G, Nat.add(Y0, O)), Equal.sym(Nat, Nat.add(Nat.add(Y0, O), G), Nat.add(Y0, Nat.add(O, G)), Arr.C4.Nat.add_assoc(Y0, O, G)), Arr.C4.Nat.add_comm(Nat.add(Y0, O), G))
  +eY = Wn.CANL(G, Y, Nat.add(Y0, O), Equal.trans(Nat, Nat.add(G, Y), Nat.add(Y0, Nat.add(O, G)), Nat.add(G, Nat.add(Y0, O)), h, e1))
  Nt.le.rwb(O, Nat.add(Y0, O), Y, Equal.sym(Nat, Y, Nat.add(Y0, O), eY), Nt.le.addl(Y0, O))
