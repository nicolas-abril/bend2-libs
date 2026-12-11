# Step 5 of PROOF-PLAN.md's "Streaming", window_complete: the drive's
# first state (Wd.run's DQ) has wdv's invariant DI with the fuel given, so
# DRV ends it ok. MODE reads inputs_ok: the whole input in one window
# (w = False, at its end) or windows of cin = Bd(d) bytes (w = True); EZ,
# the first snapshot is W.start's state; INV0, the model before the first
# block (cs14's derivation of an Inflate); VIEW, the input's view is the
# stream then T (the pad, the tail's bytes, 16 zero bytes).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../SPEC.bend as Sp
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./hblock.bend as Hb
import ./hb1.bend as Hb1
import ./outbuf.bend as Ob
import ./wmodel.bend as Wm
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./wstep.bend as Ws
import ./wdrv.bend as Wdr
import ./wfill.bend as Wf
import ./wu64.bend as Wu
import ../../u64/u64.bend as U64
import ./wend.bend as Wn
import ./wacc.bend as Wc
import ./wdv.bend as Wv
import ./wlim.bend as Wl
import ./topa.bend as Ta
import ./dts.bend as Ds
import ./cs1.bend as C1
import ./cs11.bend as C11
import ./cs12.bend as C12
import ./cs13.bend as C13
import ./cs14.bend as C14
import ./hufflens.bend as Hl
import ./hft.bend as Ht
import ./hfix.bend as Hx
import ../wdrive.bend as Wd
import ../deflate.bend as D
import ../window.bend as W
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Small facts
# -----------

def DROP0(l: List<&2, U32>) -> {List.drop(&2, U32, l, 0n) == l : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def TKL(l: List<&2, U32>, a: Nat) -> {Nat.is_lt(Pk.lenn(List.take(&2, U32, l, a)), 1n+a) == True{} : Bool}:
  match l a:
    case Nil{} a:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      TKL(t, p)

def TKD(l: List<&2, U32>, a: Nat) -> {Nat.add(Pk.lenn(List.take(&2, U32, l, a)), Pk.lenn(List.drop(&2, U32, l, a))) == Pk.lenn(l) : Nat}:
  match l a:
    case Nil{} a:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Pk.lenn(List.take(&2, U32, t, p)), Pk.lenn(List.drop(&2, U32, t, p))), Pk.lenn(t), TKD(t, p))

def ANDF(a: Bool, +b: Bool, +hb: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      {==}

def UP1(e: Nat) -> {Nat.is_lt(1n, 1n+Arr.C4.Nat.up(e, 1n)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(1n, Arr.C4.Nat.up(p, 1n), Nat.double(Arr.C4.Nat.up(p, 1n)), UP1(p), Nt.LE2(Arr.C4.Nat.up(p, 1n)))

def UPLE(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), 1n+Arr.C4.Nat.up(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      Nt.DM(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b), UPLE(p, a, b, h))

def UP2(+k: Nat) -> {Arr.C4.Nat.up(2n+k, 1n) == Nat.double(Nat.double(Arr.C4.Nat.up(k, 1n))) : Nat}:
  {==}

def P2S(+k: Nat) -> {Ob.dd(S.p2(k)) == S.p2(2n+k) : Nat}:
  {==}

# 64 <= X: X + 64 < 4 X
def A64(+X: Nat, +h: {Nat.is_lt(64n, 1n+X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 64n), Nat.double(Nat.double(X))) == True{} : Bool}:
  +h0 = Nt.LTLE(0n, 64n, X, {==}, h)
  +hd = Nt.LTLE(0n, X, Nat.double(X), h0, Nt.LE2(X))
  +hle = Nt.le.rwb(Nat.add(X, 64n), Nat.add(X, X), Nat.double(X), Equal.sym(Nat, Nat.double(X), Nat.add(X, X), Nt.dbl.add(X)), Nt.add.le.r(X, 64n, X, h))
  Nt.lt.s.dbl(Nat.add(X, 64n), Nat.double(X), hle, hd)

# Exported: X <= 2^30: X + 64 < 2^32
def U64(+X: Nat, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(30n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 = Wf.RWR(Nat.add(Arr.C4.Nat.up(30n, 1n), 64n), Arr.C4.Nat.up(32n, 1n), Nat.double(Nat.double(Arr.C4.Nat.up(30n, 1n))), True{}, UP2(30n), A64(Arr.C4.Nat.up(30n, 1n), Nt.le.trans(64n, Arr.C4.Nat.up(6n, 1n), Arr.C4.Nat.up(30n, 1n), {==}, Wf.RWR(Arr.C4.Nat.up(6n, 1n), 1n+Arr.C4.Nat.up(30n, 1n), 1n+Arr.C4.Nat.up(6n, Arr.C4.Nat.up(24n, 1n)), True{}, Equal.cong(Nat, Nat, y => 1n+y, Arr.C4.Nat.up(30n, 1n), Arr.C4.Nat.up(6n, Arr.C4.Nat.up(24n, 1n)), Equal.trans(Nat, Arr.C4.Nat.up(30n, 1n), Arr.C4.Nat.up(Nat.add(6n, 24n), 1n), Arr.C4.Nat.up(6n, Arr.C4.Nat.up(24n, 1n)), Equal.cong(Nat, Nat, k => Arr.C4.Nat.up(k, 1n), 30n, Nat.add(6n, 24n), {==}), Equal.sym(Nat, Arr.C4.Nat.up(6n, Arr.C4.Nat.up(24n, 1n)), Arr.C4.Nat.up(Nat.add(6n, 24n), 1n), Nt.upa(6n, 24n, 1n)))), UPLE(6n, 1n, Arr.C4.Nat.up(24n, 1n), UP1(24n))))))
  Nt.lelt(Nat.add(X, 64n), Nat.add(Arr.C4.Nat.up(30n, 1n), 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(X, Arr.C4.Nat.up(30n, 1n), 64n, Wf.RWR(X, 1n+Arr.C4.Nat.up(30n, 1n), 1n+Arr.AR.P2(30n), True{}, Equal.cong(Nat, Nat, y => 1n+y, Arr.C4.Nat.up(30n, 1n), Arr.AR.P2(30n), Equal.sym(Nat, Arr.AR.P2(30n), Arr.C4.Nat.up(30n, 1n), Wl.P2U(30n))), hX)), h1)

def LTI(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      LTI(p)

def LEL(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      match b:
        case 0n:
          Nt.clash.ft({Nat.is_lt(1n+p, 1n+0n) == True{} : Bool}, h)
        case 1n+(+q):
          LEL(p, q, h)

def ULT(+a: U32, +b: U32) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == U32.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

def ULE(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}:
  Nt.ge.lt(U32.to_nat(b), U32.to_nat(a), Wc.NOTT(Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), U32.is_le(a, b), True{}, Equal.sym(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Arr.BP.U.le(a, b)), h)))

def SHC(+x: U32, j: Nat) -> {U32.shln(U32.shl(x), j) == U32.shl(U32.shln(x, j)) : U32}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(U32, U32, y => U32.shl(y), U32.shln(U32.shl(x), p), U32.shl(U32.shln(x, p)), SHC(x, p))

def SHL4(+d: Nat) -> {U32.shln(4, d) == U32.shln(1, 2n+d) : U32}:
  Equal.trans(U32, U32.shln(4, d), U32.shl(U32.shln(U32.shl(1), d)), U32.shln(1, 2n+d), SHC(U32.shl(1), d),
    Equal.cong(U32, U32, y => U32.shl(y), U32.shln(U32.shl(1), d), U32.shl(U32.shln(1, d)), SHC(1, d)))

# Exported: 4 << d is Bd(d) (2 + d < 32)
def TN4(+d: Nat, +h: {Nat.is_lt(2n+d, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(4, d)) == Lk.Bd(d) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shln(4, d)), U32.to_nat(U32.shln(1, 2n+d)), Lk.Bd(d), Equal.cong(U32, Nat, u => U32.to_nat(u), U32.shln(4, d), U32.shln(1, 2n+d), SHL4(d)),
    Equal.trans(Nat, U32.to_nat(U32.shln(1, 2n+d)), Arr.AR.P2(2n+d), Lk.Bd(d), Ht.pwv(2n+d, h), Equal.sym(Nat, Lk.Bd(d), Arr.AR.P2(2n+d), Wl.BDP(d))))

def UPA(e: Nat, +a: Nat) -> {Nat.is_lt(a, 1n+Arr.C4.Nat.up(e, a)) == True{} : Bool}:
  match e:
    case 0n:
      Lk.lt.self(a)
    case 1n+(+p):
      Nt.le.trans(a, Arr.C4.Nat.up(p, a), Nat.double(Arr.C4.Nat.up(p, a)), UPA(p, a), Nt.LE2(Arr.C4.Nat.up(p, a)))

def UPG(k: Nat, d: Nat, +h: {Nat.is_lt(k, 1n+d) == True{} : Bool}, +a: Nat) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), 1n+Arr.C4.Nat.up(d, a)) == True{} : Bool}:
  match k:
    case 0n:
      UPA(d, a)
    case 1n+(+p):
      match d:
        case 0n:
          Nt.clash.ft({Nat.is_lt(Arr.C4.Nat.up(1n+p, a), 1n+Arr.C4.Nat.up(0n, a)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Wc.NL0(p)), h))
        case 1n+(+q):
          Nt.DM(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(q, a), UPG(p, q, h, a))

# Exported: 9 < d: 1045 <= Bd(d)
def BDG(+d: Nat, +h: {Nat.is_lt(9n, d) == True{} : Bool}) -> {Nat.is_lt(1045n, 1n+Lk.Bd(d)) == True{} : Bool}:
  Nt.le.trans(1045n, Arr.C4.Nat.up(10n, 4n), Lk.Bd(d), {==}, Nt.le.rwb(Arr.C4.Nat.up(10n, 4n), Arr.C4.Nat.up(d, 4n), Lk.Bd(d), Equal.sym(Nat, Lk.Bd(d), Arr.C4.Nat.up(d, 4n), Lk.Bd4(d)), UPG(10n, d, h, 4n)))

def LT29(+d: Nat, +h: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(d, 32n) == True{} : Bool}:
  Nt.lt.succ(d, 31n, Nt.lt.succ(d, 30n, Nt.lt.succ(d, 29n, h)))

def LT29b(+d: Nat, +h: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(2n+d, 32n) == True{} : Bool}:
  Nt.lt.succ(d, 29n, h)

# ew(eof, N) < B when 17 + N <= B
def EWL(e: Bool, +N: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(17n, N), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Wr.ew(16n, e, N), B) == True{} : Bool}:
  match e:
    case True{}:
      Wf.RWL(Nat.add(N, 16n), Nat.add(16n, N), B, True{}, Arr.C4.Nat.add_comm(N, 16n), h)
    case False{}:
      Nt.lelt(N, Nat.add(16n, N), B, Nt.le.addl(16n, N), h)

# The first input window's size k = pick(c, |z|, cin - 17)
# -------------------------------------------------------

def KA(+z: List<&2, U32>, +cin: U32, c: Bool, +hc: {c == True{} : Bool}) -> {Wd.pick(c, BL.len(z), (cin - 17 : U32)) == BL.len(z) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({Wd.pick(False{}, BL.len(z), (cin - 17 : U32)) == BL.len(z) : U32}, hc)

def AN(+z: List<&2, U32>, +cin: U32, +c: Bool, +hc: {c == True{} : Bool}, +hL: {U32.to_nat(BL.len(z)) == Pk.lenn(z) : Nat}) -> {U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32))) == Pk.lenn(z) : Nat}:
  Equal.trans(Nat, U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32))), U32.to_nat(BL.len(z)), Pk.lenn(z), Equal.cong(U32, Nat, u => U32.to_nat(u), Wd.pick(c, BL.len(z), (cin - 17 : U32)), BL.len(z), KA(z, cin, c, hc)), hL)

# Exported: the whole input: k = |z| is all of it
def AZ(+z: List<&2, U32>, +cin: U32, +c: Bool, +hc: {c == True{} : Bool}, +hL: {U32.to_nat(BL.len(z)) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32)))) == False{} : Bool}:
  Wf.RWR(Pk.lenn(z), U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32))), Pk.lenn(z), False{}, AN(z, cin, c, hc, hL), LTI(Pk.lenn(z)))

def AE(+z: List<&2, U32>, +cin: U32, +c: Bool, +hc: {c == True{} : Bool}) -> {U32.is_eq(Wd.pick(c, BL.len(z), (cin - 17 : U32)), BL.len(z)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Wd.pick(c, BL.len(z), (cin - 17 : U32)), BL.len(z)), U32.is_eq(BL.len(z), BL.len(z)), True{}, Equal.cong(U32, Bool, u => U32.is_eq(u, BL.len(z)), Wd.pick(c, BL.len(z), (cin - 17 : U32)), BL.len(z), KA(z, cin, c, hc)), Nt.ueqr(BL.len(z)))

def A17(+z: List<&2, U32>, +cin: U32, +c: Bool, +hc: {c == True{} : Bool}, +hL: {U32.to_nat(BL.len(z)) == Pk.lenn(z) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hz64: {Nat.is_lt(Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h3: {U32.is_le((BL.len(z) + 17 : U32), U32.shln(4, d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(17n, U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32)))), 1n+Lk.Bd(d)) == True{} : Bool}:
  +L = Pk.lenn(z)
  +hov = Wf.RWL(Nat.add(U32.to_nat(BL.len(z)), U32.to_nat(17)), Nat.add(L, 17n), Arr.C4.Nat.up(32n, 1n), True{}, Equal.cong(Nat, Nat, x => Nat.add(x, 17n), U32.to_nat(BL.len(z)), L, hL), Nt.lelt(Nat.add(L, 17n), Nat.add(L, 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(L, 17n, 64n, {==}), hz64))
  +e1 = Equal.trans(Nat, U32.to_nat((BL.len(z) + 17 : U32)), Nat.add(U32.to_nat(BL.len(z)), U32.to_nat(17)), Nat.add(17n, L), Arr.BP.U.add(BL.len(z), 17, hov),
    Equal.trans(Nat, Nat.add(U32.to_nat(BL.len(z)), 17n), Nat.add(L, 17n), Nat.add(17n, L), Equal.cong(Nat, Nat, x => Nat.add(x, 17n), U32.to_nat(BL.len(z)), L, hL), Arr.C4.Nat.add_comm(L, 17n)))
  +hu = Nt.le.rwb(Nat.add(17n, L), U32.to_nat(U32.shln(4, d)), Lk.Bd(d), TN4(d, h2), Nt.le.rw(Nat.add(17n, L), U32.to_nat((BL.len(z) + 17 : U32)), U32.to_nat(U32.shln(4, d)), Equal.sym(Nat, U32.to_nat((BL.len(z) + 17 : U32)), Nat.add(17n, L), e1), ULE((BL.len(z) + 17 : U32), U32.shln(4, d), h3)))
  Wf.RWL(Nat.add(17n, U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32)))), Nat.add(17n, L), 1n+Lk.Bd(d), True{}, Equal.cong(Nat, Nat, x => Nat.add(17n, x), U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32))), L, AN(z, cin, c, hc, hL)), hu)

# Exported: windows of cin = Bd(d) bytes
def BCN(+cin: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h3: {U32.is_eq(cin, U32.shln(4, d)) == True{} : Bool}) -> {U32.to_nat(cin) == Lk.Bd(d) : Nat}:
  Equal.trans(Nat, U32.to_nat(cin), U32.to_nat(U32.shln(4, d)), Lk.Bd(d), Pk.eq.true(U32.to_nat(cin), U32.to_nat(U32.shln(4, d)), Hl.u.eq(cin, U32.shln(4, d), h3)), TN4(d, h2))

def B17L(+Cn: Nat, +h1045: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}) -> {Nat.is_lt(Cn, 17n) == False{} : Bool}:
  Nt.le.nlt(17n, Cn, Nt.le.trans(17n, 1045n, Cn, {==}, h1045))

def BM17(+cin: U32, +Cn: Nat, +hC: {U32.to_nat(cin) == Cn : Nat}, +h1045: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}) -> {U32.to_nat((cin - 17 : U32)) == Nat.sub(Cn, 17n) : Nat}:
  Equal.trans(Nat, U32.to_nat((cin - 17 : U32)), Nat.sub(U32.to_nat(cin), U32.to_nat(17)), Nat.sub(Cn, 17n), Arr.BP.U.sub(cin, 17, Wf.RWL(U32.to_nat(cin), Cn, 17n, False{}, hC, B17L(Cn, h1045))),
    Equal.cong(Nat, Nat, x => Nat.sub(x, 17n), U32.to_nat(cin), Cn, hC))

def BS17(+Cn: Nat, +h1045: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}) -> {Nat.add(17n, Nat.sub(Cn, 17n)) == Cn : Nat}:
  DM.add_sub(17n, Cn, B17L(Cn, h1045))

def KB17(c: Bool, +z: List<&2, U32>, +cin: U32, +hc: {U32.is_lt(BL.len(z), (cin - 17 : U32)) == c : Bool}, +Cn: Nat, +hC: {U32.to_nat(cin) == Cn : Nat}, +h1045: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}) -> {Nat.is_lt(Nat.add(17n, U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32)))), 1n+Cn) == True{} : Bool}:
  match c:
    case True{}:
      +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(BL.len(z)), U32.to_nat((cin - 17 : U32))), U32.is_lt(BL.len(z), (cin - 17 : U32)), True{}, ULT(BL.len(z), (cin - 17 : U32)), hc)
      +h1 = Wf.RWR(U32.to_nat(BL.len(z)), Nat.sub(Cn, 17n), U32.to_nat((cin - 17 : U32)), True{}, Equal.sym(Nat, U32.to_nat((cin - 17 : U32)), Nat.sub(Cn, 17n), BM17(cin, Cn, hC, h1045)), hlt)
      +h2 = Nt.lt.addl(17n, U32.to_nat(BL.len(z)), Nat.sub(Cn, 17n), h1)
      Nt.lt.succ(Nat.add(17n, U32.to_nat(BL.len(z))), Cn, Wf.RWR(Nat.add(17n, U32.to_nat(BL.len(z))), Cn, Nat.add(17n, Nat.sub(Cn, 17n)), True{}, Equal.sym(Nat, Nat.add(17n, Nat.sub(Cn, 17n)), Cn, BS17(Cn, h1045)), h2))
    case False{}:
      Wf.RWL(Nat.add(17n, U32.to_nat((cin - 17 : U32))), Nat.add(17n, Nat.sub(Cn, 17n)), 1n+Cn, True{}, Equal.cong(Nat, Nat, x => Nat.add(17n, x), U32.to_nat((cin - 17 : U32)), Nat.sub(Cn, 17n), BM17(cin, Cn, hC, h1045)),
        Wf.RWL(Nat.add(17n, Nat.sub(Cn, 17n)), Cn, 1n+Cn, True{}, BS17(Cn, h1045), Lk.lt.self(Cn)))

def KBZ(c: Bool, +z: List<&2, U32>, +cin: U32, +hc: {U32.is_lt(BL.len(z), (cin - 17 : U32)) == c : Bool}, +hL: {U32.to_nat(BL.len(z)) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U32.to_nat(Wd.pick(c, BL.len(z), (cin - 17 : U32)))) == False{} : Bool}:
  match c:
    case True{}:
      Wf.RWR(Pk.lenn(z), U32.to_nat(BL.len(z)), Pk.lenn(z), False{}, hL, LTI(Pk.lenn(z)))
    case False{}:
      Wf.RWL(Pk.lenn(z), U32.to_nat(BL.len(z)), U32.to_nat((cin - 17 : U32)), False{}, Equal.sym(Nat, U32.to_nat(BL.len(z)), Pk.lenn(z), hL), Equal.trans(Bool, Nat.is_lt(U32.to_nat(BL.len(z)), U32.to_nat((cin - 17 : U32))), U32.is_lt(BL.len(z), (cin - 17 : U32)), False{}, ULT(BL.len(z), (cin - 17 : U32)), hc))

# The first input window over U64 sizes: k = clamp(n, cin - 17), n = |z|
# -----------------------------------------------------------------------

def KN(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}) -> {U32.to_nat(U64.clamp(zn, (cin - 17 : U32))) == Nat.min(L, U32.to_nat((cin - 17 : U32))) : Nat}:
  Wu.CLAMP(zn, (cin - 17 : U32), L, hzn)

# Exported: k <= |z|
def KZ(+z: List<&2, U32>, +zn: U64.U64, +cin: U32, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U32.to_nat(U64.clamp(zn, (cin - 17 : U32)))) == False{} : Bool}:
  +L = Pk.lenn(z)
  +Rn = U32.to_nat((cin - 17 : U32))
  Wf.RWR(L, U32.to_nat(U64.clamp(zn, (cin - 17 : U32))), Nat.min(L, Rn), False{}, KN(zn, cin, L, hzn), Nt.le.nlt(Nat.min(L, Rn), L, Wu.MINA(L, Rn)))

# Exported: windows of Cn = cin bytes: 17 + k <= Cn
def K17W(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +Cn: Nat, +hC: {U32.to_nat(cin) == Cn : Nat}, +h1045: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}) -> {Nat.is_lt(Nat.add(17n, U32.to_nat(U64.clamp(zn, (cin - 17 : U32)))), 1n+Cn) == True{} : Bool}:
  +Rn = U32.to_nat((cin - 17 : U32))
  +N = U32.to_nat(U64.clamp(zn, (cin - 17 : U32)))
  +hN = Wf.RWL(N, Nat.min(L, Rn), 1n+Rn, True{}, KN(zn, cin, L, hzn), Wu.MINB(L, Rn))
  +e = Equal.trans(Nat, Nat.add(17n, Rn), Nat.add(17n, Nat.sub(Cn, 17n)), Cn, Equal.cong(Nat, Nat, x => Nat.add(17n, x), Rn, Nat.sub(Cn, 17n), BM17(cin, Cn, hC, h1045)), BS17(Cn, h1045))
  Nt.le.rwb(Nat.add(17n, N), Nat.add(17n, Rn), Cn, e, Nt.add.le.r(17n, N, Rn, hN))

# the whole input: |z| < cin - 17
def WLT(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 17 : U32))) == True{} : Bool}) -> {Nat.is_lt(L, U32.to_nat((cin - 17 : U32))) == True{} : Bool}:
  +R = (cin - 17 : U32)
  Equal.trans(Bool, Nat.is_lt(L, U32.to_nat(R)), U64.lt(zn, U64.from_u32(R)), True{}, Equal.sym(Bool, U64.lt(zn, U64.from_u32(R)), Nat.is_lt(L, U32.to_nat(R)), Wu.LT(zn, U64.from_u32(R), L, U32.to_nat(R), hzn, Wu.FROM32(R))), hl)

# k = |z|
def WN(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 17 : U32))) == True{} : Bool}) -> {U32.to_nat(U64.clamp(zn, (cin - 17 : U32))) == L : Nat}:
  Equal.trans(Nat, U32.to_nat(U64.clamp(zn, (cin - 17 : U32))), Nat.min(L, U32.to_nat((cin - 17 : U32))), L, KN(zn, cin, L, hzn), Wu.MINL(L, U32.to_nat((cin - 17 : U32)), WLT(zn, cin, L, hzn, hl)))

# Exported: the whole input: the first window holds all of it
def WEOF(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 17 : U32))) == True{} : Bool}) -> {U64.eq(U64.from_u32(U64.clamp(zn, (cin - 17 : U32))), zn) == True{} : Bool}:
  +k = U64.clamp(zn, (cin - 17 : U32))
  Equal.trans(Bool, U64.eq(U64.from_u32(k), zn), Nat.is_eq(U32.to_nat(k), L), True{}, Wu.EQ(U64.from_u32(k), zn, U32.to_nat(k), L, Wu.FROM32(k), hzn), Wc.NEQ(U32.to_nat(k), L, L, WN(zn, cin, L, hzn, hl), {==}))

# Exported: the whole input: 17 + k <= Bd(d)
def A17W(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 17 : U32))) == True{} : Bool}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +h3: {U64.le(U64.add_u32(zn, 17), U64.from_u32(U32.shln(4, d))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(17n, U32.to_nat(U64.clamp(zn, (cin - 17 : U32)))), 1n+Lk.Bd(d)) == True{} : Bool}:
  +X = Nat.add(L, U32.to_nat(17))
  +hY = Equal.trans(Nat, U64.to_nat(U64.from_u32(U32.shln(4, d))), U32.to_nat(U32.shln(4, d)), Lk.Bd(d), Wu.FROM32(U32.shln(4, d)), TN4(d, h2))
  +hle = Equal.trans(Bool, Nat.is_le(X, Lk.Bd(d)), U64.le(U64.add_u32(zn, 17), U64.from_u32(U32.shln(4, d))), True{},
    Equal.sym(Bool, U64.le(U64.add_u32(zn, 17), U64.from_u32(U32.shln(4, d))), Nat.is_le(X, Lk.Bd(d)), Wu.LE(U64.add_u32(zn, 17), U64.from_u32(U32.shln(4, d)), X, Lk.Bd(d), Wu.ADDS(zn, 17, L, hzn, (cin - 17 : U32), WLT(zn, cin, L, hzn, hl)), hY)), h3)
  +hu = Wf.RWL(Nat.add(17n, L), Nat.add(L, 17n), 1n+Lk.Bd(d), True{}, Arr.C4.Nat.add_comm(17n, L), LEL(Nat.add(L, 17n), Lk.Bd(d), hle))
  Wf.RWL(Nat.add(17n, U32.to_nat(U64.clamp(zn, (cin - 17 : U32)))), Nat.add(17n, L), 1n+Lk.Bd(d), True{}, Equal.cong(Nat, Nat, x => Nat.add(17n, x), U32.to_nat(U64.clamp(zn, (cin - 17 : U32))), L, WN(zn, cin, L, hzn, hl)), hu)

def UPS(+k: Nat) -> {Arr.C4.Nat.up(1n+k, 1n) == Nat.double(Arr.C4.Nat.up(k, 1n)) : Nat}:
  {==}

# Exported: Bd(d) + 64 < 2^32 for d < 29 (Bd(d) < 2^31)
def B64(+d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Lk.Bd(d), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Lk.Bd(d)
  +Y = Arr.C4.Nat.up(31n, 1n)
  +hX = Lk.Bd.ltk(d, 31n, hd29)
  +h64 = Nt.le.trans(64n, Arr.C4.Nat.up(6n, 1n), Y, {==}, Wf.RWR(Arr.C4.Nat.up(6n, 1n), 1n+Y, 1n+Arr.C4.Nat.up(6n, Arr.C4.Nat.up(25n, 1n)), True{}, Equal.cong(Nat, Nat, y => 1n+y, Y, Arr.C4.Nat.up(6n, Arr.C4.Nat.up(25n, 1n)), Equal.trans(Nat, Y, Arr.C4.Nat.up(Nat.add(6n, 25n), 1n), Arr.C4.Nat.up(6n, Arr.C4.Nat.up(25n, 1n)), Equal.cong(Nat, Nat, k => Arr.C4.Nat.up(k, 1n), 31n, Nat.add(6n, 25n), {==}), Equal.sym(Nat, Arr.C4.Nat.up(6n, Arr.C4.Nat.up(25n, 1n)), Arr.C4.Nat.up(Nat.add(6n, 25n), 1n), Nt.upa(6n, 25n, 1n)))), UPLE(6n, 1n, Arr.C4.Nat.up(25n, 1n), UP1(25n))))
  +s1 = Nt.lelt(Nat.add(X, 64n), Nat.add(X, Y), Nat.add(Y, Y), Nt.add.le.r(X, 64n, Y, h64), Wf.RWL(Nat.add(X, Y), Nat.add(Y, X), Nat.add(Y, Y), True{}, Arr.C4.Nat.add_comm(X, Y), Nt.lt.addl(Y, X, Y, hX)))
  Wf.RWR(Nat.add(X, 64n), Arr.C4.Nat.up(32n, 1n), Nat.add(Y, Y), True{}, Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), Nat.double(Y), Nat.add(Y, Y), UPS(31n), Nt.dbl.add(Y)), s1)
