# Soundness S5, the Huffman codes slice (PROOF-PLAN xsd 28): one slice from a live
# state of the drive (s5j's JW), then the run with fuel q and the drive
# said done, gives RT at the state, from RT at the state after the slice
# (ih: the run's recursion) and s5bk's steps back.
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./topa.bend as Ta
import ./hb1.bend as Hb1
import ./wstep.bend as Ws
import ./wdrv.bend as Wdr
import ./wfill.bend as Wf
import ./wdv.bend as Wdv
import ./weof.bend as We
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./wout.bend as Wo
import ./wget.bend as Wg
import ./s5rest.bend as S5r
import ./s5bk.bend as Bk
import ./stream.bend as St
import ./whuf.bend as Wh
import ./s5j.bend as J
import ./s5sh.bend as Sh
import ./s5hd.bend as Hdr
import ./wview.bend as Wv
import ./s5sd.bend as Sd
import ./wmodel.bend as Wm
import ./wend.bend as Wen
import ./wu64.bend as Wu
import ./s5fin.bend as S5f
import ./s5end.bend as S5e
import ./s5h.bend as S5h
import ./cs2.bend as C2
import ./fviewc.bend as Fc
import ./fwalk.bend as Fwk
import ./floopc.bend as Flc
import ./floop.bend as Flp
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ./sf4.bend as F4
import ./sf5.bend as F5
import ./sf5c.bend as Sf5c
import ./wbud.bend as Wb
import ./wcodes.bend as Wc
import ./wratio.bend as Wra
import ../fast.bend as F
import ./s5tr.bend as Tr
import ./sv6.bend as V6
import ./sh1.bend as Sh1
import ./sh3.bend as Sh3
import ./sh4.bend as Sh4
import ./fhd.bend as Fh
import ./wdyn.bend as Wdy
import ./wslice.bend as Wsl
import ./fcall.bend as Fcl
import ./decoder.bend as Dc
import ./dsz.bend as Z
import ./header.bend as Hh
import ./hdyn.bend as Hd
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./stored.bend as So
import ./fview.bend as Fv
import ../wdrive.bend as Wd
import ../window.bend as W
import ../deflate.bend as D
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk


# Small facts
# -----------

# W48 and R258 in closed form
def W48E(K: Nat) -> {F4.W48(K) == Nat.add(Nat.mul(K, 48n), 128n) : Nat}:
  match K:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.add(48n, F4.W48(q)), Nat.add(48n, Nat.add(Nat.mul(q, 48n), 128n)), Nat.add(Nat.add(48n, Nat.mul(q, 48n)), 128n),
        Equal.cong(Nat, Nat, x => Nat.add(48n, x), F4.W48(q), Nat.add(Nat.mul(q, 48n), 128n), W48E(q)),
        Equal.sym(Nat, Nat.add(Nat.add(48n, Nat.mul(q, 48n)), 128n), Nat.add(48n, Nat.add(Nat.mul(q, 48n), 128n)), Arr.C4.Nat.add_assoc(48n, Nat.mul(q, 48n), 128n)))

def R258E(K: Nat) -> {F4.R258(K) == Nat.mul(K, 258n) : Nat}:
  match K:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => Nat.add(258n, x), F4.R258(q), Nat.mul(q, 258n), R258E(q))

# (N + a) - (N + b) = a - b
def SADDL(N: Nat, +a: Nat, +b: Nat) -> {Nat.sub(Nat.add(N, a), Nat.add(N, b)) == Nat.sub(a, b) : Nat}:
  match N:
    case 0n:
      {==}
    case 1n+(+M):
      SADDL(M, a, b)

# P + 64 <= k: 64 <= k - P
def SUBK(k: Nat, P: Nat, +h: {Nat.is_lt(Nat.add(P, 64n), 1n+k) == True{} : Bool}) -> {Nat.is_lt(64n, 1n+Nat.sub(k, P)) == True{} : Bool}:
  match k P:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(64n, 1n+Nat.sub(0n, 0n)) == True{} : Bool}, h)
    case 0n 1n+(+p):
      Nt.clash.ft({Nat.is_lt(64n, 1n+Nat.sub(0n, 1n+p)) == True{} : Bool}, Sd.NL1(Nat.add(p, 64n), h))
    case 1n+(+a) 0n:
      h
    case 1n+(+a) 1n+(+p):
      SUBK(a, p, h)

# P <= N + 8, 72 <= k: (N - P) + 64 <= (N + k) - P
def SB64(N: Nat, P: Nat, +k: Nat, +hP: {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}, +hk: {Nat.is_lt(72n, 1n+k) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.sub(N, P), 64n), 1n+Nat.sub(Nat.add(N, k), P)) == True{} : Bool}:
  match N P:
    case 0n 0n:
      SUBK(k, 0n, Nt.le.trans(64n, 72n, k, {==}, hk))
    case 0n 1n+(+p):
      SUBK(k, 1n+p, Nt.le.trans(Nat.add(1n+p, 64n), 72n, k, Nt.add.le.l(1n+p, 8n, 64n, hP), hk))
    case 1n+(+a) 0n:
      Nt.add.le.r(1n+a, 64n, k, Nt.le.trans(64n, 72n, k, {==}, hk))
    case 1n+(+a) 1n+(+p):
      SB64(a, p, k, hP, hk)

# the closed numbers
def K16() -> {Nat.is_lt(16n, 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

def K72() -> {Nat.is_lt(72n, 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

def CHK() -> {Nat.is_lt(Nat.mul(Nat.sub(Arr.AR.P2(17n), 8n), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}:
  {==}

def CFK() -> {Nat.is_lt(Nat.mul(Nat.sub(Arr.AR.P2(17n), 8n), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}:
  {==}

def CRK() -> {Nat.is_lt(Nat.add(Fz.N52(4064n), Nat.add(Ffl.N80(4065n), 200n)), 1n+Nat.mul(Nat.sub(Arr.AR.P2(17n), 16n), 8n)) == True{} : Bool}:
  {==}

def C4065() -> {Nat.is_lt(Nat.mul(4065n, 258n), Lk.Bd(18n)) == False{} : Bool}:
  {==}

def K16W(+k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}) -> {Nat.is_lt(16n, 1n+k) == True{} : Bool}:
  Nt.le.rwb(16n, Arr.AR.P2(17n), k, ek, K16())

def K72W(+k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}) -> {Nat.is_lt(72n, 1n+k) == True{} : Bool}:
  Nt.le.rwb(72n, Arr.AR.P2(17n), k, ek, K72())

# a slice's count with 258 K below 2^20 is at most 4064
def K4065.go(c: Bool, +K: Nat, +e: {Nat.is_lt(K, 4065n) == c : Bool}, +h: {Nat.is_lt(Nat.mul(K, 258n), Lk.Bd(18n)) == True{} : Bool}) -> {Nat.is_lt(K, 4065n) == True{} : Bool}:
  match c:
    case True{}:
      e
    case False{}:
      +h1 = Nt.lelt(Nat.mul(4065n, 258n), Nat.mul(K, 258n), Lk.Bd(18n), Wsl.mul.lec(4065n, K, 258n, Nt.nlt.le(4065n, K, e)), h)
      Nt.clash.ft({Nat.is_lt(K, 4065n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.mul(4065n, 258n), Lk.Bd(18n)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.mul(4065n, 258n), Lk.Bd(18n)), False{}, C4065()), h1))

def K4065(+K: Nat, +h: {Nat.is_lt(Nat.mul(K, 258n), Lk.Bd(18n)) == True{} : Bool}) -> {Nat.is_lt(K, 4065n) == True{} : Bool}:
  K4065.go(Nat.is_lt(K, 4065n), K, {==}, h)

# X <= M, M + 15 < B: 15 + X < B
def L15(+X: Nat, +M: Nat, +B: Nat, +h1: {Nat.is_lt(X, 1n+M) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(M, 15n), B) == True{} : Bool}) -> {Nat.is_lt(15n+X, B) == True{} : Bool}:
  Nt.le.lt(Nat.add(15n, X), Nat.add(M, 15n), B, Nt.le.rwb(Nat.add(15n, X), Nat.add(15n, M), Nat.add(M, 15n), Nt.add.comm(15n, M), Nt.add.le.r(15n, X, M, h1)), h2)

# d8 grows
def D8M(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(a), 1n+Ta.d8(b)) == True{} : Bool}:
  +e = Z.add.sub(a, b, Nt.le.nlt(a, b, h))
  Nt.le.rwb(Ta.d8(a), Nat.add(Ta.d8(a), Ta.d8(Nat.sub(b, a))), Ta.d8(b), Equal.trans(Nat, Nat.add(Ta.d8(a), Ta.d8(Nat.sub(b, a))), Ta.d8(Nat.add(a, Nat.sub(b, a))), Ta.d8(b), Equal.sym(Nat, Ta.d8(Nat.add(a, Nat.sub(b, a))), Nat.add(Ta.d8(a), Ta.d8(Nat.sub(b, a))), Ta.d8.add(a, Nat.sub(b, a))), Equal.cong(Nat, Nat, t => Ta.d8(t), Nat.add(a, Nat.sub(b, a)), b, e)),
    Nt.le.addr(Ta.d8(a), Ta.d8(Nat.sub(b, a))))

# the done flag, by fwalk's name
def DDV(v: Wd.Dv) -> {Fwk.dv(v) == J.dd(v) : Bool}:
  match v:
    case Wd.Dv{wins, done, at}:
      {==}

# Budgets
# -------

# n + 8 not below p: p <= N + 8
def P8N(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h8: {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +e0: {U32.is_lt((n + 8 : U32), p) == False{} : Bool}) -> {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}:
  +h0 = Nt.u.nlt((n + 8 : U32), p, e0)
  +eN = Equal.trans(Nat, Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, U32.to_nat(8)), Nat.add(N, 8n), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(8)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, x => Nat.add(N, x), U32.to_nat(8), 8n, Hdr.U8()))
  +h8b = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(8)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), eN), h8)
  +eA = Equal.trans(Nat, U32.to_nat((n + 8 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), Arr.BP.U.add(n, 8, h8b), eN)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), False{}, Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), Nat.add(N, 8n), U32.to_nat((n + 8 : U32)), Equal.sym(Nat, U32.to_nat((n + 8 : U32)), Nat.add(N, 8n), eA)), Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat((n + 8 : U32)), x), P, U32.to_nat(p), Equal.sym(Nat, U32.to_nat(p), P, hp))), h0)
  Nt.nlt.le(P, Nat.add(N, 8n), h1)

# the budget's bytes are within the view: at the input's end its 64
# extra bytes are within the k zero bytes
def BUDE.t(c: Bool, +p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(72n, 1n+k) == True{} : Bool},
    +e: {U32.is_lt((n + 8 : U32), p) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, 0, (We.xv(p, n) + 64 : U32))), 1n+Nat.sub(Nat.add(N, k), P)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +AV = We.xv(p, n)
      +h8 = Nt.le.lt(Nat.add(N, 8n), Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(N, 8n, 64n, {==}), hN64)
      +hP8 = P8N(p, n, P, N, hp, hn, h8, e)
      +hX0 = Wr.BUD(p, n)
      +hX = Nt.le.rwb(U32.to_nat(AV), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, P), Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Nat.sub(N, P), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(p)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, x => Nat.sub(N, x), U32.to_nat(p), P, hp)), hX0)
      +hAN = Nt.le.trans(U32.to_nat(AV), Nat.sub(N, P), N, hX, Sd.SUBL(N, P))
      +hA = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(AV), U32.to_nat(64)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(U32.to_nat(AV), 64n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(U32.to_nat(AV), x), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(64), 64n, Sd.U64c()),
        Nt.le.lt(Nat.add(U32.to_nat(AV), 64n), Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(AV), N, 64n, hAN), hN64))
      +eA = Equal.trans(Nat, U32.to_nat((AV + 64 : U32)), Nat.add(U32.to_nat(AV), U32.to_nat(64)), Nat.add(U32.to_nat(AV), 64n), Arr.BP.U.add(AV, 64, hA), Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(AV), x), U32.to_nat(64), 64n, Sd.U64c()))
      Nt.le.rw(U32.to_nat((AV + 64 : U32)), Nat.add(U32.to_nat(AV), 64n), Nat.sub(Nat.add(N, k), P), eA, Nt.le.trans(Nat.add(U32.to_nat(AV), 64n), Nat.add(Nat.sub(N, P), 64n), Nat.sub(Nat.add(N, k), P), Nt.add.le.l(U32.to_nat(AV), Nat.sub(N, P), 64n, hX), SB64(N, P, k, hP8, hk)))

# Exported: the budget is at most the view's bytes past the reader
def BUDE(eof: Bool, +p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(72n, 1n+k) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(Wh.bud(eof, p, n)), 1n+Nat.sub(Wr.ew(k, eof, N), P)) == True{} : Bool}:
  match eof:
    case True{}:
      BUDE.t(U32.is_lt((n + 8 : U32), p), p, n, P, N, hp, hn, hN64, k, hk, {==})
    case False{}:
      Nt.le.rwb(U32.to_nat(We.xv(p, n)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, P), Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Nat.sub(N, P), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(p)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, x => Nat.sub(N, x), U32.to_nat(p), P, hp)), Wr.BUD(p, n))

# at the input's end a slice with a budget runs only from N + 8 or before
def BUDP.t(c: Bool, +p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h8: {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: {U32.is_lt((n + 8 : U32), p) == c : Bool},
    +h: {Nat.is_lt(0n, U32.to_nat(D.pick(c, 0, (We.xv(p, n) + 64 : U32)))) == True{} : Bool}) -> {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}, h)
    case False{}:
      P8N(p, n, P, N, hp, hn, h8, e)

# the slice's view has 48 K + 128 bits or more (fast.bend's need)
def HRV(+X: List<&2, U32>, +E: Nat, +r: Hb.RS, +K: U32, +b: U32, +hb: {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(K), 6n), 16n), 1n+U32.to_nat(b)) == True{} : Bool}, +hbE: {Nat.is_lt(U32.to_nat(b), 1n+Nat.sub(E, Hb.rP(r))) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Hb.rview(X, E, r)), F4.W48(U32.to_nat(K))) == False{} : Bool}:
  +KN = U32.to_nat(K)
  +A = Nat.mul(Nat.add(Nat.mul(KN, 6n), 16n), 8n)
  +SP = Nat.sub(E, Hb.rP(r))
  +l1 = Equal.trans(Nat, F4.W48(KN), Nat.add(Nat.mul(KN, 48n), 128n), A, W48E(KN), Equal.sym(Nat, A, Nat.add(Nat.mul(KN, 48n), 128n), Wr.e128(KN)))
  +l2 = Wsl.mul.lec(Nat.add(Nat.mul(KN, 6n), 16n), U32.to_nat(b), 8n, hb)
  +l3 = Wsl.mul.lec(U32.to_nat(b), SP, 8n, hbE)
  +l4 = Nt.le.addl(Hb.rC(r), Nat.mul(SP, 8n))
  +l5 = Dc.vw.len(X, E, Hb.rP(r), Hb.rC(r), Hb.rbuf(r))
  Nt.le.nlt(F4.W48(KN), S.blen(Hb.rview(X, E, r)), Nt.le.rw(F4.W48(KN), A, S.blen(Hb.rview(X, E, r)), l1, Nt.le.rwb(A, Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), S.blen(Hb.rview(X, E, r)), Equal.sym(Nat, S.blen(Hb.rview(X, E, r)), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), l5),
    Nt.le.trans(A, Nat.mul(U32.to_nat(b), 8n), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), l2, Nt.le.trans(Nat.mul(U32.to_nat(b), 8n), Nat.mul(SP, 8n), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), l3, l4)))))

# Tokens
# ------

# the output position after the tokens is the history's length
def TSA(ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +os: List<&2, U32>, +pos: U32, +e: Nat, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hw: {Wc.tswl(ts, l1, l2, os) == True{} : Bool},
    +hb: {Nat.is_lt(15n+Pk.lenn(St.tsem(ts, os)), Lk.Bd(e)) == True{} : Bool}) -> {U32.to_nat(Hb.tsa(ts, pos)) == Pk.lenn(St.tsem(ts, os)) : Nat}:
  match ts:
    case Nil{}:
      hP
    case Con{+t, +q}:
      match t:
        case St.TL{+b}:
          +hw2 = Arr.BP.and.r(Hb.tkL(l1, b), Wc.tswl(q, l1, l2, Con{b, os}), hw)
          +hb1 = Hb.le.lt(15n+(1n+Pk.lenn(os)), 15n+Pk.lenn(St.tsem(q, Con{b, os})), Lk.Bd(e), Hb.tsem.ge(q, Con{b, os}), hb)
          TSA(q, l1, l2, Con{b, os}, (pos + 1 : U32), e, h2e, Flp.PS1(os, pos, e, h2e, hP, hb1), hw2, hb)
        case St.TC{+lc, +lx, +dc, +dx}:
          +R = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), os)
          +hw1 = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, os), Wc.tswl(q, l1, l2, R), hw)
          +hw2 = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, os), Wc.tswl(q, l1, l2, R), hw)
          +hb2 = Hb.le.lt(15n+Pk.lenn(R), 15n+Pk.lenn(St.tsem(q, R)), Lk.Bd(e), Hb.tsem.ge(q, R), hb)
          TSA(q, l1, l2, R, (pos + (D.len_base(lc) + lx : U32) : U32), e, h2e, Flp.ATC(l1, l2, lc, lx, dc, dx, os, hw1, e, h2e, hb2, pos, hP), hw2, hb)

# the output after K tokens fits the room the slice had for K
def TSO(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +os: List<&2, U32>, +pos: U32, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hw: {Wc.tswl(ts, l1, l2, os) == True{} : Bool}, +K: Nat, +hk: {Nat.is_lt(Hb.lent(ts), 1n+K) == True{} : Bool}, +lim: U32,
    +hKo: {Nat.is_lt(Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(St.tsem(ts, os)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  +a = Wb.tsem.le(ts, l1, l2, os, hw)
  +b = Nt.add.le.l(Nat.mul(Hb.lent(ts), 258n), Nat.mul(K, 258n), Pk.lenn(os), Wsl.mul.lec(Hb.lent(ts), K, 258n, hk))
  +c = Equal.cong(Nat, Nat, y => Nat.add(Nat.mul(K, 258n), y), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hP))
  Nt.le.trans(Pk.lenn(St.tsem(ts, os)), Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os)), U32.to_nat(lim), a, Nt.le.trans(Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), Pk.lenn(os)), U32.to_nat(lim), b, Nt.le.rw(Nat.add(Nat.mul(K, 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), c, hKo)))
# Views
# -----

# a view's length
def VWD(+X: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32) -> {S.blen(Rd.VW(X, E, P, C, buf)) == Nat.add(C, Ta.d8(Nat.sub(E, P))) : Nat}:
  +G = S.bbits(Rd.seg(Nat.sub(E, P), X, P))
  Equal.trans(Nat, S.blen(Rd.VW(X, E, P, C, buf)), Nat.add(S.blen(S.bitsn(C, buf)), S.blen(G)), Nat.add(C, Ta.d8(Nat.sub(E, P))), RB.app.len(S.bitsn(C, buf), G),
    Equal.trans(Nat, Nat.add(S.blen(S.bitsn(C, buf)), S.blen(G)), Nat.add(C, S.blen(G)), Nat.add(C, Ta.d8(Nat.sub(E, P))), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(G)), S.blen(S.bitsn(C, buf)), C, RB.bits.len(C, buf)),
      Equal.cong(Nat, Nat, y => Nat.add(C, y), S.blen(G), Ta.d8(Nat.sub(E, P)), S5e.SGL(Nat.sub(E, P), X, P))))

# (B - P) + P = B
def SPB(+P: Nat, +B: Nat, +h: {Nat.is_lt(P, 1n+B) == True{} : Bool}) -> {Nat.add(Nat.sub(B, P), P) == B : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(B, P), P), Nat.add(P, Nat.sub(B, P)), B, Nt.add.comm(Nat.sub(B, P), P), Rd.add.sub(P, B, h))

# a view to E split at B (P <= B <= E)
def VSP(+X: List<&2, U32>, +E: Nat, +B: Nat, +P: Nat, +C: Nat, +buf: U32, +hPB: {Nat.is_lt(P, 1n+B) == True{} : Bool}, +hBE: {Nat.is_lt(B, 1n+E) == True{} : Bool})
    -> {Rd.VW(X, E, P, C, buf) == S.app(Rd.VW(X, B, P, C, buf), Fv.byt(X, E, B)) : List<&2, Bool>}:
  +M = Nat.sub(B, P)
  +eM = SPB(P, B, hPB)
  +G = S.bbits(Rd.seg(M, X, P))
  +s = Fv.byt.k(M, X, E, P, Nt.le.rw(Nat.add(M, P), B, E, eM, hBE))
  +s2 = Equal.trans(List<&2, Bool>, Fv.byt(X, E, P), S.app(G, Fv.byt(X, E, Nat.add(M, P))), S.app(G, Fv.byt(X, E, B)), s, Equal.cong(Nat, List<&2, Bool>, y => S.app(G, Fv.byt(X, E, y)), Nat.add(M, P), B, eM))
  Equal.trans(List<&2, Bool>, Rd.VW(X, E, P, C, buf), S.app(S.bitsn(C, buf), S.app(G, Fv.byt(X, E, B))), S.app(S.app(S.bitsn(C, buf), G), Fv.byt(X, E, B)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), Fv.byt(X, E, P), S.app(G, Fv.byt(X, E, B)), s2),
    Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(C, buf), G), Fv.byt(X, E, B)), S.app(S.bitsn(C, buf), S.app(G, Fv.byt(X, E, B))), RB.app.assoc(S.bitsn(C, buf), G, Fv.byt(X, E, B))))

# below Bd(d) the cyclic view is the window's
def CYW(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B: Nat, +P: Nat, +C: Nat, +buf: U32, +hPB: {Nat.is_lt(P, 1n+B) == True{} : Bool}, +hBE: {Nat.is_lt(B, 1n+E) == True{} : Bool}, +hBd: {Nat.is_lt(B, 1n+Lk.Bd(d)) == True{} : Bool})
    -> {Rd.VW(Fc.cy(d, rs, E), B, P, C, buf) == Rd.VW(rs, B, P, C, buf) : List<&2, Bool>}:
  +M = Nat.sub(B, P)
  +eM = SPB(P, B, hPB)
  Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), y), S.bbits(Rd.seg(M, Fc.cy(d, rs, E), P)), S.bbits(Rd.seg(M, rs, P)),
    Fc.SG.lo(d, rs, E, M, P, Nt.le.rw(Nat.add(M, P), B, E, eM, hBE), Nt.le.rw(Nat.add(M, P), B, Lk.Bd(d), eM, hBd)))

# a step on the cyclic view to E with both readers below B (B <= E,
# B <= Bd(d)) is one on the window's view
def XF(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B: Nat, +P: Nat, +C: Nat, +buf: U32, +P1: Nat, +C1: Nat, +buf1: U32, +T: List<&2, Bool>,
    +hPB: {Nat.is_lt(P, 1n+B) == True{} : Bool}, +hP1B: {Nat.is_lt(P1, 1n+B) == True{} : Bool}, +hBE: {Nat.is_lt(B, 1n+E) == True{} : Bool}, +hBd: {Nat.is_lt(B, 1n+Lk.Bd(d)) == True{} : Bool},
    +hv: {Rd.VW(Fc.cy(d, rs, E), E, P, C, buf) == S.app(T, Rd.VW(Fc.cy(d, rs, E), E, P1, C1, buf1)) : List<&2, Bool>}) -> {Rd.VW(rs, E, P, C, buf) == S.app(T, Rd.VW(rs, E, P1, C1, buf1)) : List<&2, Bool>}:
  +X = Fc.cy(d, rs, E)
  +A0 = Rd.VW(X, B, P, C, buf)
  +A1 = Rd.VW(X, B, P1, C1, buf1)
  +R0 = Rd.VW(rs, B, P, C, buf)
  +R1 = Rd.VW(rs, B, P1, C1, buf1)
  +Sx = Fv.byt(X, E, B)
  +Sr = Fv.byt(rs, E, B)
  +s1 = VSP(X, E, B, P, C, buf, hPB, hBE)
  +s2 = VSP(X, E, B, P1, C1, buf1, hP1B, hBE)
  +h1 = Equal.trans(List<&2, Bool>, S.app(A0, Sx), Rd.VW(X, E, P, C, buf), S.app(S.app(T, A1), Sx), Equal.sym(List<&2, Bool>, Rd.VW(X, E, P, C, buf), S.app(A0, Sx), s1),
    Equal.trans(List<&2, Bool>, Rd.VW(X, E, P, C, buf), S.app(T, Rd.VW(X, E, P1, C1, buf1)), S.app(S.app(T, A1), Sx), hv,
      Equal.trans(List<&2, Bool>, S.app(T, Rd.VW(X, E, P1, C1, buf1)), S.app(T, S.app(A1, Sx)), S.app(S.app(T, A1), Sx), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(T, y), Rd.VW(X, E, P1, C1, buf1), S.app(A1, Sx), s2),
        Equal.sym(List<&2, Bool>, S.app(S.app(T, A1), Sx), S.app(T, S.app(A1, Sx)), RB.app.assoc(T, A1, Sx)))))
  +h2 = S5e.RCAN(A0, S.app(T, A1), Sx, h1)
  +c1 = CYW(d, rs, E, B, P, C, buf, hPB, hBE, hBd)
  +c2 = CYW(d, rs, E, B, P1, C1, buf1, hP1B, hBE, hBd)
  +h3 = Equal.trans(List<&2, Bool>, R0, A0, S.app(T, R1), Equal.sym(List<&2, Bool>, A0, R0, c1), Equal.trans(List<&2, Bool>, A0, S.app(T, A1), S.app(T, R1), h2, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(T, y), A1, R1, c2)))
  +r1 = VSP(rs, E, B, P, C, buf, hPB, hBE)
  +r2 = VSP(rs, E, B, P1, C1, buf1, hP1B, hBE)
  Equal.trans(List<&2, Bool>, Rd.VW(rs, E, P, C, buf), S.app(R0, Sr), S.app(T, Rd.VW(rs, E, P1, C1, buf1)), r1,
    Equal.trans(List<&2, Bool>, S.app(R0, Sr), S.app(S.app(T, R1), Sr), S.app(T, Rd.VW(rs, E, P1, C1, buf1)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, Sr), R0, S.app(T, R1), h3),
      Equal.trans(List<&2, Bool>, S.app(S.app(T, R1), Sr), S.app(T, S.app(R1, Sr)), S.app(T, Rd.VW(rs, E, P1, C1, buf1)), RB.app.assoc(T, R1, Sr),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(T, y), S.app(R1, Sr), Rd.VW(rs, E, P1, C1, buf1), Equal.sym(List<&2, Bool>, Rd.VW(rs, E, P1, C1, buf1), S.app(R1, Sr), r2)))))

# the buffer stays within the bytes taken (JW's hC8) after a step on a view
def VC8(+X: List<&2, U32>, +E: Nat, +I: Nat, +P: Nat, +C: Nat, +buf: U32, +T: List<&2, Bool>, +P1: Nat, +C1: Nat, +buf1: U32,
    +hv: {Rd.VW(X, E, P, C, buf) == S.app(T, Rd.VW(X, E, P1, C1, buf1)) : List<&2, Bool>}, +hC: {Nat.is_lt(C, 1n+Ta.d8(Nat.add(I, P))) == True{} : Bool},
    +hP: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+E) == True{} : Bool}) -> {Nat.is_lt(C1, 1n+Ta.d8(Nat.add(I, P1))) == True{} : Bool}:
  +M = Nat.sub(E, P)
  +M1 = Nat.sub(E, P1)
  +V = Rd.VW(X, E, P, C, buf)
  +V1 = Rd.VW(X, E, P1, C1, buf1)
  +l1 = Nt.le.rwb(S.blen(V1), Nat.add(S.blen(T), S.blen(V1)), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(S.blen(T), S.blen(V1)), Equal.trans(Nat, S.blen(V), S.blen(S.app(T, V1)), Nat.add(S.blen(T), S.blen(V1)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), V, S.app(T, V1), hv), RB.app.len(T, V1))), Nt.le.addl(S.blen(T), S.blen(V1)))
  +l2 = Nt.le.rw(Nat.add(C1, Ta.d8(M1)), S.blen(V1), Nat.add(C, Ta.d8(M)), Equal.sym(Nat, S.blen(V1), Nat.add(C1, Ta.d8(M1)), VWD(X, E, P1, C1, buf1)), Nt.le.rwb(S.blen(V1), S.blen(V), Nat.add(C, Ta.d8(M)), VWD(X, E, P, C, buf), l1))
  +l3 = Nt.add.le.l(C, Ta.d8(Nat.add(I, P)), Ta.d8(M), hC)
  +eA = Equal.trans(Nat, Nat.add(Nat.add(I, P), M), Nat.add(I, Nat.add(P, M)), Nat.add(I, E), Arr.C4.Nat.add_assoc(I, P, M), Equal.cong(Nat, Nat, y => Nat.add(I, y), Nat.add(P, M), E, Z.add.sub(P, E, Nt.le.nlt(P, E, hP))))
  +eA1 = Equal.trans(Nat, Nat.add(Nat.add(I, P1), M1), Nat.add(I, Nat.add(P1, M1)), Nat.add(I, E), Arr.C4.Nat.add_assoc(I, P1, M1), Equal.cong(Nat, Nat, y => Nat.add(I, y), Nat.add(P1, M1), E, Z.add.sub(P1, E, Nt.le.nlt(P1, E, hP1))))
  +e1 = Equal.trans(Nat, Nat.add(Ta.d8(Nat.add(I, P)), Ta.d8(M)), Ta.d8(Nat.add(Nat.add(I, P), M)), Ta.d8(Nat.add(I, E)), Equal.sym(Nat, Ta.d8(Nat.add(Nat.add(I, P), M)), Nat.add(Ta.d8(Nat.add(I, P)), Ta.d8(M)), Ta.d8.add(Nat.add(I, P), M)), Equal.cong(Nat, Nat, t => Ta.d8(t), Nat.add(Nat.add(I, P), M), Nat.add(I, E), eA))
  +e2 = Equal.trans(Nat, Ta.d8(Nat.add(I, E)), Ta.d8(Nat.add(Nat.add(I, P1), M1)), Nat.add(Ta.d8(Nat.add(I, P1)), Ta.d8(M1)), Equal.cong(Nat, Nat, t => Ta.d8(t), Nat.add(I, E), Nat.add(Nat.add(I, P1), M1), Equal.sym(Nat, Nat.add(Nat.add(I, P1), M1), Nat.add(I, E), eA1)), Ta.d8.add(Nat.add(I, P1), M1))
  +l4 = Nt.le.rwb(Nat.add(C1, Ta.d8(M1)), Nat.add(Ta.d8(Nat.add(I, P)), Ta.d8(M)), Nat.add(Ta.d8(Nat.add(I, P1)), Ta.d8(M1)), Equal.trans(Nat, Nat.add(Ta.d8(Nat.add(I, P)), Ta.d8(M)), Ta.d8(Nat.add(I, E)), Nat.add(Ta.d8(Nat.add(I, P1)), Ta.d8(M1)), e1, e2),
    Nt.le.trans(Nat.add(C1, Ta.d8(M1)), Nat.add(C, Ta.d8(M)), Nat.add(Ta.d8(Nat.add(I, P)), Ta.d8(M)), l2, l3))
  Hdr.LECR(C1, Ta.d8(Nat.add(I, P1)), Ta.d8(M1), l4)

# V is V followed by no byte
def EYN(+X: List<&2, U32>, +E: Nat, +V: List<&2, Bool>) -> {V == S.app(V, Fv.byt(X, E, E)) : List<&2, Bool>}:
  Equal.sym(List<&2, Bool>, S.app(V, Fv.byt(X, E, E)), V, Equal.trans(List<&2, Bool>, S.app(V, Fv.byt(X, E, E)), S.app(V, S.bbits(Rd.seg(0n, X, E))), V,
    Equal.cong(Nat, List<&2, Bool>, y => S.app(V, S.bbits(Rd.seg(y, X, E))), Nat.sub(E, E), 0n, Fwk.SSELF(E)), RB.app.nil(V)))

# The reader after a slice, from RT there
# --------------------------------------

def RTB.e(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +Pa: Nat, +C: Nat, +buf: U32, +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool},
    +hPa: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}, +inb: U64.U64, +I: Nat, +hI: {U64.to_nat(inb) == I : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(re))) == False{} : Bool}, +X: List<&2, Bool>,
    +hv: {S5r.zv(z, k, Pa, C, buf) == S.app(X, S5r.zv(z, k, Nat.add(I, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>}, qq: S5f.Q8T<Hb.rC(re)>) -> {Nat.is_lt(Pa, 1n+Nat.add(Pk.lenn(z), 4n)) == True{} : Bool}:
  match qq:
    case S5f.Q8T{+h1, +h2}:
      +Ez = Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)
      +p = Hb.rP(re)
      +Pe = Nat.add(I, p)
      +Ce = Hb.rC(re)
      +q = C2.halfk(3n, Ce)
      +qu = U32.shrn(Hb.rcnt(re), 3n)
      +hCe = Hdr.C8V(z, k, Pa, C, buf, X, Pe, Ce, Hb.rbuf(re), hv, hC, hPa, hPE)
      +hqP = Ta.d8.ge(Pe, q, Nt.le.flip(Ta.d8(q), Ta.d8(Pe), Nt.le.trans(Ta.d8(q), Ce, Ta.d8(Pe), h1, hCe)))
      +B = Nat.sub(Pe, q)
      +eB = Equal.trans(Nat, Nat.add(B, q), Nat.add(q, B), Pe, Arr.C4.Nat.add_comm(B, q), Rd.add.sub(q, Pe, Nt.nlt.le(q, Pe, hqP)))
      +hBW = Nt.lelt(B, Pe, U64.up(64n, 1n), Rd.sub.lt(Pe, q, 1n+Pe, Nt.lt.self(Pe)), hwr)
      +hP = Hb.ri.P(re, hr)
      +e8 = Equal.trans(Nat, U32.to_nat(qu), C2.halfk(3n, U32.to_nat(Hb.rcnt(re))), q, C2.shrn.nat(Hb.rcnt(re), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(re)), Ce, Hb.ri.C(re, hr)))
      +hc = Equal.trans(Bool, Nat.is_lt(p, q), Nat.is_lt(U32.to_nat(Hb.rpos(re)), U32.to_nat(qu)), U32.is_lt(Hb.rpos(re), qu),
        Equal.trans(Bool, Nat.is_lt(p, q), Nat.is_lt(U32.to_nat(Hb.rpos(re)), q), Nat.is_lt(U32.to_nat(Hb.rpos(re)), U32.to_nat(qu)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, q), p, U32.to_nat(Hb.rpos(re)), Equal.sym(Nat, U32.to_nat(Hb.rpos(re)), p, hP)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(Hb.rpos(re)), x), q, U32.to_nat(qu), Equal.sym(Nat, U32.to_nat(qu), q, e8))),
        Equal.sym(Bool, U32.is_lt(Hb.rpos(re), qu), Nat.is_lt(U32.to_nat(Hb.rpos(re)), U32.to_nat(qu)), Arr.AR.u32.lt(Hb.rpos(re), qu)))
      +at = Wd.end_at(U32.is_lt(Hb.rpos(re), qu), inb, Hb.rpos(re), qu)
      +eA = Wen.ENDC(inb, I, hI, U64.up(64n, 1n), {==}, Hb.rpos(re), qu, p, q, hP, e8, B, eB, hBW, U32.is_lt(Hb.rpos(re), qu), hc)
      +hle = Equal.trans(Bool, Nat.is_le(B, Pk.lenn(z)), U64.le(at, zn), True{}, Equal.sym(Bool, U64.le(at, zn), Nat.is_le(B, Pk.lenn(z)), Wu.LE(at, zn, B, Pk.lenn(z), eA, hzn)), hdone)
      +hBz = Nt.nlt.le(B, Pk.lenn(z), S5f.LET(B, Pk.lenn(z), hle))
      +MA = Nat.sub(Ez, Pa)
      +ME = Nat.sub(Ez, Pe)
      +V1 = S5r.zv(z, k, Pa, C, buf)
      +V2 = S5r.zv(z, k, Pe, Ce, Hb.rbuf(re))
      +l1 = Nt.le.rwb(S.blen(V2), Nat.add(S.blen(X), S.blen(V2)), S.blen(V1), Equal.sym(Nat, S.blen(V1), Nat.add(S.blen(X), S.blen(V2)), Bk.ZLA(z, k, Pa, C, buf, X, Pe, Ce, Hb.rbuf(re), hv)), Nt.le.addl(S.blen(X), S.blen(V2)))
      +l2 = Nt.le.rw(Nat.add(Ce, Ta.d8(ME)), S.blen(V2), Nat.add(C, Ta.d8(MA)), Equal.sym(Nat, S.blen(V2), Nat.add(Ce, Ta.d8(ME)), S5r.ZVL(z, k, Pe, Ce, Hb.rbuf(re))), Nt.le.rwb(S.blen(V2), S.blen(V1), Nat.add(C, Ta.d8(MA)), S5r.ZVL(z, k, Pa, C, buf), l1))
      +eEa = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(Pa, MA)), Nat.add(Ta.d8(Pa), Ta.d8(MA)), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(Pa, MA), Equal.sym(Nat, Nat.add(Pa, MA), Ez, Z.add.sub(Pa, Ez, hPa))), Ta.d8.add(Pa, MA))
      +eEe = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(Pe, ME)), Nat.add(Ta.d8(Pe), Ta.d8(ME)), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(Pe, ME), Equal.sym(Nat, Nat.add(Pe, ME), Ez, Z.add.sub(Pe, Ez, hPE))), Ta.d8.add(Pe, ME))
      +eP = Equal.trans(Nat, Ta.d8(Pe), Ta.d8(Nat.add(B, q)), Nat.add(Ta.d8(B), Ta.d8(q)), Equal.cong(Nat, Nat, t => Ta.d8(t), Pe, Nat.add(B, q), Equal.sym(Nat, Nat.add(B, q), Pe, eB)), Ta.d8.add(B, q))
      +dB = Ta.d8(B)
      +dME = Ta.d8(ME)
      +dMA = Ta.d8(MA)
      +s1 = Nt.le.rw(Nat.add(Ta.d8(Pe), dME), Nat.add(Nat.add(dB, Ta.d8(q)), dME), Nat.add(Nat.add(dB, Ce), dME), Equal.cong(Nat, Nat, y => Nat.add(y, dME), Ta.d8(Pe), Nat.add(dB, Ta.d8(q)), eP), Nt.add.le.l(Nat.add(dB, Ta.d8(q)), Nat.add(dB, Ce), dME, Nt.add.le.r(dB, Ta.d8(q), Ce, h1)))
      +s2 = Nt.le.rw(Nat.add(Nat.add(dB, Ce), dME), Nat.add(dB, Nat.add(Ce, dME)), Nat.add(Nat.add(dB, C), dMA), Arr.C4.Nat.add_assoc(dB, Ce, dME), Nt.le.rwb(Nat.add(dB, Nat.add(Ce, dME)), Nat.add(dB, Nat.add(C, dMA)), Nat.add(Nat.add(dB, C), dMA), Equal.sym(Nat, Nat.add(Nat.add(dB, C), dMA), Nat.add(dB, Nat.add(C, dMA)), Arr.C4.Nat.add_assoc(dB, C, dMA)), Nt.add.le.r(dB, Nat.add(Ce, dME), Nat.add(C, dMA), l2)))
      +s3 = Nt.le.rw(Nat.add(Ta.d8(Pa), dMA), Nat.add(Ta.d8(Pe), dME), Nat.add(Nat.add(dB, C), dMA), Equal.trans(Nat, Nat.add(Ta.d8(Pa), dMA), Ta.d8(Ez), Nat.add(Ta.d8(Pe), dME), Equal.sym(Nat, Ta.d8(Ez), Nat.add(Ta.d8(Pa), dMA), eEa), eEe), Nt.le.trans(Nat.add(Ta.d8(Pe), dME), Nat.add(Nat.add(dB, Ce), dME), Nat.add(Nat.add(dB, C), dMA), s1, s2))
      +s4 = Hdr.LECR(Ta.d8(Pa), Nat.add(dB, C), dMA, s3)
      +s5 = Nt.add.le(dB, C, Ta.d8(Pk.lenn(z)), 32n, D8M(B, Pk.lenn(z), hBz), hC33)
      +s6 = Nt.le.rwb(Ta.d8(Pa), Nat.add(Ta.d8(Pk.lenn(z)), 32n), Ta.d8(Nat.add(Pk.lenn(z), 4n)), Equal.sym(Nat, Ta.d8(Nat.add(Pk.lenn(z), 4n)), Nat.add(Ta.d8(Pk.lenn(z)), 32n), Ta.d8.add(Pk.lenn(z), 4n)), Nt.le.trans(Ta.d8(Pa), Nat.add(dB, C), Nat.add(Ta.d8(Pk.lenn(z)), 32n), s4, s5))
      Nt.nlt.le(Pa, Nat.add(Pk.lenn(z), 4n), Ta.d8.ge(Nat.add(Pk.lenn(z), 4n), Pa, Nt.le.nlt(Ta.d8(Pa), Ta.d8(Nat.add(Pk.lenn(z), 4n)), s6)))

# at the input's end, RT after the slice puts its reader within N + 16
def B16(eof: Bool, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool},
    +P1: Nat, +C1: Nat, +buf1: U32, +hC1: {Nat.is_lt(C1, 1n+Ta.d8(Nat.add(I, P1))) == True{} : Bool}, +hC33: {Nat.is_lt(C1, 33n) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+Wr.ew(k, eof, N)) == True{} : Bool},
    +inb: U64.U64, +I2: Nat, +hI: {U64.to_nat(inb) == I2 : Nat}, +re: Hb.RS, +hr: {Hb.rinv(re) == True{} : Bool}, +hwr: {Nat.is_lt(Nat.add(I2, Hb.rP(re)), U64.up(64n, 1n)) == True{} : Bool},
    +hdone: {U64.le(Wd.end_at(U32.is_lt(Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), inb, Hb.rpos(re), U32.shrn(Hb.rcnt(re), 3n)), zn) == True{} : Bool},
    +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I2, Hb.rP(re))) == False{} : Bool}, +X: List<&2, Bool>,
    +hv: {S5r.zv(z, k, Nat.add(I, P1), C1, buf1) == S.app(X, S5r.zv(z, k, Nat.add(I2, Hb.rP(re)), Hb.rC(re), Hb.rbuf(re))) : List<&2, Bool>}) -> {Bool.or(Bool.not(eof), Nat.is_lt(P1, 1n+Nat.add(N, 16n))) == True{} : Bool}:
  match eof:
    case False{}:
      {==}
    case True{}:
      +hPa = Hdr.PEZ(True{}, z, k, I, N, P1, hzI, hE, Nt.le.nlt(P1, Nat.add(N, k), hP1))
      +b = RTB.e(z, k, zn, hzn, Nat.add(I, P1), C1, buf1, hC1, hC33, hPa, inb, I2, hI, re, hr, hwr, hdone, hPE, X, hv, S5f.Q8(Hb.rC(re)))
      +eZ = Equal.sym(Nat, Nat.add(I, N), Pk.lenn(z), Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE))
      +b2 = Nt.le.rwb(Nat.add(I, P1), Nat.add(Pk.lenn(z), 4n), Nat.add(I, Nat.add(N, 4n)), Equal.trans(Nat, Nat.add(Pk.lenn(z), 4n), Nat.add(Nat.add(I, N), 4n), Nat.add(I, Nat.add(N, 4n)), Equal.cong(Nat, Nat, x => Nat.add(x, 4n), Pk.lenn(z), Nat.add(I, N), eZ), Arr.C4.Nat.add_assoc(I, N, 4n)), b)
      Nt.le.trans(P1, Nat.add(N, 4n), Nat.add(N, 16n), Hdr.LECL(I, P1, Nat.add(N, 4n), b2), Nt.add.le.r(N, 4n, 16n, {==}))

# Exported: a step on the slice's cyclic view is one on the window's view:
# mid-stream the readers stay within N; at the input's end the old reader
# is within N + 8 (the budget) and the new one within N + 16 (B16)
def XW(eof: Bool, +z: List<&2, U32>, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +d: Nat, +I: Nat, +N: Nat,
    +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +P: Nat, +C: Nat, +buf: U32, +P1: Nat, +C1: Nat, +buf1: U32, +T: List<&2, Bool>,
    +hP: {Nat.is_lt(P, 1n+Wr.ew(k, eof, N)) == True{} : Bool}, +hP8: {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+Wr.ew(k, eof, N)) == True{} : Bool}, +hb16: {Bool.or(Bool.not(eof), Nat.is_lt(P1, 1n+Nat.add(N, 16n))) == True{} : Bool},
    +hv: {Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), P, C, buf) == S.app(T, Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), P1, C1, buf1)) : List<&2, Bool>})
    -> {Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P, C, buf) == S.app(T, Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P1, C1, buf1)) : List<&2, Bool>}:
  match eof:
    case False{}:
      XF(d, Wp.win(z, I, N), N, N, P, C, buf, P1, C1, buf1, T, hP, hP1, Nt.le.refl(N), Nt.le.trans(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hNB), hv)
    case True{}:
      +B = Nat.add(N, 16n)
      +hPB = Nt.le.trans(P, Nat.add(N, 8n), B, hP8, Nt.add.le.r(N, 8n, 16n, {==}))
      +hBE = Nt.add.le.r(N, 16n, k, K16W(k, ek))
      +hBd = Nt.le.rw(B, Nat.add(16n, N), Lk.Bd(d), Nt.add.comm(N, 16n), hNB)
      XF(d, Wp.win(z, I, N), Nat.add(N, k), B, P, C, buf, P1, C1, buf1, T, hPB, hb16, hBE, hBd, hv)
# The far walk at the view's end N + k
# ------------------------------------
# fcall's FENTL / FARD restated for the slice's view E = N + k (k = 2^17)
# and B0 = N + 16: its I + E is |z| + k

def HKW(+X: List<&2, U32>, +N: Nat, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +rs: List<&2, U32>, +hN: {Pk.lenn(rs) == N : Nat}, +Y: List<&2, Bool>, +Vf: List<&2, Bool>,
    +eY: {Vf == S.app(Y, Fv.byt(X, Nat.add(N, k), Nat.add(N, 16n))) : List<&2, Bool>}, +hY: {Nat.is_lt(S.blen(Y), 81n) == True{} : Bool}) -> {Nat.is_lt(S.blen(Vf), Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 4n)), 8n)) == True{} : Bool}:
  +h0 = Fwk.KVF(X, Nat.add(N, k), Nat.add(N, 16n), N, Y, Vf, eY, hY, Nt.le.refl(Nat.add(N, 16n)), Nt.add.le.r(N, 16n, k, K16W(k, ek)))
  Equal.trans(Bool, Nat.is_lt(S.blen(Vf), Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 4n)), 8n)), Nat.is_lt(S.blen(Vf), Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(N, 4n)), 8n)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(S.blen(Vf), Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(y, 4n)), 8n)), Pk.lenn(rs), N, hN), h0)

def HMW(+N: Nat, +rs: List<&2, U32>, +hN: {Pk.lenn(rs) == N : Nat}, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +M: Nat, +hM: {Nat.is_lt(Nat.mul(Nat.sub(Arr.AR.P2(17n), 8n), 8n), M) == False{} : Bool})
    -> {Nat.is_lt(Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 8n)), 8n), M) == False{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 8n)), Nat.sub(Nat.add(N, k), Nat.add(N, 8n)), Nat.sub(Arr.AR.P2(17n), 8n), Equal.cong(Nat, Nat, y => Nat.sub(Nat.add(N, k), Nat.add(y, 8n)), Pk.lenn(rs), N, hN),
    Equal.trans(Nat, Nat.sub(Nat.add(N, k), Nat.add(N, 8n)), Nat.sub(k, 8n), Nat.sub(Arr.AR.P2(17n), 8n), SADDL(N, k, 8n), Equal.cong(Nat, Nat, y => Nat.sub(y, 8n), k, Arr.AR.P2(17n), Equal.sym(Nat, Arr.AR.P2(17n), k, ek))))
  Equal.trans(Bool, Nat.is_lt(Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 8n)), 8n), M), Nat.is_lt(Nat.mul(Nat.sub(Arr.AR.P2(17n), 8n), 8n), M), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.mul(y, 8n), M), Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 8n)), Nat.sub(Arr.AR.P2(17n), 8n), e1), hM)

def HRW(+X: List<&2, U32>, +N: Nat, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +Y: List<&2, Bool>, +Vf: List<&2, Bool>, +eY: {Vf == S.app(Y, Fv.byt(X, Nat.add(N, k), Nat.add(N, 16n))) : List<&2, Bool>}, +cap: U32, +hc: {Nat.is_lt(U32.to_nat(cap), 4065n) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}:
  +c = U32.to_nat(cap)
  +E = Nat.add(N, k)
  +B = Nat.add(N, 16n)
  +Zb = Fv.byt(X, E, B)
  +P8 = Nat.mul(Nat.sub(Arr.AR.P2(17n), 16n), 8n)
  +eS = Equal.trans(Nat, Nat.sub(E, B), Nat.sub(k, 16n), Nat.sub(Arr.AR.P2(17n), 16n), SADDL(N, k, 16n), Equal.cong(Nat, Nat, y => Nat.sub(y, 16n), k, Arr.AR.P2(17n), Equal.sym(Nat, Arr.AR.P2(17n), k, ek)))
  +eZ = Equal.trans(Nat, S.blen(Zb), Nat.mul(Nat.sub(E, B), 8n), P8, Fwk.BYL(X, E, B), Equal.cong(Nat, Nat, t => Nat.mul(t, 8n), Nat.sub(E, B), Nat.sub(Arr.AR.P2(17n), 16n), eS))
  +eL = Equal.trans(Nat, S.blen(Vf), S.blen(S.app(Y, Zb)), Nat.add(S.blen(Y), P8), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Vf, S.app(Y, Zb), eY),
    Equal.trans(Nat, S.blen(S.app(Y, Zb)), Nat.add(S.blen(Y), S.blen(Zb)), Nat.add(S.blen(Y), P8), RB.app.len(Y, Zb), Equal.cong(Nat, Nat, t => Nat.add(S.blen(Y), t), S.blen(Zb), P8, eZ)))
  +hV = Nt.le.rwb(P8, Nat.add(S.blen(Y), P8), S.blen(Vf), Equal.sym(Nat, S.blen(Vf), Nat.add(S.blen(Y), P8), eL), Nt.le.addl(S.blen(Y), P8))
  +T = Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n))
  +T4 = Nat.add(Fz.N52(4064n), Nat.add(Ffl.N80(4065n), 200n))
  +hT = Nt.add.le(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n), Fz.N52(4064n), Nat.add(Ffl.N80(4065n), 200n), Fwk.N52M(c, 4064n, hc), Nt.add.le.l(Ffl.N80(1n+c), Ffl.N80(4065n), 200n, Fwk.N80M(1n+c, 4065n, hc)))
  Nt.le.flip(T, S.blen(Vf), Nt.le.trans(T, P8, S.blen(Vf), Nt.le.trans(T, T4, P8, hT, CRK()), hV))

# the view's end in the last window, below 2^31 (spelled N + k: a
# conversion of ew under is_lt overflows the checker's stack)
def HEK(+k: Nat, +N: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, k), Lk.Bd(29n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(N, k), Lk.Bd(29n)), Nat.is_lt(Wr.ew(k, True{}, N), Lk.Bd(29n)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(29n)), Nat.add(N, k), Wr.ew(k, True{}, N), {==}), Hdr.HEW(True{}, k, N, d, hd29, ek, hNB))

# Exported: FFar at the input's end ends in a far slice result
def FENTW(+d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +N: Nat, +hN: {Pk.lenn(rs) == N : Nat},
    +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat},
    +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +hc: {Nat.is_lt(U32.to_nat(cap), 4065n) == True{} : Bool}, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32,
    +Y: List<&2, Bool>, +Vf: List<&2, Bool>, +eY: {Vf == S.app(Y, Fv.byt(Fc.cy(d, rs, Nat.add(N, k)), Nat.add(N, k), Nat.add(N, 16n))) : List<&2, Bool>}, +hY: {Nat.is_lt(S.blen(Y), 81n) == True{} : Bool},
    +hK: {Nat.is_lt(S.blen(Vf), Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 4n)), 8n)) == True{} : Bool}, -x: D.Cd,
    st: Flc.STT(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, Nat.add(N, k), 1n+q, os, pos, Vf)) -> Fh.SR<d, rs, n, Nat.add(N, k), Q, S.blen(Vf), W.wc_ofc(x)>:
  +E = Nat.add(N, k)
  +hd = Nt.lt.le(29n, d, 32n, hd29, {==})
  +h2 = Nt.lt.le(29n, d, 30n, hd29, {==})
  +hNr = Nt.le.rw(Nat.add(Pk.lenn(rs), 16n), Nat.add(16n, N), Lk.Bd(d), Equal.trans(Nat, Nat.add(Pk.lenn(rs), 16n), Nat.add(N, 16n), Nat.add(16n, N), Equal.cong(Nat, Nat, y => Nat.add(y, 16n), Pk.lenn(rs), N, hN), Nt.add.comm(N, 16n)), hNB)
  +hN8 = Fcl.HN8(Pk.lenn(rs), d, h2, hNr)
  +hEd = HEK(k, N, d, hd29, ek, hNB)
  +hMh = HMW(N, rs, hN, k, ek, Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), CHK())
  +hMf = HMW(N, rs, hN, k, ek, Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n)), CFK())
  +hRm = HRW(Fc.cy(d, rs, E), N, k, ek, Y, Vf, eY, cap, hc)
  Fwk.FENT(d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, S.blen(Vf), hK, hMh, hMf, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, e, cap, last, q, os, pos, Vf, x, Nt.le.refl(S.blen(Vf)), hRm, st)

# Exported: a far slice result at the input's end: the rest of the run and
# the drive never say done
def FARDW(+f: Nat, +p: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +N: Nat, +hN: {Pk.lenn(rs) == N : Nat},
    +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat},
    +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(Nat.add(N, k), Nat.add(Pk.lenn(rs), 4n)), 8n)) == True{} : Bool}, +lim: U32, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +I: Nat, +inb: U64.U64, +hI: {U64.to_nat(inb) == I : Nat}, +Wn: Nat, +hW: {U64.up(64n, 1n) == Wn : Nat}, +hz: {U64.to_nat(zn) == Nat.add(I, Pk.lenn(rs)) : Nat},
    +hIE: {Nat.is_lt(Nat.add(I, Nat.add(N, k)), Wn) == True{} : Bool}, -y: W.Wz, s: Fh.SR<d, rs, n, Nat.add(N, k), Q, K, y>, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wd.Wv>)
    -> {Fwk.dv(Wd.drive(f, Wd.dw_after(W.run(p, y, lim, True{}, 0), inb, True{}, zs, zn, cin, ss, base, acc), zs, zn, cin, lim)) == False{} : Bool}:
  +E = Nat.add(N, k)
  +hd = Nt.lt.le(29n, d, 32n, hd29, {==})
  +h2 = Nt.lt.le(29n, d, 30n, hd29, {==})
  +hNr = Nt.le.rw(Nat.add(Pk.lenn(rs), 16n), Nat.add(16n, N), Lk.Bd(d), Equal.trans(Nat, Nat.add(Pk.lenn(rs), 16n), Nat.add(N, 16n), Nat.add(16n, N), Equal.cong(Nat, Nat, y => Nat.add(y, 16n), Pk.lenn(rs), N, hN), Nt.add.comm(N, 16n)), hNB)
  +hN8 = Fcl.HN8(Pk.lenn(rs), d, h2, hNr)
  +hEd = HEK(k, N, d, hd29, ek, hNB)
  +hMh = HMW(N, rs, hN, k, ek, Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), CHK())
  +hMf = HMW(N, rs, hN, k, ek, Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n)), CFK())
  Fwk.FDG(f, d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, zs, zn, cin, I, inb, hI, Wn, hW, hz, hIE, Wd.dw_after(W.run(p, y, lim, True{}, 0), inb, True{}, zs, zn, cin, ss, base, acc),
    Fwk.FDA(f, d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, zs, zn, cin, I, inb, hI, Wn, hW, hz, hIE, W.run(p, y, lim, True{}, 0), Fwk.FRUN(p, d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, 0, y, s), ss, base, acc))

def XBU(+z: List<&2, U32>, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +Q: Nat, +d: Nat, +eof: Bool, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +P: Nat, +C: Nat, +buf: U32, +P1: Nat, +C1: Nat, +buf1: U32,
    +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +fin: Bool, +us: List<&2, St.Tk>, +L: Nat,
    +hP: {Nat.is_lt(P, 1n+Wr.ew(k, eof, N)) == True{} : Bool}, +hP8: {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+Wr.ew(k, eof, N)) == True{} : Bool}, +hC1: {Nat.is_lt(C1, 1n+Ta.d8(Nat.add(I, P1))) == True{} : Bool}, +hC33: {Nat.is_lt(C1, 33n) == True{} : Bool},
    +hv: {Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), P, C, buf) == S.app(Wc.enctl(l1, l2, us), Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), P1, C1, buf1)) : List<&2, Bool>}, +hw0: {Wc.tswl(us, l1, l2, S5r.Hc(L)) == True{} : Bool}, +hx0: {St.tsx(us) == True{} : Bool},
    t: S5r.RT<z, k, zn, Q, Nat.add(I, P1), C1, buf1, Pk.lenn(St.tsem(us, S5r.Hc(L))), S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>) -> S5r.RT<z, k, zn, Q, Nat.add(I, P), C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>:
  match t:
    case S5r.RT{+inb2, +I2, +hI2, +re, +hr, +hwr, +hdone, +hPE, +m, +hv2, +hw, +hpk, +ho, sh}:
      +hb = B16(eof, z, k, zn, hzn, I, N, hzI, hE, P1, C1, buf1, hC1, hC33, hP1, inb2, I2, hI2, re, hr, hwr, hdone, hPE, Wm.menc(m), hv2)
      +hww = XW(eof, z, k, ek, d, I, N, hNB, P, C, buf, P1, C1, buf1, Wc.enctl(l1, l2, us), hP, hP8, hP1, hb, hv)
      +hv0 = Tr.HT(eof, z, k, I, N, Hdr.HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, P, C, buf, Wh.HPX(k, eof, N, P, hP), P1, C1, buf1, Wh.HPX(k, eof, N, P1, hP1), Wc.enctl(l1, l2, us), hww)
      Bk.BU(z, k, zn, Q, Nat.add(I, P), C, buf, Nat.add(I, P1), C1, buf1, L, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin, us, hv0, hw0, hx0, S5r.RT{inb2, I2, hI2, re, hr, hwr, hdone, hPE, m, hv2, hw, hpk, ho, sh})

def XBE(+z: List<&2, U32>, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +Q: Nat, +d: Nat, +eof: Bool, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +P: Nat, +C: Nat, +buf: U32, +P1: Nat, +C1: Nat, +buf1: U32,
    +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +fin: Bool, +us: List<&2, St.Tk>, +L: Nat,
    +hP: {Nat.is_lt(P, 1n+Wr.ew(k, eof, N)) == True{} : Bool}, +hP8: {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}, +hP1: {Nat.is_lt(P1, 1n+Wr.ew(k, eof, N)) == True{} : Bool}, +hC1: {Nat.is_lt(C1, 1n+Ta.d8(Nat.add(I, P1))) == True{} : Bool}, +hC33: {Nat.is_lt(C1, 33n) == True{} : Bool},
    +hv: {Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), P, C, buf) == S.app(St.encts(l1, l2, us), Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), P1, C1, buf1)) : List<&2, Bool>}, +hw0: {Hb.tsw(us, l1, l2, S5r.Hc(L)) == True{} : Bool}, +hx0: {St.tsx(us) == True{} : Bool},
    t: S5r.RT<z, k, zn, Q, Nat.add(I, P1), C1, buf1, Pk.lenn(St.tsem(us, S5r.Hc(L))), S5r.DH{fin}>) -> S5r.RT<z, k, zn, Q, Nat.add(I, P), C, buf, L, S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}>:
  match t:
    case S5r.RT{+inb2, +I2, +hI2, +re, +hr, +hwr, +hdone, +hPE, +m, +hv2, +hw, +hpk, +ho, sh}:
      +hb = B16(eof, z, k, zn, hzn, I, N, hzI, hE, P1, C1, buf1, hC1, hC33, hP1, inb2, I2, hI2, re, hr, hwr, hdone, hPE, Wm.menc(m), hv2)
      +hww = XW(eof, z, k, ek, d, I, N, hNB, P, C, buf, P1, C1, buf1, St.encts(l1, l2, us), hP, hP8, hP1, hb, hv)
      +hv0 = Tr.HT(eof, z, k, I, N, Hdr.HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, P, C, buf, Wh.HPX(k, eof, N, P, hP), P1, C1, buf1, Wh.HPX(k, eof, N, P1, hP1), St.encts(l1, l2, us), hww)
      Bk.BE(z, k, zn, Q, Nat.add(I, P), C, buf, Nat.add(I, P1), C1, buf1, L, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin, us, hv0, hw0, hx0, S5r.RT{inb2, I2, hI2, re, hr, hwr, hdone, hPE, m, hv2, hw, hpk, ho, sh})

# all k symbols taken (sf5c's FAll): the next slice in the block (s5bk's BU)
def SLU.a(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hk0: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKo: {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(Wh.kk(eof, r, n, pos, lim)), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}, +hP8: {Nat.is_lt(Hb.rP(r), 1n+Nat.add(N, 8n)) == True{} : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0) == W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)) : W.Wz}, +ts: List<&2, St.Tk>, +R: List<&2, Bool>, +hvt: {Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r) == S.app(Wc.enctl(l1, l2, ts), R) : List<&2, Bool>}, +hwt: {Wc.tswl(ts, l1, l2, os) == True{} : Bool}, +hxt: {St.tsx(ts) == True{} : Bool}, +r1: Hb.RS, +ex: {F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0) == D.Cd{D.Inf{Hb.BR(d, Wp.win(z, I, N), n, r1), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Wh.kk(eof, r, n, pos, lim), Hb.tsa(ts, pos), fin}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}} : D.Cd}, +hi1: {Hb.rinv(r1) == True{} : Bool}, +hv1: {Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1) == R : List<&2, Bool>}, +hRr: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hkt: {Nat.is_lt(Hb.lent(ts), 1n+U32.to_nat(Wh.kk(eof, r, n, pos, lim))) == True{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match j:
    case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
      +eo2 = Equal.trans(W.Wz, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SU{r1, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), eo, Equal.cong(D.Cd, W.Wz, x => W.wc_ofc(x), F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), D.Cd{D.Inf{Hb.BR(d, Wp.win(z, I, N), n, r1), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Wh.kk(eof, r, n, pos, lim), Hb.tsa(ts, pos), fin}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, ex))
      +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SU{r1, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SU{r1, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), eo2), z, zn, cin, lim, hv)
      +hwl = hwt
      +hO1 = TSO(ts, l1, l2, os, pos, hat, hwl, U32.to_nat(Wh.kk(eof, r, n, pos, lim)), hkt, lim, hKo)
      +hat1 = TSA(ts, l1, l2, os, pos, e, h2e, hat, hwl, L15(Pk.lenn(St.tsem(ts, os)), U32.to_nat(lim), Lk.Bd(e), hO1, hlim))
      +hPo = Nt.nlt.le(Hb.rP(r), Wr.ew(k, eof, N), hPw)
      +T = Wc.enctl(l1, l2, ts)
      +hvc = Equal.trans(List<&2, Bool>, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r), S.app(T, R), S.app(T, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1)), hvt, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(T, y), R, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1), Equal.sym(List<&2, Bool>, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1), R, hv1)))
      +h12 = Hb.VB(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), Hb.rP(r1), Hb.rC(r1), Hb.rbuf(r1), [], R, hv1, hRr, Hb.ri.c33(r1, hi1))
      +hP1 = Nt.le.trans(Hb.rP(r1), Nat.add(12n, Hb.rP(r1)), Wr.ew(k, eof, N), Nt.le.addl(12n, Hb.rP(r1)), h12)
      +hC81 = VC8(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), I, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), T, Hb.rP(r1), Hb.rC(r1), Hb.rbuf(r1), hvc, hC8, hPo, hP1)
      +hPw1 = Nt.le.nlt(Hb.rP(r1), Wr.ew(k, eof, N), hP1)
      +hLc = Nt.le.rwb(Pk.lenn(os), L, Pk.lenn(S5r.Hc(L)), Equal.sym(Nat, Pk.lenn(S5r.Hc(L)), L, Bk.HcL(L)), hL)
      +hL1 = S5h.TSEMM(ts, os, S5r.Hc(L), hLc)
      t = ih(St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SU{r1, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}, Pk.lenn(St.tsem(ts, S5r.Hc(L))), J.JW{hn, hi, hzI, hE, hNB, mf, hi1, hat1, hO1, hC81, hPw1, hx, {==}}, hL1, hv2, rec)
      XBU(z, k, ek, zn, hzn, Q, d, eof, I, N, hzI, hE, hNB, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Hb.rP(r1), Hb.rC(r1), Hb.rbuf(r1), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin, ts, L, hPo, hP8, hP1, hC81, Hb.ri.c33(r1, hi1), hvc, S5h.TSLM(ts, l1, l2, os, S5r.Hc(L), hLc, hwt), hxt, t)

# the end of block (FEnd): the next header (BE)
def SLU.e(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hk0: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKo: {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(Wh.kk(eof, r, n, pos, lim)), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}, +hP8: {Nat.is_lt(Hb.rP(r), 1n+Nat.add(N, 8n)) == True{} : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0) == W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)) : W.Wz}, +ts: List<&2, St.Tk>, +R: List<&2, Bool>, +hvt: {Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r) == S.app(St.encts(l1, l2, ts), R) : List<&2, Bool>}, +hwt: {Hb.tsw(ts, l1, l2, os) == True{} : Bool}, +hxt: {St.tsx(ts) == True{} : Bool}, +r1: Hb.RS, +ex: {F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0) == D.Cd{D.Inf{Hb.BR(d, Wp.win(z, I, N), n, r1), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Wh.kk(eof, r, n, pos, lim), Hb.tsa(ts, pos), fin}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}} : D.Cd}, +hi1: {Hb.rinv(r1) == True{} : Bool}, +hv1: {Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1) == R : List<&2, Bool>}, +hRr: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hkt: {Nat.is_lt(Hb.lent(ts), 1n+U32.to_nat(Wh.kk(eof, r, n, pos, lim))) == True{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match j:
    case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
      +eo2 = Equal.trans(W.Wz, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SH{r1, o, fs, ps, fin}, Ws.KL{}), eo, Equal.trans(W.Wz, W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), W.wc_ofc(D.Cd{D.Inf{Hb.BR(d, Wp.win(z, I, N), n, r1), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Wh.kk(eof, r, n, pos, lim), Hb.tsa(ts, pos), fin}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}), Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SH{r1, o, fs, ps, fin}, Ws.KL{}), Equal.cong(D.Cd, W.Wz, x => W.wc_ofc(x), F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), D.Cd{D.Inf{Hb.BR(d, Wp.win(z, I, N), n, r1), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Wh.kk(eof, r, n, pos, lim), Hb.tsa(ts, pos), fin}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, ex), Equal.cong(Bool, W.Wz, c => W.wc_end(c, Hb.BR(d, Wp.win(z, I, N), n, r1), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), fin), U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0), False{}, hk0)))
      +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SH{r1, o, fs, ps, fin}, Ws.KL{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SH{r1, o, fs, ps, fin}, Ws.KL{}), eo2), z, zn, cin, lim, hv)
      +hwl = Wra.TSWL(ts, l1, l2, os, hwt)
      +hO1 = TSO(ts, l1, l2, os, pos, hat, hwl, U32.to_nat(Wh.kk(eof, r, n, pos, lim)), hkt, lim, hKo)
      +hat1 = TSA(ts, l1, l2, os, pos, e, h2e, hat, hwl, L15(Pk.lenn(St.tsem(ts, os)), U32.to_nat(lim), Lk.Bd(e), hO1, hlim))
      +hPo = Nt.nlt.le(Hb.rP(r), Wr.ew(k, eof, N), hPw)
      +T = St.encts(l1, l2, ts)
      +hvc = Equal.trans(List<&2, Bool>, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r), S.app(T, R), S.app(T, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1)), hvt, Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(T, y), R, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1), Equal.sym(List<&2, Bool>, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r1), R, hv1)))
      +h12 = Hb.VB(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), Hb.rP(r1), Hb.rC(r1), Hb.rbuf(r1), [], R, hv1, hRr, Hb.ri.c33(r1, hi1))
      +hP1 = Nt.le.trans(Hb.rP(r1), Nat.add(12n, Hb.rP(r1)), Wr.ew(k, eof, N), Nt.le.addl(12n, Hb.rP(r1)), h12)
      +hC81 = VC8(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), I, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), T, Hb.rP(r1), Hb.rC(r1), Hb.rbuf(r1), hvc, hC8, hPo, hP1)
      +hPw1 = Nt.le.nlt(Hb.rP(r1), Wr.ew(k, eof, N), hP1)
      +hLc = Nt.le.rwb(Pk.lenn(os), L, Pk.lenn(S5r.Hc(L)), Equal.sym(Nat, Pk.lenn(S5r.Hc(L)), L, Bk.HcL(L)), hL)
      +hL1 = S5h.TSEMM(ts, os, S5r.Hc(L), hLc)
      t = ih(St.tsem(ts, os), Hb.tsa(ts, pos), Ws.SH{r1, o, fs, ps, fin}, Ws.KL{}, Pk.lenn(St.tsem(ts, S5r.Hc(L))), J.JW{hn, hi, hzI, hE, hNB, mf, hi1, hat1, hO1, hC81, hPw1, {==}, {==}}, hL1, hv2, rec)
      XBE(z, k, ek, zn, hzn, Q, d, eof, I, N, hzI, hE, hNB, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Hb.rP(r1), Hb.rC(r1), Hb.rbuf(r1), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin, ts, L, hPo, hP8, hP1, hC81, Hb.ri.c33(r1, hi1), hvc, S5h.TSWM(ts, l1, l2, os, S5r.Hc(L), hLc, hwt), hxt, t)

# the codes' result mid-stream (B0 = E = N): far is not possible (fwalk's FNO)
def SLU.n(eof: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hk0: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKo: {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(Wh.kk(eof, r, n, pos, lim)), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}, +hP8: {Nat.is_lt(Hb.rP(r), 1n+Nat.add(N, 8n)) == True{} : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0) == W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)) : W.Wz}, +heof: {eof == False{} : Bool}, fr: Sf5c.FR<0, F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), d, Wp.win(z, I, N), n, e, Lt1, l1, nU1, Lt2, l2, nU2, Wh.kk(eof, r, n, pos, lim), fin, Wr.ew(k, eof, N), N, os, pos, os, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r)>) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match eof:
    case True{}:
      Arr.C1.Bool.clash.tf(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), heof)
    case False{}:
      match fr:
        case Sf5c.FAll{+ts, +R, +hvt, +hwt, +hm, +hxt, +res, +hRr, +hkt}:
          match res:
            case (+r1, +ra):
              match ra:
                case (+ex, +rb):
                  match rb:
                    case (+hi1, +hv1):
                      SLU.a(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, False{}, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, j, hL, hv, rec, ih, hk0, hKo, hP8, eo, ts, R, hvt, hwt, hxt, r1, ex, hi1, hv1, hRr, hkt)
        case Sf5c.FEnd{+ts, +R, +hvt, +hwt, +hm, +hxt, +res, +hRr, +hkt}:
          match res:
            case (+r1, +ra):
              match ra:
                case (+ex, +rb):
                  match rb:
                    case (+hi1, +hv1):
                      SLU.e(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, False{}, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, j, hL, hv, rec, ih, hk0, hKo, hP8, eo, ts, R, hvt, hwt, hxt, r1, ex, hi1, hv1, hRr, hkt)
        case Sf5c.FBad{+ts, +Vb, +hvt, +hwt, +hm, +hxt, b}:
          match b:
            case F5.XBad{br, he}:
              +eo2 = Equal.trans(W.Wz, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), False{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, False{}, 0), W.wc_ofc(F.codes(Wh.kk(False{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), W.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos)), eo, Equal.cong(D.Cd, W.Wz, x => W.wc_ofc(x), F.codes(Wh.kk(False{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), D.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), fin), he))
              Sh.BADR(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), q, p, br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), inb, False{}, z, zn, cin, ss, base, acc, lim, J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), False{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, False{}, 0), lim, False{}, 0), inb, False{}, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, W.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos)), lim, False{}, 0), inb, False{}, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, False{}, 0), inb, False{}, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), False{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, False{}, 0), W.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos)), eo2), z, zn, cin, lim, hv))
        case Sf5c.FFar{+ts, +Vf, +q2, +Y, +hvt, +hwt, +hm, +hxt, +hPf, +hOf, +hF, +eY, +hY, +hR, st}:
          Empty.absurd(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Fwk.FNO(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, False{}, N)), N, Y, Vf, q2, eY, hY, hR))

# the codes' result at the input's end (E = N + k, B0 = N + 16): far never says done
def SLU.l(eof: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hk0: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKo: {Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(Wh.kk(eof, r, n, pos, lim)), 258n), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}, +hP8: {Nat.is_lt(Hb.rP(r), 1n+Nat.add(N, 8n)) == True{} : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0) == W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)) : W.Wz}, +heof: {eof == True{} : Bool}, fr: Sf5c.FR<0, F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), d, Wp.win(z, I, N), n, e, Lt1, l1, nU1, Lt2, l2, nU2, Wh.kk(eof, r, n, pos, lim), fin, Wr.ew(k, eof, N), Nat.add(N, 16n), os, pos, os, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, eof, N)), Wr.ew(k, eof, N), r)>) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match eof:
    case False{}:
      Nt.clash.ft(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), heof)
    case True{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          match hx:
            case (+ht1, +ht2):
              match fr:
                case Sf5c.FAll{+ts, +R, +hvt, +hwt, +hm, +hxt, +res, +hRr, +hkt}:
                  match res:
                    case (+r1, +ra):
                      match ra:
                        case (+ex, +rb):
                          match rb:
                            case (+hi1, +hv1):
                              SLU.a(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, True{}, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, (ht1, ht2), hk}, hL, hv, rec, ih, hk0, hKo, hP8, eo, ts, R, hvt, hwt, hxt, r1, ex, hi1, hv1, hRr, hkt)
                case Sf5c.FEnd{+ts, +R, +hvt, +hwt, +hm, +hxt, +res, +hRr, +hkt}:
                  match res:
                    case (+r1, +ra):
                      match ra:
                        case (+ex, +rb):
                          match rb:
                            case (+hi1, +hv1):
                              SLU.e(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, True{}, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, (ht1, ht2), hk}, hL, hv, rec, ih, hk0, hKo, hP8, eo, ts, R, hvt, hwt, hxt, r1, ex, hi1, hv1, hRr, hkt)
                case Sf5c.FBad{+ts, +Vb, +hvt, +hwt, +hm, +hxt, b}:
                  match b:
                    case F5.XBad{br, he}:
                      +eo2 = Equal.trans(W.Wz, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), True{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, True{}, 0), W.wc_ofc(F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), W.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos)), eo, Equal.cong(D.Cd, W.Wz, x => W.wc_ofc(x), F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), D.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), fin), he))
                      Sh.BADR(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), q, p, br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), inb, True{}, z, zn, cin, ss, base, acc, lim, J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), True{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, True{}, 0), lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, W.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos)), lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), True{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, True{}, 0), W.bad(br, Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos)), eo2), z, zn, cin, lim, hv))
                case Sf5c.FFar{+ts, +Vf, +q2, +Y, +hvt, +hwt, +hm, +hxt, +hPf, +hOf, +hF, +eY, +hY, +hR, st}:
                  +hl = Hdr.HLW(z, I, N, d, hzI, hNB)
                  +hNw = Wr.wlen(z, I, N, hzI)
                  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(Wp.win(z, I, N)), hn, Equal.sym(Nat, Pk.lenn(Wp.win(z, I, N)), N, hNw))
                  +eZ = Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE)
                  +hz = Equal.trans(Nat, U64.to_nat(zn), Pk.lenn(z), Nat.add(I, Pk.lenn(Wp.win(z, I, N))), hzn, Equal.trans(Nat, Pk.lenn(z), Nat.add(I, N), Nat.add(I, Pk.lenn(Wp.win(z, I, N))), Equal.sym(Nat, Nat.add(I, N), Pk.lenn(z), eZ), Equal.cong(Nat, Nat, y => Nat.add(I, y), N, Pk.lenn(Wp.win(z, I, N)), Equal.sym(Nat, Pk.lenn(Wp.win(z, I, N)), N, hNw))))
                  +eI = Equal.trans(Nat, Nat.add(I, Nat.add(N, k)), Nat.add(Nat.add(I, N), k), Nat.add(Pk.lenn(z), k), Equal.sym(Nat, Nat.add(Nat.add(I, N), k), Nat.add(I, Nat.add(N, k)), Arr.C4.Nat.add_assoc(I, N, k)), Equal.cong(Nat, Nat, y => Nat.add(y, k), Nat.add(I, N), Pk.lenn(z), eZ))
                  +hIE = Nt.lt.rw(Nat.add(I, Nat.add(N, k)), Nat.add(Pk.lenn(z), k), U64.up(64n, 1n), eI, hzk)
                  +hlB = Nt.le.lt(U32.to_nat(lim), Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), Nt.le.addr(U32.to_nat(lim), 15n), hlim)
                  +hm18 = Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), Lk.Bd(18n)), Nat.is_lt(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), Lk.Bd(e)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), Lk.Bd(y)), 18n, e, Equal.sym(Nat, e, 18n, e18)),
                    Nt.lelt(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), Nat.add(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), U32.to_nat(pos)), U32.to_nat(lim), Nt.le.addr(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), U32.to_nat(pos)), hKo), hlB))
                  +hc = K4065(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), hm18)
                  +hK = HKW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, True{}, N)), N, k, ek, Wp.win(z, I, N), hNw, Y, Vf, eY, hY)
                  sr = FENTW(d, hd29, Wp.win(z, I, N), hl, n, hn2, N, hNw, hNB, k, ek, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, 0, e, Wh.kk(True{}, r, n, pos, lim), hc, fin, q2, St.tsem(ts, os), Hb.tsa(ts, pos), Y, Vf, eY, hY, hK, F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0), st)
                  +hf = FARDW(p, q, d, hd29, Wp.win(z, I, N), hl, n, hn2, N, hNw, hNB, k, ek, Q, hQ, S.blen(Vf), hK, lim, z, zn, cin, I, inb, hi, U64.up(64n, 1n), {==}, hz, hIE, W.wc_ofc(F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), sr, ss, base, acc)
                  +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), True{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, True{}, 0), lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, W.wc_ofc(F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), True{}), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, True{}, 0), W.wc_ofc(F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), eo), z, zn, cin, lim, hv)
                  Dv = Wd.drive(p, Wd.dw_after(W.run(q, W.wc_ofc(F.codes(Wh.kk(True{}, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)), lim, True{}, 0), inb, True{}, z, zn, cin, ss, base, acc), z, zn, cin, lim)
                  Nt.clash.ft(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Equal.trans(Bool, False{}, Fwk.dv(Dv), True{}, Equal.sym(Bool, Fwk.dv(Dv), False{}, hf), Equal.trans(Bool, Fwk.dv(Dv), J.dd(Dv), True{}, DDV(Dv), hv2)))

# the codes run (room and budget for k > 0 symbols): sf5c's G4F with no
# limit (mfl = 0) on the slice's view, then its result
def SLU.g(eof: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +e1: {U32.is_eq(Wh.kr(pos, lim), 0) == False{} : Bool}, +e2: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0) == W.wc_ofc(F.codes(Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0)) : W.Wz}) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match eof:
    case False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          match hx:
            case (+ht1, +ht2):
              +hl = Hdr.HLW(z, I, N, d, hzI, hNB)
              +hNw = Wr.wlen(z, I, N, hzI)
              +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(Wp.win(z, I, N)), hn, Equal.sym(Nat, Pk.lenn(Wp.win(z, I, N)), N, hNw))
              +hEd = Hdr.HEW(False{}, k, N, d, hd29, ek, hNB)
              +h3e = Equal.trans(Bool, Nat.is_lt(3n+e, 32n), Nat.is_lt(3n+18n, 32n), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(3n+y, 32n), e, 18n, e18), {==})
              +h15e = Equal.trans(Bool, Nat.is_lt(e, 15n), Nat.is_lt(18n, 15n), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 15n), e, 18n, e18), {==})
              +hMl = Equal.sym(Nat, Nat.add(Pk.lenn(os), U32.to_nat(0)), Pk.lenn(os), Nt.add.comm(Pk.lenn(os), 0n))
              +hKo = Wsl.SLo(pos, lim, Wh.kk(False{}, r, n, pos, lim), Wsl.min.l(Wh.kr(pos, lim), Wh.ki(Wh.bud(False{}, Hb.rpos(r), n))), e1)
              +eR = Equal.trans(Nat, Nat.add(F4.R258(U32.to_nat(Wh.kk(False{}, r, n, pos, lim))), Pk.lenn(os)), Nat.add(Nat.mul(U32.to_nat(Wh.kk(False{}, r, n, pos, lim)), 258n), Pk.lenn(os)), Nat.add(Nat.mul(U32.to_nat(Wh.kk(False{}, r, n, pos, lim)), 258n), U32.to_nat(pos)), Equal.cong(Nat, Nat, y => Nat.add(y, Pk.lenn(os)), F4.R258(U32.to_nat(Wh.kk(False{}, r, n, pos, lim))), Nat.mul(U32.to_nat(Wh.kk(False{}, r, n, pos, lim)), 258n), R258E(U32.to_nat(Wh.kk(False{}, r, n, pos, lim)))), Equal.cong(Nat, Nat, y => Nat.add(Nat.mul(U32.to_nat(Wh.kk(False{}, r, n, pos, lim)), 258n), y), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)))
              +hO0 = L15(Nat.add(F4.R258(U32.to_nat(Wh.kk(False{}, r, n, pos, lim))), Pk.lenn(os)), U32.to_nat(lim), Lk.Bd(e), Nt.le.rw(Nat.add(F4.R258(U32.to_nat(Wh.kk(False{}, r, n, pos, lim))), Pk.lenn(os)), Nat.add(Nat.mul(U32.to_nat(Wh.kk(False{}, r, n, pos, lim)), 258n), U32.to_nat(pos)), U32.to_nat(lim), eR, hKo), hlim)
              +hN64 = Sd.N64B(N, d, hd29, hNB)
              +hb = Wsl.SLi(Wh.bud(False{}, Hb.rpos(r), n), Wh.kk(False{}, r, n, pos, lim), Wsl.min.r(Wh.kr(pos, lim), Wh.ki(Wh.bud(False{}, Hb.rpos(r), n))), e2)
              +hbE = BUDE(False{}, Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hr), hn, hN64, k, K72W(k, ek))
              +hR = HRV(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, False{}, N)), Wr.ew(k, False{}, N), r, Wh.kk(False{}, r, n, pos, lim), Wh.bud(False{}, Hb.rpos(r), n), hb, hbE)
              +hP8 = Nt.le.trans(Hb.rP(r), N, Nat.add(N, 8n), Nt.nlt.le(Hb.rP(r), N, hPw), Nt.le.addr(N, 8n))
              +hBd = Nt.le.trans(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hNB)
              +hBE = Nt.le.refl(N)
              +Y = Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, False{}, N)), Wr.ew(k, False{}, N), r)
              +eY = EYN(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, False{}, N)), Wr.ew(k, False{}, N), Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, False{}, N)), Wr.ew(k, False{}, N), r))
              SLU.n(False{}, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, (ht1, ht2), hk}, hL, hv, rec, ih, e2, hKo, hP8, eo, {==}, Sf5c.G4F(0, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, Wp.win(z, I, N), hl, n, hn2, 29n, {==}, Wr.ew(k, False{}, N), hEd, N, hBd, hBE, e, he, h2e, h3e, h15e, fin, Wh.kk(False{}, r, n, pos, lim), r, hr, os, pos, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, False{}, N)), Wr.ew(k, False{}, N), r), os, hat, hMl, hO0, hR, Y, eY, {==}))
    case True{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          match hx:
            case (+ht1, +ht2):
              +hl = Hdr.HLW(z, I, N, d, hzI, hNB)
              +hNw = Wr.wlen(z, I, N, hzI)
              +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(Wp.win(z, I, N)), hn, Equal.sym(Nat, Pk.lenn(Wp.win(z, I, N)), N, hNw))
              +hEd = Hdr.HEW(True{}, k, N, d, hd29, ek, hNB)
              +h3e = Equal.trans(Bool, Nat.is_lt(3n+e, 32n), Nat.is_lt(3n+18n, 32n), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(3n+y, 32n), e, 18n, e18), {==})
              +h15e = Equal.trans(Bool, Nat.is_lt(e, 15n), Nat.is_lt(18n, 15n), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 15n), e, 18n, e18), {==})
              +hMl = Equal.sym(Nat, Nat.add(Pk.lenn(os), U32.to_nat(0)), Pk.lenn(os), Nt.add.comm(Pk.lenn(os), 0n))
              +hKo = Wsl.SLo(pos, lim, Wh.kk(True{}, r, n, pos, lim), Wsl.min.l(Wh.kr(pos, lim), Wh.ki(Wh.bud(True{}, Hb.rpos(r), n))), e1)
              +eR = Equal.trans(Nat, Nat.add(F4.R258(U32.to_nat(Wh.kk(True{}, r, n, pos, lim))), Pk.lenn(os)), Nat.add(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), Pk.lenn(os)), Nat.add(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), U32.to_nat(pos)), Equal.cong(Nat, Nat, y => Nat.add(y, Pk.lenn(os)), F4.R258(U32.to_nat(Wh.kk(True{}, r, n, pos, lim))), Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), R258E(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)))), Equal.cong(Nat, Nat, y => Nat.add(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), y), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)))
              +hO0 = L15(Nat.add(F4.R258(U32.to_nat(Wh.kk(True{}, r, n, pos, lim))), Pk.lenn(os)), U32.to_nat(lim), Lk.Bd(e), Nt.le.rw(Nat.add(F4.R258(U32.to_nat(Wh.kk(True{}, r, n, pos, lim))), Pk.lenn(os)), Nat.add(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 258n), U32.to_nat(pos)), U32.to_nat(lim), eR, hKo), hlim)
              +hN64 = Sd.N64B(N, d, hd29, hNB)
              +hb = Wsl.SLi(Wh.bud(True{}, Hb.rpos(r), n), Wh.kk(True{}, r, n, pos, lim), Wsl.min.r(Wh.kr(pos, lim), Wh.ki(Wh.bud(True{}, Hb.rpos(r), n))), e2)
              +hbE = BUDE(True{}, Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hr), hn, hN64, k, K72W(k, ek))
              +hR = HRV(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, True{}, N)), Wr.ew(k, True{}, N), r, Wh.kk(True{}, r, n, pos, lim), Wh.bud(True{}, Hb.rpos(r), n), hb, hbE)
              +h8 = Nt.le.lt(Nat.add(N, 8n), Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(N, 8n, 64n, {==}), hN64)
              +hb0 = Nt.lt.le(16n, 0n, U32.to_nat(Wh.bud(True{}, Hb.rpos(r), n)), {==}, Nt.le.trans(16n, Nat.add(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 6n), 16n), U32.to_nat(Wh.bud(True{}, Hb.rpos(r), n)), Nt.le.addl(Nat.mul(U32.to_nat(Wh.kk(True{}, r, n, pos, lim)), 6n), 16n), hb))
              +hP8 = BUDP.t(U32.is_lt((n + 8 : U32), Hb.rpos(r)), Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hr), hn, h8, {==}, hb0)
              +hBd = Nt.le.rw(Nat.add(N, 16n), Nat.add(16n, N), Lk.Bd(d), Nt.add.comm(N, 16n), hNB)
              +hBE = Nt.add.le.r(N, 16n, k, K16W(k, ek))
              +Y = Rd.VW(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, True{}, N)), Nat.add(N, 16n), Hb.rP(r), Hb.rC(r), Hb.rbuf(r))
              +eY = VSP(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, True{}, N)), Wr.ew(k, True{}, N), Nat.add(N, 16n), Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Nt.le.trans(Hb.rP(r), Nat.add(N, 8n), Nat.add(N, 16n), hP8, Nt.add.le.r(N, 8n, 16n, {==})), hBE)
              SLU.l(True{}, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, (ht1, ht2), hk}, hL, hv, rec, ih, e2, hKo, hP8, eo, {==}, Sf5c.G4F(0, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, Wp.win(z, I, N), hl, n, hn2, 29n, {==}, Wr.ew(k, True{}, N), hEd, Nat.add(N, 16n), hBd, hBE, e, he, h2e, h3e, h15e, fin, Wh.kk(True{}, r, n, pos, lim), r, hr, os, pos, Hb.rview(Fc.cy(d, Wp.win(z, I, N), Wr.ew(k, True{}, N)), Wr.ew(k, True{}, N), r), os, hat, hMl, hO0, hR, Y, eY, {==}))

# the input short (no symbol in the budget): at the input's end the drive
# ends not done; mid-stream fewer than 1024 bytes past the reader (kin)
def SLU.i(eof: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +e1: {U32.is_eq(Wh.kr(pos, lim), 0) == False{} : Bool}, +e2: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == True{} : Bool}, +hv1: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, +hv2: {J.dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match eof:
    case True{}:
      J.DNO(J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), p, acc, U64.zero(), z, zn, cin, lim, hv2)
    case False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          +m1 = We.MINZ(Wh.kr(pos, lim), Wh.ki(Wh.bud(False{}, Hb.rpos(r), n)), e1, e2)
          +m2 = We.KIZ(Wh.bud(False{}, Hb.rpos(r), n), m1)
          +m4 = We.LOW(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hr), hn, m2)
          ih(os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, m4}, hL, hv1, rec)

# the slice by its two checks: no room (full), no symbol (short), else the
# codes
def SLU.r(c1: Bool, c2: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +e1: {U32.is_eq(Wh.kr(pos, lim), 0) == c1 : Bool}, +e2: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == c2 : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0) == W.wc_run(c1, c2, True{}, Wh.kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, 0) : W.Wz}) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  match c1 c2:
    case True{} True{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          ih(os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, {==}}, hL, J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), eo), z, zn, cin, lim, hv), rec)
    case True{} False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          ih(os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, {==}}, hL, J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), eo), z, zn, cin, lim, hv), rec)
    case False{} True{}:
      +hv1 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), eo), z, zn, cin, lim, hv)
      +e3 = Equal.trans(W.Wz, W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, x => W.run(q, x, lim, eof, 0), W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), eo), Sh.RSTOP(q, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, fin, lim, eof, 0))
      +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(y, inb, eof, z, zn, cin, ss, base, acc), W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), e3), z, zn, cin, lim, hv)
      SLU.i(eof, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, j, hL, rec, ih, e1, e2, hv1, hv2)
    case False{} False{}:
      SLU.g(eof, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, j, hL, hv, rec, ih, e1, e2, eo)

# Exported: one slice in a Huffman block's codes
def SLU(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +us0: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}):
  SLU.r(U32.is_eq(Wh.kr(pos, lim), 0), U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0), q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, j, hL, hv, rec, ih, {==}, {==}, {==})
