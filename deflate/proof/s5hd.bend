# Soundness S5, a header slice with its budget (PROOF-PLAN xsd 27): one slice from a live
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

# a view's end: N, or N + k at the input's end
def EWK(eof: Bool, +k: Nat, +N: Nat) -> {Nat.is_lt(Wr.ew(k, eof, N), 1n+Nat.add(N, k)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.refl(Nat.add(N, k))
    case False{}:
      Nt.le.addr(N, k)

# N + k <= Bd(d) + 2^17 < Bd(29)
def HEW(+eof: Bool, +k: Nat, +N: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +hNB: {Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Wr.ew(k, eof, N), Lk.Bd(29n)) == True{} : Bool}:
  +hN = Nt.le.trans(N, Nat.add(17n, N), Lk.Bd(d), Nt.le.addl(17n, N), hNB)
  +h1 = Nt.add.le.l(N, Lk.Bd(d), k, hN)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Lk.Bd(d), k), Lk.Bd(29n)), Nat.is_lt(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(29n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(Lk.Bd(d), x), Lk.Bd(29n)), k, Arr.AR.P2(17n), Equal.sym(Nat, Arr.AR.P2(17n), k, ek)), Fcl.HED(d, 29n, hd29, {==}))
  Nt.le.lt(Wr.ew(k, eof, N), Nat.add(Lk.Bd(d), k), Lk.Bd(29n), Nt.le.trans(Wr.ew(k, eof, N), Nat.add(N, k), Nat.add(Lk.Bd(d), k), EWK(eof, k, N), h1), h2)

# the window is shorter than Bd(d)
def HLW(+z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hNB: {Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Wp.win(z, I, N)), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.rw(Pk.lenn(Wp.win(z, I, N)), N, Lk.Bd(d), Wr.wlen(z, I, N, hzI), Nt.lt.le(Nat.add(17n, N), N, Lk.Bd(d), Nt.le.addl(16n, N), hNB))

# a ~ eof: the window reaches z's end at the input's end
def HEO(eof: Bool, +x: Bool, +h: {x == eof : Bool}) -> {Bool.or(Bool.not(eof), x) == True{} : Bool}:
  match eof:
    case True{}:
      h
    case False{}:
      {==}

# a reader within the view's end: within z's view
def PEZ(eof: Bool, +z: List<&2, U32>, +k: Nat, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hPw: {Nat.is_lt(Wr.ew(k, eof, N), P) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, P)) == False{} : Bool}:
  +hz = J.PZK(eof, z, k, I, N, P, hzI, hE, hPw)
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, P)), Nat.is_lt(Nat.add(Pk.lenn(z), k), Nat.add(I, P)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, k), Nat.add(I, P)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z)), Nt.le.nlt(Nat.add(I, P), Nat.add(Pk.lenn(z), k), hz))

# c + a <= c + b gives a <= b
def LECL(c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(c, a), 1n+Nat.add(c, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+cp):
      LECL(cp, a, b, h)

# a + c <= b + c gives a <= b
def LECR(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(Nat.add(a, c), 1n+Nat.add(b, c)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  +h1 = Nt.le.rw(Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Nt.add.comm(c, a), Nt.le.rwb(Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), Nt.add.comm(b, c), h))
  LECL(c, a, b, h1)

# the buffer within the bytes before the reader, carried over a step's
# bits: C <= 8 Pa gives C2 <= 8 Pa2 (both readers within z's view)
def C8V(+z: List<&2, U32>, +k: Nat, +Pa: Nat, +C: Nat, +buf: U32, +X: List<&2, Bool>, +Pa2: Nat, +C2: Nat, +buf2: U32, +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(X, S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>},
    +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}, +hPE2: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa2) == False{} : Bool}) -> {Nat.is_lt(C2, 1n+Ta.d8(Pa2)) == True{} : Bool}:
  +Ez = Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)
  +M2 = Nat.sub(Ez, Pa2)
  +V1 = S5r.zv(z, k, Pa, C, buf)
  +V2 = S5r.zv(z, k, Pa2, C2, buf2)
  +l0 = S5r.ZVLE(z, k, Pa, C, buf, hC, hPE)
  +l1 = Nt.le.rwb(S.blen(V2), Nat.add(S.blen(X), S.blen(V2)), S.blen(V1), Equal.sym(Nat, S.blen(V1), Nat.add(S.blen(X), S.blen(V2)), Bk.ZLA(z, k, Pa, C, buf, X, Pa2, C2, buf2, hv0)), Nt.le.addl(S.blen(X), S.blen(V2)))
  +l2 = Nt.le.rw(Nat.add(C2, Ta.d8(M2)), S.blen(V2), Ta.d8(Ez), Equal.sym(Nat, S.blen(V2), Nat.add(C2, Ta.d8(M2)), S5r.ZVL(z, k, Pa2, C2, buf2)), Nt.le.trans(S.blen(V2), S.blen(V1), Ta.d8(Ez), l1, l0))
  +eE = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(Pa2, M2)), Nat.add(Ta.d8(Pa2), Ta.d8(M2)), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(Pa2, M2), Equal.sym(Nat, Nat.add(Pa2, M2), Ez, Z.add.sub(Pa2, Ez, hPE2))), Ta.d8.add(Pa2, M2))
  LECR(C2, Ta.d8(Pa2), Ta.d8(M2), Nt.le.rwb(Nat.add(C2, Ta.d8(M2)), Ta.d8(Ez), Nat.add(Ta.d8(Pa2), Ta.d8(M2)), eE, l2))

# a >= P + K gives a - P >= K
def SUBM(a: Nat, P: Nat, +K: Nat, +h: {Nat.is_lt(a, Nat.add(P, K)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(a, P), K) == False{} : Bool}:
  match a P:
    case 0n 0n:
      h
    case 1n+(+ap) 0n:
      h
    case 0n 1n+(+pp):
      Nt.clash.ft({Nat.is_lt(Nat.sub(0n, 1n+pp), K) == False{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(1n+pp, K)), False{}, h))
    case 1n+(+ap) 1n+(+pp):
      SUBM(ap, pp, K, h)

def U8() -> {U32.to_nat(8) == 8n : Nat}:
  {==}

# at the input's end a header runs only up to 8 bytes past it
def P8.go(c: Bool, +p: U32, +n: U32, +av: U32, +e: {U32.is_lt((n + 8 : U32), p) == c : Bool}, +h: {U32.is_le(1, D.pick(c, 0, av)) == True{} : Bool}) -> {U32.is_lt((n + 8 : U32), p) == False{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({U32.is_lt((n + 8 : U32), p) == False{} : Bool}, h)
    case False{}:
      e

def P8(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h8: {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +h: {U32.is_le(1, Wh.bud(True{}, p, n)) == True{} : Bool}) -> {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}:
  +h0 = Nt.u.nlt((n + 8 : U32), p, P8.go(U32.is_lt((n + 8 : U32), p), p, n, (D.pick(U32.is_lt(p, n), (n - p : U32), 0) + 64 : U32), {==}, h))
  +eN = Equal.trans(Nat, Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, U32.to_nat(8)), Nat.add(N, 8n), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(8)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, x => Nat.add(N, x), U32.to_nat(8), 8n, U8()))
  +h8b = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(8)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), eN), h8)
  +eA = Equal.trans(Nat, U32.to_nat((n + 8 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), Arr.BP.U.add(n, 8, h8b), eN)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), False{}, Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), Nat.add(N, 8n), U32.to_nat((n + 8 : U32)), Equal.sym(Nat, U32.to_nat((n + 8 : U32)), Nat.add(N, 8n), eA)), Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat((n + 8 : U32)), x), P, U32.to_nat(p), Equal.sym(Nat, U32.to_nat(p), P, hp))), h0)
  Nt.nlt.le(P, Nat.add(N, 8n), h1)

def HXLE() -> {Nat.is_lt(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), 1n+Nat.mul(587n, 8n)) == True{} : Bool}:
  {==}

def HXK() -> {Nat.is_lt(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), 1n+Nat.mul(Arr.AR.P2(10n), 8n)) == True{} : Bool}:
  {==}

def K595() -> {Nat.is_lt(595n, 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

# Exported: the header's view with the budget: mid-stream 1024 bytes past
# the reader, at the input's end at most 8 past N with k past N
def VLH(eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +h8: {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hok: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == True{} : Bool}) -> {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r)), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}:
  match eof:
    case True{}:
      +P = Hb.rP(r)
      +hP = P8(Hb.rpos(r), n, P, N, Hb.ri.P(r, hi), hn, h8, hok)
      +hk = Nt.le.rwb(595n, Arr.AR.P2(17n), k, ek, K595())
      +a1 = Nt.add.le.l(P, Nat.add(N, 8n), 587n, hP)
      +e2 = Arr.C4.Nat.add_assoc(N, 8n, 587n)
      +a2 = Nt.le.rwb(Nat.add(P, 587n), Nat.add(Nat.add(N, 8n), 587n), Nat.add(N, 595n), e2, a1)
      +a3 = Nt.le.trans(Nat.add(P, 587n), Nat.add(N, 595n), Nat.add(N, k), a2, Nt.add.le.r(N, 595n, k, hk))
      +hS = SUBM(Nat.add(N, k), P, 587n, Nt.le.nlt(Nat.add(P, 587n), Nat.add(N, k), a3))
      +SP = Nat.sub(Nat.add(N, k), P)
      +l1 = Wsl.mul.lec(587n, SP, 8n, Nt.nlt.le(587n, SP, hS))
      +l2 = Nt.le.trans(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), Nat.mul(587n, 8n), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), HXLE(), Nt.le.trans(Nat.mul(587n, 8n), Nat.mul(SP, 8n), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), l1, Nt.le.addl(Hb.rC(r), Nat.mul(SP, 8n))))
      +l3 = Nt.le.rwb(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), S.blen(Hb.rview(Wp.win(z, I, N), Nat.add(N, k), r)), Equal.sym(Nat, S.blen(Hb.rview(Wp.win(z, I, N), Nat.add(N, k), r)), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), Dc.vw.len(Wp.win(z, I, N), Nat.add(N, k), P, Hb.rC(r), Hb.rbuf(r))), l2)
      Nt.le.nlt(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), S.blen(Hb.rview(Wp.win(z, I, N), Nat.add(N, k), r)), l3)
    case False{}:
      +p = Hb.rpos(r)
      +av = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +SP = Nat.sub(N, Hb.rP(r))
      +C = Hb.rC(r)
      +V = Hb.rview(Wp.win(z, I, N), N, r)
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), SP,
        Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn),
        Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), Hb.rP(r), Hb.ri.P(r, hi)))
      +hB = Nt.le.rwb(U32.to_nat(av), Nat.sub(U32.to_nat(n), U32.to_nat(p)), SP, eS, Wr.BUD(p, n))
      +h0 = Nt.not.t(Nat.is_lt(U32.to_nat(av), U32.to_nat(1024)), Equal.trans(Bool, True{}, U32.is_le(1024, av), Bool.not(Nat.is_lt(U32.to_nat(av), U32.to_nat(1024))), Equal.sym(Bool, U32.is_le(1024, av), True{}, hok), Arr.BP.U.le(1024, av)))
      +h1 = Nt.le.rw(Arr.AR.P2(10n), U32.to_nat(1024), U32.to_nat(av), Equal.sym(Nat, U32.to_nat(1024), Arr.AR.P2(10n), Wh.e1024()), Nt.nlt.le(U32.to_nat(1024), U32.to_nat(av), h0))
      +l1 = Nt.le.trans(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), Nat.mul(Arr.AR.P2(10n), 8n), Nat.mul(SP, 8n), HXK(), Wsl.mul.lec(Arr.AR.P2(10n), SP, 8n, Nt.le.trans(Arr.AR.P2(10n), U32.to_nat(av), SP, h1, hB)))
      +l2 = Nt.le.trans(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), Nat.mul(SP, 8n), Nat.add(C, Nat.mul(SP, 8n)), l1, Nt.le.addl(C, Nat.mul(SP, 8n)))
      +l3 = Nt.le.rwb(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), Nat.add(C, Nat.mul(SP, 8n)), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(C, Nat.mul(SP, 8n)), Dc.vw.len(Wp.win(z, I, N), N, Hb.rP(r), C, Hb.rbuf(r))), l2)
      Nt.le.nlt(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), S.blen(V), l3)

# Headers with the budget
# -----------------------

# a fixed block's header: its 3 bits; the slice is in the block (the fixed
# tables), RT there gives RT here (s5bk's BF)
def SLHF(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hl: {Nat.is_lt(Pk.lenn(Wp.win(z, I, N)), Lk.Bd(d)) == True{} : Bool}, +hn2: {U32.to_nat(n) == Pk.lenn(Wp.win(z, I, N)) : Nat}, +hEd: {Nat.is_lt(Wr.ew(k, eof, N), Lk.Bd(29n)) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r)), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +e1: {W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0) == W.sl_head(True{}, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos) : W.Wz}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv3: {Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}) -> J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, False{}}):
  match j:
    case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
      +eqW = Fh.WFXg(d, hd, 29n, {==}, Wp.win(z, I, N), hl, n, hn2, Wr.ew(k, eof, N), hEd, r, hr, fin, R, hR, hv3, Arr.AR.toArr(Pk.packr(e, os)), pos)
      +eqH = Equal.cong(D.Hs, W.Wz, x => W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{x}, fin}, D.fixed_rich(), D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})}, hh)
      +eqA = Equal.trans(W.Wz, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), W.sl_head(True{}, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{Hb.rk(Wp.win(z, I, N), 3n, 3n, r), lf, ld, [], fin, o, fs, ps, dF1, FL, 288, dF2, FD, 30}, Ws.KL{}), e1, Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.fixed_rich()}, fin}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{Hb.rk(Wp.win(z, I, N), 3n, 3n, r), lf, ld, [], fin, o, fs, ps, dF1, FL, 288, dF2, FD, 30}, Ws.KL{}), eqW, eqH))
      +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{Hb.rk(Wp.win(z, I, N), 3n, 3n, r), lf, ld, [], fin, o, fs, ps, dF1, FL, 288, dF2, FD, 30}, Ws.KL{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SU{Hb.rk(Wp.win(z, I, N), 3n, 3n, r), lf, ld, [], fin, o, fs, ps, dF1, FL, 288, dF2, FD, 30}, Ws.KL{}), eqA), z, zn, cin, lim, hv)
      +h128 = V6.GE.tr(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r)), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), 128n, hV, {==})
      +h131 = V6.GE.tr(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r)), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), 131n, hV, {==})
      +hr3 = Sh1.SHB.ig(d, hd, 29n, {==}, Wp.win(z, I, N), hl, n, hn2, Wr.ew(k, eof, N), hEd, r, hr, h131)
      +hvb = Equal.trans(List<&2, Bool>, Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r), S.app(S.bitsn(3n, Hb.hfx(fin)), R), S.app([fin, True{}, False{}], R), hv3, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, R), S.bitsn(3n, Hb.hfx(fin)), [fin, True{}, False{}], Hb.hfx.bits(fin)))
      +eR = Tr.HV3(Wp.win(z, I, N), Wr.ew(k, eof, N), r, hr, h128, fin, True{}, False{}, R, hvb)
      +hR3 = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), 128n), Nat.is_lt(S.blen(R), 128n), False{}, Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), R, Equal.sym(List<&2, Bool>, R, Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), eR)), hR)
      +hP3 = Wr.PIN(Wp.win(z, I, N), Wr.ew(k, eof, N), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.ri.c33(Hb.rk(Wp.win(z, I, N), 3n, 3n, r), hr3), hR3)
      +hvw = Equal.trans(List<&2, Bool>, Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), r), S.app([fin, True{}, False{}], R), S.app([fin, True{}, False{}], Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), hvb, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app([fin, True{}, False{}], x), R, Hb.rview(Wp.win(z, I, N), Wr.ew(k, eof, N), Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), eR))
      +hX = Tr.HT(eof, z, k, I, N, HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Wh.HPX(k, eof, N, Hb.rP(r), Nt.nlt.le(Hb.rP(r), Wr.ew(k, eof, N), hPw)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Wh.HPX(k, eof, N, Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Nt.nlt.le(Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Wr.ew(k, eof, N), hP3)), [fin, True{}, False{}], hvw)
      +hPa = PEZ(eof, z, k, I, N, Hb.rP(r), hzI, hE, hPw)
      +hPa3 = PEZ(eof, z, k, I, N, Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), hzI, hE, hP3)
      +hC3 = C8V(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), [fin, True{}, False{}], Nat.add(I, Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), hX, hC8, hPa, hPa3)
      t = ih(os, pos, Ws.SU{Hb.rk(Wp.win(z, I, N), 3n, 3n, r), lf, ld, [], fin, o, fs, ps, dF1, FL, 288, dF2, FD, 30}, Ws.KL{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr3, hat, hO, hC3, hP3, (hF1, hF2), {==}}, hL, hv2, rec)
      +eD = Equal.trans(S5r.SD, S5r.DU{dF1, FL, lf, 288, dF2, FD, ld, 30, fin}, S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, ld, 30, fin}, S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, St.fixdst(), 30, fin}, Equal.cong(List<&2, Nat>, S5r.SD, x => S5r.DU{dF1, FL, x, 288, dF2, FD, ld, 30, fin}, lf, St.fixlit(), Equal.sym(List<&2, Nat>, St.fixlit(), lf, ef)), Equal.cong(List<&2, Nat>, S5r.SD, x => S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, x, 30, fin}, ld, St.fixdst(), Equal.sym(List<&2, Nat>, St.fixdst(), ld, ed)))
      t2 = J.TRD(z, k, zn, Q, Nat.add(I, Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), L, S5r.DU{dF1, FL, lf, 288, dF2, FD, ld, 30, fin}, S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, St.fixdst(), 30, fin}, eD, t)
      Bk.BF(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), Nat.add(I, Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), L, dF1, FL, 288, dF2, FD, 30, fin, hX, hC8, hPa, t2)
