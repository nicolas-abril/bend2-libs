# S5's far walk, the caller's side: the numbers fwalk's lemmas take, in the
# input's last window (N = its bytes, N + 17 <= Bd(d), d < 29 by
# inputs_ok's two modes), with the cyclic view's end E = Bd(d) + 2^17 and
# its depth dE = 29 (E < Bd(29) = 2^31). hMh / hMf: past N + 8 the view
# still has 2^20 bits, room for a header and for 8 symbols; hRm: a slice's
# cap is at most 4064 (room / 258), and FFar's view Vf = Y ++ byt(cy, E,
# Bd(d)) has 8 * 2^17 bits from Bd(d) on, room for cap symbols. FENTL
# (FENT) and FARD (FRUN, FDA, FDG) take only the window's own facts. The
# exponents stay abstract (no closed Bd(29) is ever reduced): the only
# closed computations are three bounds against 8 * 2^17.
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./rbits.bend as RB
import ./sh3.bend as Sh3
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ./ffr.bend as Fr
import ./fhd.bend as Fh
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./floopc.bend as Flc
import ./fwalk.bend as Fwk
import ../wdrive.bend as Wd
import ../window.bend as W
import ../deflate.bend as D
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# Numbers
# -------

# powers of two grow with the exponent (or stay)
def P2LE(+e: Nat, +f: Nat, +h: {Nat.is_lt(e, 1n+f) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(e), 1n+Arr.AR.P2(f)) == True{} : Bool}:
  match e:
    case 0n:
      Arr.AR.p2.pos(f)
    case 1n+(+a):
      match f:
        case 0n:
          Nt.clash.lt0({Nat.is_lt(Arr.AR.P2(1n+a), 1n+Arr.AR.P2(0n)) == True{} : Bool}, a, h)
        case 1n+(+b):
          Nt.DM(Arr.AR.P2(a), Arr.AR.P2(b), P2LE(a, b, h))

# a <= B: (B + P) - a = (B - a) + P
def SUBA(+a: Nat, +B: Nat, +P: Nat, +h: {Nat.is_lt(a, 1n+B) == True{} : Bool}) -> {Nat.sub(Nat.add(B, P), a) == Nat.add(Nat.sub(B, a), P) : Nat}:
  match a:
    case 0n:
      Equal.trans(Nat, Nat.sub(Nat.add(B, P), 0n), Nat.add(B, P), Nat.add(Nat.sub(B, 0n), P), Fwk.S0(Nat.add(B, P)),
        Equal.cong(Nat, Nat, t => Nat.add(t, P), B, Nat.sub(B, 0n), Equal.sym(Nat, Nat.sub(B, 0n), B, Fwk.S0(B))))
    case 1n+(+a1):
      match B:
        case 0n:
          Nt.clash.lt0({Nat.sub(Nat.add(0n, P), 1n+a1) == Nat.add(Nat.sub(0n, 1n+a1), P) : Nat}, a1, h)
        case 1n+(+b1):
          SUBA(a1, b1, P, h)

# N + 17 <= B: P <= (B + P) - (N + 8)
def GEP(+N: Nat, +B: Nat, +P: Nat, +h: {Nat.is_lt(Nat.add(N, 17n), 1n+B) == True{} : Bool}) -> {Nat.is_lt(P, 1n+Nat.sub(Nat.add(B, P), Nat.add(N, 8n))) == True{} : Bool}:
  +h8 = Nt.le.trans(Nat.add(N, 8n), Nat.add(N, 17n), B, Nt.add.le.r(N, 8n, 17n, {==}), h)
  Nt.le.rwb(P, Nat.add(Nat.sub(B, Nat.add(N, 8n)), P), Nat.sub(Nat.add(B, P), Nat.add(N, 8n)), Equal.sym(Nat, Nat.sub(Nat.add(B, P), Nat.add(N, 8n)), Nat.add(Nat.sub(B, Nat.add(N, 8n)), P), SUBA(Nat.add(N, 8n), B, P, h8)),
    Nt.le.addl(Nat.sub(B, Nat.add(N, 8n)), P))

# (B + P) - B = P
def SUBB(+B: Nat, +P: Nat) -> {Nat.sub(Nat.add(B, P), B) == P : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(B, P), B), Nat.add(Nat.sub(B, B), P), P, SUBA(B, B, P, Nt.le.refl(B)),
    Equal.cong(Nat, Nat, t => Nat.add(t, P), Nat.sub(B, B), 0n, Fwk.SSELF(B)))

# the three closed bounds: a header's view, 8 symbols', 4064 symbols'
def CH() -> {Nat.is_lt(Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), 1n+Nat.mul(Arr.AR.P2(17n), 8n)) == True{} : Bool}:
  {==}

def CF() -> {Nat.is_lt(Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n)), 1n+Nat.mul(Arr.AR.P2(17n), 8n)) == True{} : Bool}:
  {==}

def CR() -> {Nat.is_lt(Nat.add(Fz.N52(4064n), Nat.add(Ffl.N80(4065n), 200n)), 1n+Nat.mul(Arr.AR.P2(17n), 8n)) == True{} : Bool}:
  {==}

# M <= 8 * 2^17 <= 8 (E - (N + 8)): the view past N + 8 is not below M
def RMM(+N: Nat, +B: Nat, +M: Nat, +hM: {Nat.is_lt(M, 1n+Nat.mul(Arr.AR.P2(17n), 8n)) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(N, 17n), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(Nat.sub(Nat.add(B, Arr.AR.P2(17n)), Nat.add(N, 8n)), 8n), M) == False{} : Bool}:
  +X = Nat.sub(Nat.add(B, Arr.AR.P2(17n)), Nat.add(N, 8n))
  Nt.le.flip(M, Nat.mul(X, 8n), Nt.le.trans(M, Nat.mul(Arr.AR.P2(17n), 8n), Nat.mul(X, 8n), hM, Fwk.MR8(Arr.AR.P2(17n), X, GEP(N, B, Arr.AR.P2(17n), h))))

# Bd's two forms
def BD2(+d: Nat) -> {Lk.Bd(d) == Arr.AR.P2(2n+d) : Nat}:
  {==}

def BDE(+dE: Nat) -> {Lk.Bd(dE) == Nat.double(Arr.AR.P2(1n+dE)) : Nat}:
  {==}

# Exported: E = Bd(d) + 2^17 is below Bd(dE) for d < dE, 17 < 1 + dE
def HED(+d: Nat, +dE: Nat, +hd: {Nat.is_lt(d, dE) == True{} : Bool}, +h17: {Nat.is_lt(17n, 1n+dE) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(dE)) == True{} : Bool}:
  +X = Nat.add(Arr.AR.P2(2n+d), Arr.AR.P2(17n))
  +c = Nt.addlt(Arr.AR.P2(2n+d), Arr.AR.P2(17n), Arr.AR.P2(1n+dE), P2LE(2n+d, 1n+dE, hd), Arr.AR.p2.lt(17n, 1n+dE, h17))
  +e1 = Equal.cong(Nat, Nat, t => Nat.add(t, Arr.AR.P2(17n)), Lk.Bd(d), Arr.AR.P2(2n+d), BD2(d))
  Nt.lt.sub2(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(dE), Nat.double(Arr.AR.P2(1n+dE)), BDE(dE), Nt.lt.rw(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), X, Nat.double(Arr.AR.P2(1n+dE)), e1, c))

# Exported: hMh, a header's view past N + 8
def HMH(+N: Nat, +d: Nat, +h: {Nat.is_lt(Nat.add(N, 17n), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(Nat.sub(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Nat.add(N, 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}:
  RMM(N, Lk.Bd(d), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n)))), CH(), h)

# Exported: hMf, 8 symbols' view past N + 8
def HMF(+N: Nat, +d: Nat, +h: {Nat.is_lt(Nat.add(N, 17n), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(Nat.sub(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Nat.add(N, 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}:
  RMM(N, Lk.Bd(d), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n)), CF(), h)

# Exported: hN8, N + 8 < 2^32
def HN8(+N: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(N, 17n), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(Nat.add(N, 8n), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(N, 8n), Nat.add(N, 17n), Lk.Bd(d), Nt.add.le.r(N, 8n, 17n, {==}), h), Lk.Bd.lt(d, h2))

# FFar's view Vf = Y ++ byt(X, E, Bd(d)) has 8 * 2^17 bits or more
def VFP(+X: List<&2, U32>, +d: Nat, +Y: List<&2, Bool>, +Vf: List<&2, Bool>, +eY: {Vf == S.app(Y, Fv.byt(X, Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(d))) : List<&2, Bool>}) -> {Nat.is_lt(Nat.mul(Arr.AR.P2(17n), 8n), 1n+S.blen(Vf)) == True{} : Bool}:
  +P = Arr.AR.P2(17n)
  +E = Nat.add(Lk.Bd(d), P)
  +Z = Fv.byt(X, E, Lk.Bd(d))
  +eZ = Equal.trans(Nat, S.blen(Z), Nat.mul(Nat.sub(E, Lk.Bd(d)), 8n), Nat.mul(P, 8n), Fwk.BYL(X, E, Lk.Bd(d)), Equal.cong(Nat, Nat, t => Nat.mul(t, 8n), Nat.sub(E, Lk.Bd(d)), P, SUBB(Lk.Bd(d), P)))
  +eL = Equal.trans(Nat, S.blen(Vf), S.blen(S.app(Y, Z)), Nat.add(S.blen(Y), Nat.mul(P, 8n)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Vf, S.app(Y, Z), eY),
    Equal.trans(Nat, S.blen(S.app(Y, Z)), Nat.add(S.blen(Y), S.blen(Z)), Nat.add(S.blen(Y), Nat.mul(P, 8n)), RB.app.len(Y, Z), Equal.cong(Nat, Nat, t => Nat.add(S.blen(Y), t), S.blen(Z), Nat.mul(P, 8n), eZ)))
  Nt.le.rwb(Nat.mul(P, 8n), Nat.add(S.blen(Y), Nat.mul(P, 8n)), S.blen(Vf), Equal.sym(Nat, S.blen(Vf), Nat.add(S.blen(Y), Nat.mul(P, 8n)), eL), Nt.le.addl(S.blen(Y), Nat.mul(P, 8n)))

# Exported: hRm, room for a slice's cap symbols (cap <= 4064) in FFar's view
def HRM(+X: List<&2, U32>, +d: Nat, +Y: List<&2, Bool>, +Vf: List<&2, Bool>, +eY: {Vf == S.app(Y, Fv.byt(X, Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(d))) : List<&2, Bool>}, +cap: U32, +hc: {Nat.is_lt(U32.to_nat(cap), 4065n) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}:
  +c = U32.to_nat(cap)
  +T = Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n))
  +T4 = Nat.add(Fz.N52(4064n), Nat.add(Ffl.N80(4065n), 200n))
  +P8 = Nat.mul(Arr.AR.P2(17n), 8n)
  +hT = Nt.add.le(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n), Fz.N52(4064n), Nat.add(Ffl.N80(4065n), 200n), Fwk.N52M(c, 4064n, hc), Nt.add.le.l(Ffl.N80(1n+c), Ffl.N80(4065n), 200n, Fwk.N80M(1n+c, 4065n, hc)))
  Nt.le.flip(T, S.blen(Vf), Nt.le.trans(T, P8, S.blen(Vf), Nt.le.trans(T, T4, P8, hT, CR()), VFP(X, d, Y, Vf, eY)))

# The far walk in the last window
# ------------------------------

# Exported: fwalk's FENT in the input's last window (N + 17 <= Bd(d), d <
# 29): sf5c's FFar with B0 = Bd(d) and E = Bd(d) + 2^17, a slice of cap <=
# 4064 symbols, ends in a far slice result of bound |Vf|
def FENTL(+d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +hNB: {Nat.is_lt(Nat.add(Pk.lenn(rs), 17n), 1n+Lk.Bd(d)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat},
    +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +hc: {Nat.is_lt(U32.to_nat(cap), 4065n) == True{} : Bool}, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32,
    +Y: List<&2, Bool>, +Vf: List<&2, Bool>, +eY: {Vf == S.app(Y, Fv.byt(Fc.cy(d, rs, Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(d))) : List<&2, Bool>}, +hY: {Nat.is_lt(S.blen(Y), 81n) == True{} : Bool}, -x: D.Cd,
    st: Flc.STT(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), 1n+q, os, pos, Vf)) -> Fh.SR<d, rs, n, Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Q, S.blen(Vf), W.wc_ofc(x)>:
  +E = Nat.add(Lk.Bd(d), Arr.AR.P2(17n))
  +N = Pk.lenn(rs)
  +hd = Nt.lt.le(29n, d, 32n, hd29, {==})
  +h2 = Nt.lt.le(29n, d, 30n, hd29, {==})
  +hK = Fwk.KVF(Fc.cy(d, rs, E), E, Lk.Bd(d), N, Y, Vf, eY, hY, hNB, Nt.le.addr(Lk.Bd(d), Arr.AR.P2(17n)))
  Fwk.FENT(d, hd, h2, rs, hl, n, hn, HN8(N, d, h2, hNB), 29n, {==}, E, HED(d, 29n, hd29, {==}), Q, hQ, S.blen(Vf), hK, HMH(N, d, hNB), HMF(N, d, hNB), dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, e, cap, last, q, os, pos, Vf, x, Nt.le.refl(S.blen(Vf)),
    HRM(Fc.cy(d, rs, E), d, Y, Vf, eY, cap, hc), st)

# Exported: a far slice result y (bound K) in the input's last window,
# mid-run with p fuel: the rest of the run and the drive never say done
# (fwalk's FRUN, FDA, FDG), given I + E < 2^64 (fsize's SZ1 / SZ2)
def FARD(+f: Nat, +p: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +hNB: {Nat.is_lt(Nat.add(Pk.lenn(rs), 17n), 1n+Lk.Bd(d)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat},
    +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Nat.add(Pk.lenn(rs), 4n)), 8n)) == True{} : Bool}, +lim: U32, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +I: Nat, +inb: U64.U64, +hI: {U64.to_nat(inb) == I : Nat}, +Wn: Nat, +hW: {U64.up(64n, 1n) == Wn : Nat}, +hz: {U64.to_nat(zn) == Nat.add(I, Pk.lenn(rs)) : Nat},
    +hIE: {Nat.is_lt(Nat.add(I, Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), Wn) == True{} : Bool}, -y: W.Wz, s: Fh.SR<d, rs, n, Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Q, K, y>, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wd.Wv>)
    -> {Fwk.dv(Wd.drive(f, Wd.dw_after(W.run(p, y, lim, True{}, 0), inb, True{}, zs, zn, cin, ss, base, acc), zs, zn, cin, lim)) == False{} : Bool}:
  +E = Nat.add(Lk.Bd(d), Arr.AR.P2(17n))
  +N = Pk.lenn(rs)
  +hd = Nt.lt.le(29n, d, 32n, hd29, {==})
  +h2 = Nt.lt.le(29n, d, 30n, hd29, {==})
  +hN8 = HN8(N, d, h2, hNB)
  +hEd = HED(d, 29n, hd29, {==})
  +hMh = HMH(N, d, hNB)
  +hMf = HMF(N, d, hNB)
  Fwk.FDG(f, d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, zs, zn, cin, I, inb, hI, Wn, hW, hz, hIE, Wd.dw_after(W.run(p, y, lim, True{}, 0), inb, True{}, zs, zn, cin, ss, base, acc),
    Fwk.FDA(f, d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, zs, zn, cin, I, inb, hI, Wn, hW, hz, hIE, W.run(p, y, lim, True{}, 0), Fwk.FRUN(p, d, hd, h2, rs, hl, n, hn, hN8, 29n, {==}, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, 0, y, s), ss, base, acc))
