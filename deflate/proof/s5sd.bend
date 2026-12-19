# Soundness S5, a stored block's bytes (PROOF-PLAN xsd 27): one slice from a live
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

def U64c() -> {U32.to_nat(64) == 64n : Nat}:
  {==}

def K64() -> {Nat.is_lt(64n, 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

# a difference is at most its first term
def SUBL(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Nt.le.refl(1n+x)
    case 1n+(+x) 1n+(+y):
      Nt.le.trans(Nat.sub(x, y), x, 1n+x, SUBL(x, y), Nt.le.addl(1n, x))

def NL1(x: Nat, +h: {Nat.is_lt(1n+x, 1n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match x:
    case 0n:
      h
    case 1n+(+w):
      h

def SADD(c: Nat, y: Nat) -> {Nat.sub(Nat.add(c, y), c) == y : Nat}:
  match c:
    case 0n:
      match y:
        case 0n:
          {==}
        case 1n+(+w):
          {==}
    case 1n+(+c2):
      SADD(c2, y)

# a difference grows with its first term
def SUBLE(P: Nat, N: Nat, E: Nat, +h: {Nat.is_lt(N, 1n+E) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 1n+Nat.sub(E, P)) == True{} : Bool}:
  match P N E:
    case 0n 0n 0n:
      h
    case 0n 0n 1n+(+y):
      h
    case 0n 1n+(+x) 0n:
      h
    case 0n 1n+(+x) 1n+(+y):
      h
    case 1n+(+p) 0n 0n:
      {==}
    case 1n+(+p) 0n 1n+(+y):
      {==}
    case 1n+(+p) 1n+(+x) 0n:
      Nt.clash.ft({Nat.is_lt(Nat.sub(x, p), 1n+Nat.sub(0n, 1n+p)) == True{} : Bool}, NL1(x, h))
    case 1n+(+p) 1n+(+x) 1n+(+y):
      SUBLE(p, x, y, h)

# the window view's end is past N
def EWN(eof: Bool, +k: Nat, +N: Nat) -> {Nat.is_lt(N, 1n+Wr.ew(k, eof, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, k)
    case False{}:
      Nt.le.refl(N)

# the stored budget's bytes (sa) are within the window: eof's 64 extra
# bytes are taken off again
def SAF(+AV: U32, +X: Nat, +hX: {Nat.is_lt(U32.to_nat(AV), 1n+X) == True{} : Bool}, +hA: {Nat.is_lt(Nat.add(U32.to_nat(AV), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_lt((AV + 64 : U32), 64), 0, ((AV + 64 : U32) - 64 : U32))), 1n+X) == True{} : Bool}:
  +y = U32.to_nat(AV)
  +A = (AV + 64 : U32)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(y, U32.to_nat(64)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(y, 64n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(y, x), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(64), 64n, U64c()), hA)
  +eA = Equal.trans(Nat, U32.to_nat(A), Nat.add(y, U32.to_nat(64)), Nat.add(64n, y), Arr.BP.U.add(AV, 64, hb), Equal.trans(Nat, Nat.add(y, U32.to_nat(64)), Nat.add(y, 64n), Nat.add(64n, y), Equal.cong(Nat, Nat, x => Nat.add(y, x), U32.to_nat(64), 64n, U64c()), Nt.add.comm(y, 64n)))
  +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(A), U32.to_nat(64)), Nat.is_lt(Nat.add(64n, y), 64n), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(A), U32.to_nat(64)), Nat.is_lt(Nat.add(64n, y), U32.to_nat(64)), Nat.is_lt(Nat.add(64n, y), 64n), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(64)), U32.to_nat(A), Nat.add(64n, y), eA), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(64n, y), x), U32.to_nat(64), 64n, U64c())), Nt.le.nlt(64n, Nat.add(64n, y), Nt.le.addr(64n, y)))
  +hl = Equal.trans(Bool, U32.is_lt(A, 64), Nat.is_lt(U32.to_nat(A), U32.to_nat(64)), False{}, Arr.AR.u32.lt(A, 64), hn)
  +eS = Equal.trans(Nat, U32.to_nat((A - 64 : U32)), Nat.sub(U32.to_nat(A), U32.to_nat(64)), y, Arr.BP.U.sub(A, 64, hn), Equal.trans(Nat, Nat.sub(U32.to_nat(A), U32.to_nat(64)), Nat.sub(Nat.add(64n, y), U32.to_nat(64)), y, Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(64)), U32.to_nat(A), Nat.add(64n, y), eA), Equal.trans(Nat, Nat.sub(Nat.add(64n, y), U32.to_nat(64)), Nat.sub(Nat.add(64n, y), 64n), y, Equal.cong(Nat, Nat, x => Nat.sub(Nat.add(64n, y), x), U32.to_nat(64), 64n, U64c()), SADD(64n, y))))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(A, 64), 0, (A - 64 : U32))), 1n+X), Nat.is_lt(U32.to_nat((A - 64 : U32)), 1n+X), True{}, Equal.cong(Bool, Bool, c => Nat.is_lt(U32.to_nat(D.pick(c, 0, (A - 64 : U32))), 1n+X), U32.is_lt(A, 64), False{}, hl),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((A - 64 : U32)), 1n+X), Nat.is_lt(y, 1n+X), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+X), U32.to_nat((A - 64 : U32)), y, eS), hX))

def SAB.t(c: Bool, +AV: U32, +X: Nat, +hX: {Nat.is_lt(U32.to_nat(AV), 1n+X) == True{} : Bool}, +hA: {Nat.is_lt(Nat.add(U32.to_nat(AV), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(D.pick(c, 0, (AV + 64 : U32)), 64), 0, (D.pick(c, 0, (AV + 64 : U32)) - 64 : U32))), 1n+X) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      SAF(AV, X, hX, hA)

# Exported: sa(eof, p, n) <= n - p
def SAB(eof: Bool, +p: U32, +n: U32, +h64: {Nat.is_lt(Nat.add(U32.to_nat(n), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Wh.sa(eof, p, n)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  match eof:
    case True{}:
      +AV = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +X = Nat.sub(U32.to_nat(n), U32.to_nat(p))
      +hX = Wr.BUD(p, n)
      +hA = Nt.le.lt(Nat.add(U32.to_nat(AV), 64n), Nat.add(U32.to_nat(n), 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(AV), U32.to_nat(n), 64n, Nt.le.trans(U32.to_nat(AV), X, U32.to_nat(n), hX, SUBL(U32.to_nat(n), U32.to_nat(p)))), h64)
      SAB.t(U32.is_lt((n + 8 : U32), p), AV, X, hX, hA)
    case False{}:
      Wr.BUD(p, n)

# min with both sides non-zero is non-zero; min zero with a non-zero left
# side has a zero right side
def MNZ(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}, +ha: {U32.is_eq(a, 0) == False{} : Bool}, +hb: {U32.is_eq(b, 0) == False{} : Bool}) -> {U32.is_eq(D.pick(c, a, b), 0) == False{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def MZ(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}, +h: {U32.is_eq(D.pick(c, a, b), 0) == True{} : Bool}, +ha: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_eq(b, 0) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({U32.is_eq(b, 0) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(a, 0), True{}, Equal.sym(Bool, U32.is_eq(a, 0), False{}, ha), h))
    case False{}:
      h

# no bytes past the reader mid-stream: fewer than 1024 (kin)
def AVZ(c: Bool, +p: U32, +n: U32, +e: {U32.is_lt(p, n) == c : Bool}, +h: {U32.is_eq(D.pick(c, (n - p : U32), 0), 0) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 1024n) == True{} : Bool}:
  match c:
    case True{}:
      +hpn = Nt.le.nlt(U32.to_nat(p), U32.to_nat(n), Nt.lt.le1(U32.to_nat(p), U32.to_nat(n), Nt.u.lt(p, n, e)))
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), U32.to_nat((n - p : U32)), 0n, Equal.sym(Nat, U32.to_nat((n - p : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Arr.BP.U.sub(n, p, hpn)), Equal.cong(U32, Nat, x => U32.to_nat(x), (n - p : U32), 0, Nt.ueq((n - p : U32), 0, h)))
      Equal.trans(Bool, Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 1024n), Nat.is_lt(0n, 1024n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1024n), Nat.sub(U32.to_nat(n), U32.to_nat(p)), 0n, eS), {==})
    case False{}:
      +eS = We.SUB0(U32.to_nat(n), U32.to_nat(p), Nt.u.nlt(p, n, e))
      Equal.trans(Bool, Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 1024n), Nat.is_lt(0n, 1024n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1024n), Nat.sub(U32.to_nat(n), U32.to_nat(p)), 0n, eS), {==})

# N + 64 < 2^32 (N + 16 <= Bd(d), d < 29)
def N64B(+N: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +a1 = Nt.le.trans(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hNB)
  +a2 = Nt.add.le.l(N, Lk.Bd(d), 64n, a1)
  +a3 = Nt.add.le.r(Lk.Bd(d), 64n, Arr.AR.P2(17n), K64())
  +hB = Nt.lelt(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(29n), Arr.C4.Nat.up(32n, 1n), Nt.lt.le1(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(29n), Fcl.HED(d, 29n, hd29, {==})), Lk.Bd.lt(29n, {==}))
  Nt.le.lt(Nat.add(N, 64n), Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(N, 64n), Nat.add(Lk.Bd(d), 64n), Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), a2, a3), hB)

# Stored bytes
# ------------

# m > 0 bytes copied: the last ones (s5bk's BCZ, before the next header)
# or more to go (BC)
def SLS.d(c3: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +p0: U32, +P0: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +left: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hi1: {Hb.rinv(Hb.RS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), 0, 0, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n}) == True{} : Bool}, +hat1: {U32.to_nat(So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos))) == Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)) : Nat}, +hO1: {Nat.is_lt(Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)), 1n+U32.to_nat(lim)) == True{} : Bool}, +hP1w: {Nat.is_lt(Wr.ew(k, eof, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))) == False{} : Bool}, +hL1: {Nat.is_lt(Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)), 1n+Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L)))) == True{} : Bool}, +hv0: {S5r.zv(z, k, Nat.add(I, P0), 0n, 0) == S.app(S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), S5r.zv(z, k, Nat.add(I, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), 0n, 0)) : List<&2, Bool>}, +hlc: {U32.to_nat(left) == Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))) : Nat}, +hz0: {U32.is_eq(left, 0) == False{} : Bool}, +ec: {U32.is_eq((left - Wh.sm(eof, p0, n, left, pos, lim) : U32), 0) == c3 : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0) == W.wh_go(c3, D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0))), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), (left - Wh.sm(eof, p0, n, left, pos, lim) : U32), fin) : W.Wz}) -> J.RTS(z, k, zn, Q, I, L, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}):
  match c3:
    case True{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), Ws.SH{Hb.RS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), 0, 0, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n}, o, fs, ps, fin}, Ws.KL{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), Ws.SH{Hb.RS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), 0, 0, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n}, o, fs, ps, fin}, Ws.KL{}), eo), z, zn, cin, lim, hv)
          t = ih(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), Ws.SH{Hb.RS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), 0, 0, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n}, o, fs, ps, fin}, Ws.KL{}, Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L))), J.JW{hn, hi, hzI, hE, hNB, mf, hi1, hat1, hO1, {==}, hP1w, {==}, {==}}, hL1, hv2, rec)
          +e0 = Equal.cong(U32, Nat, x => U32.to_nat(x), (left - Wh.sm(eof, p0, n, left, pos, lim) : U32), 0, Nt.ueq((left - Wh.sm(eof, p0, n, left, pos, lim) : U32), 0, ec))
          +hlz = Equal.trans(Nat, U32.to_nat(left), Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), hlc, Equal.trans(Nat, Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), 0n), St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), Equal.cong(Nat, Nat, x => Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), x), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32)), 0n, e0), Nt.add.comm(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), 0n)))
          Bk.BCZ(z, k, zn, Q, Nat.add(I, P0), Nat.add(I, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), L, fin, left, Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), hv0, Bk.BOKS(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), hlz, hz0, t)
    case False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), Ws.SS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), bs, fin, o, fs, ps, (left - Wh.sm(eof, p0, n, left, pos, lim) : U32)}, Ws.KL{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), Ws.SS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), bs, fin, o, fs, ps, (left - Wh.sm(eof, p0, n, left, pos, lim) : U32)}, Ws.KL{}), eo), z, zn, cin, lim, hv)
          t = ih(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), Ws.SS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), bs, fin, o, fs, ps, (left - Wh.sm(eof, p0, n, left, pos, lim) : U32)}, Ws.KL{}, Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L))), J.JW{hn, hi, hzI, hE, hNB, mf, hi1, hat1, hO1, {==}, hP1w, ec, {==}}, hL1, hv2, rec)
          Bk.BC(z, k, zn, Q, Nat.add(I, P0), Nat.add(I, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), L, fin, left, (left - Wh.sm(eof, p0, n, left, pos, lim) : U32), Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), hv0, Bk.BOKS(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), hlc, hz0, t)

# the input short (no byte to copy): at the input's end the drive ends not
# done; mid-stream no byte past the reader (kin)
def SLS.i(eof: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +p0: U32, +P0: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +left: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +e1: {U32.is_eq(W.room(pos, lim), 0) == False{} : Bool}, +e2: {U32.is_eq(Wh.sm(eof, p0, n, left, pos, lim), 0) == True{} : Bool}, +hv1: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, +hv2: {J.dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}):
  match eof:
    case True{}:
      J.DNO(J.RTS(z, k, zn, Q, I, L, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), p, acc, U64.zero(), z, zn, cin, lim, hv2)
    case False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          +h1 = MNZ(U32.is_lt(left, W.room(pos, lim)), left, W.room(pos, lim), {==}, hx, e1)
          +h2 = MZ(U32.is_lt(W.min(left, W.room(pos, lim)), Wh.sa(eof, p0, n)), W.min(left, W.room(pos, lim)), Wh.sa(eof, p0, n), {==}, e2, h1)
          +h3 = AVZ(U32.is_lt(p0, n), p0, n, {==}, h2)
          +hpP = Hb.ri.P(Hb.RS{p0, 0, 0, P0, 0n}, hr)
          +h4 = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P0), 1024n), Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p0)), 1024n), True{}, Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P0), 1024n), Nat.is_lt(Nat.sub(U32.to_nat(n), P0), 1024n), Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p0)), 1024n), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.sub(x, P0), 1024n), N, U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hn)), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.sub(U32.to_nat(n), x), 1024n), P0, U32.to_nat(p0), Equal.sym(Nat, U32.to_nat(p0), P0, hpP))), h3)
          ih(os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, h4}, hL, hv1, rec)

# the slice by its two checks: no room (full), no byte (short), else copy
def SLS.r(c1: Bool, c2: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +p0: U32, +P0: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +left: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +e1: {U32.is_eq(W.room(pos, lim), 0) == c1 : Bool}, +e2: {U32.is_eq(Wh.sm(eof, p0, n, left, pos, lim), 0) == c2 : Bool}, +eo: {W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0) == W.ws_run(c1, c2, Wh.sm(eof, p0, n, left, pos, lim), left, D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), p0, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin) : W.Wz}) -> J.RTS(z, k, zn, Q, I, L, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}):
  match c1 c2:
    case True{} True{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          ih(os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KF{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, {==}}, hL, J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KF{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KF{}), eo), z, zn, cin, lim, hv), rec)
    case True{} False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          ih(os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KF{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, {==}}, hL, J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KF{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KF{}), eo), z, zn, cin, lim, hv), rec)
    case False{} True{}:
      +hv1 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), eo), z, zn, cin, lim, hv)
      +e3 = Equal.trans(W.Wz, W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, x => W.run(q, x, lim, eof, 0), W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), eo), Sh.RSTOP(q, D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), p0, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, W.PSto{left}, fin, lim, eof, 0))
      +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(y, inb, eof, z, zn, cin, ss, base, acc), W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KI{}), e3), z, zn, cin, lim, hv)
      SLS.i(eof, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, I, N, n, inb, ss, base, acc, os, pos, p0, P0, bs, fin, o, fs, ps, left, L, j, hL, rec, ih, e1, e2, hv1, hv2)
    case False{} False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          +hpP = Hb.ri.P(Hb.RS{p0, 0, 0, P0, 0n}, hr)
          +hl = Hdr.HLW(z, I, N, d, hzI, hNB)
          +hN64 = N64B(N, d, hd29, hNB)
          +h64 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), 64n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, 64n), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(n), N, hn), hN64)
          +hMa = Wsl.min.r(W.min(left, W.room(pos, lim)), Wh.sa(eof, p0, n))
          +hMS0 = Nt.le.trans(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat(Wh.sa(eof, p0, n)), Nat.sub(U32.to_nat(n), U32.to_nat(p0)), hMa, SAB(eof, p0, n, h64))
          +hMS = Nt.le.rwb(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(U32.to_nat(n), P0), Nat.sub(N, P0), Equal.cong(Nat, Nat, x => Nat.sub(x, P0), U32.to_nat(n), N, hn), Nt.le.rwb(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(U32.to_nat(n), U32.to_nat(p0)), Nat.sub(U32.to_nat(n), P0), Equal.cong(Nat, Nat, x => Nat.sub(U32.to_nat(n), x), U32.to_nat(p0), P0, hpP), hMS0))
          +hM0 = Wsl.nz(Wh.sm(eof, p0, n, left, pos, lim), e2)
          +hPN = Wh.subM(N, P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nt.le.nlt(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(N, P0), hMS), hM0)
          +hPMN = Dc.le.sub(P0, N, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nt.le.nlt(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(N, P0), hMS), hPN)
          +hNE = EWN(eof, k, N)
          +hPM = Nt.le.trans(Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), N, Wr.ew(k, eof, N), hPMN, hNE)
          +hP0E = Nt.nlt.le(P0, Wr.ew(k, eof, N), hPw)
          +hNd = Nt.lt.le(Nat.add(16n, N), N, Lk.Bd(d), Nt.le.addl(15n, N), hNB)
          +hbi = Nt.le.lt(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), P0), N, Lk.Bd(d), Nt.le.rw(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), P0), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), N, Nt.add.comm(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), P0), hPMN), hNd)
          +hMr = Nt.le.trans(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat(W.min(left, W.room(pos, lim))), U32.to_nat(W.room(pos, lim)), Wsl.min.l(W.min(left, W.room(pos, lim)), Wh.sa(eof, p0, n)), Wsl.min.r(left, W.room(pos, lim)))
          +hMo = Wh.RMG(U32.is_lt(pos, lim), pos, lim, {==}, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), hMr, e1)
          +hMos = Nt.le.rw(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat(pos)), U32.to_nat(lim), Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)), hMo)
          +hbo = Nt.le.lt(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), U32.to_nat(lim), Lk.Bd(e), hMos, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim))
          +q3 = Wsl.WSD(d, hd, h2, Wp.win(z, I, N), hl, n, e, he, h2e, os, p0, pos, fin, Wh.sm(eof, p0, n, left, pos, lim), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), P0, {==}, hpP, hat, hbi, hbo, left)
          +eo2 = Equal.trans(W.Wz, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), W.ws_run(False{}, False{}, Wh.sm(eof, p0, n, left, pos, lim), left, D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), p0, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.wh_go(U32.is_eq((left - Wh.sm(eof, p0, n, left, pos, lim) : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0))), So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos)), (left - Wh.sm(eof, p0, n, left, pos, lim) : U32), fin), eo, q3)
          +hp1 = Equal.trans(Nat, U32.to_nat(So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), P0), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), So.st.end(d, h2, Wh.sm(eof, p0, n, left, pos, lim), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), {==}, p0, P0, hpP, hbi), Nt.add.comm(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), P0))
          +hi1 = Hb.ri.mk(Hb.RS{So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), p0)), 0, 0, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n}, hp1, {==}, {==}, {==})
          +eos = So.lenn.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)
          +hat1 = Equal.trans(Nat, U32.to_nat(So.posc(U32.to_nat(U32.and(Wh.sm(eof, p0, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(Wh.sm(eof, p0, n, left, pos, lim), 2n)), pos))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)), So.st.end(e, h2e, Wh.sm(eof, p0, n, left, pos, lim), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), {==}, pos, Pk.lenn(os), hat, hbo), Equal.sym(Nat, Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), eos))
          +hO1 = Nt.le.rw(Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), U32.to_nat(lim), eos, hMos)
          +hP1w = Nt.le.nlt(Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wr.ew(k, eof, N), hPM)
          +eL1 = Equal.trans(Nat, Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L))), Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), Pk.lenn(S5r.Hc(L))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), L), Dc.onto.len(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L)), Equal.trans(Nat, Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), Pk.lenn(S5r.Hc(L))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(S5r.Hc(L))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), L), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(S5r.Hc(L))), St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Dc.seg.len(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), x), Pk.lenn(S5r.Hc(L)), L, Bk.HcL(L))))
          +hL1 = Nt.le.rw(Pk.lenn(So.scp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), os, Wp.win(z, I, N), P0)), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L))), eos, Nt.le.rwb(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os)), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), L), Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L))), Equal.sym(Nat, Pk.lenn(St.onto(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), S5r.Hc(L))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), L), eL1), Nt.add.le.r(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Pk.lenn(os), L, hL)))
          +SUB = Nat.sub(Wr.ew(k, eof, N), P0)
          +hMS3 = Nt.le.trans(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(N, P0), SUB, hMS, SUBLE(P0, N, Wr.ew(k, eof, N), hNE))
          +hsa = Rd.add.sub(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), SUB, hMS3)
          +hsg = Wv.segapp(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0, Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))))
          +hV0 = Equal.trans(List<&2, Bool>, Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P0, 0n, 0), S.bbits(Rd.seg(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), Wp.win(z, I, N), P0)), S.app(S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), S.bbits(Rd.seg(Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))), Equal.cong(Nat, List<&2, Bool>, x => S.bbits(Rd.seg(x, Wp.win(z, I, N), P0)), SUB, Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), Equal.sym(Nat, Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), SUB, hsa)), Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), Wp.win(z, I, N), P0)), S.bbits(Lk.lapp(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), Rd.seg(Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))), S.app(S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), S.bbits(Rd.seg(Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))), Equal.cong(List<&2, U32>, List<&2, Bool>, x => S.bbits(x), Rd.seg(Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), Wp.win(z, I, N), P0), Lk.lapp(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), Rd.seg(Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))))), hsg), Wv.bb.lapp(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0), Rd.seg(Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))))
          +hVW = Equal.trans(List<&2, Bool>, Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P0, 0n, 0), S.app(S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), S.bbits(Rd.seg(Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))), S.app(S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n, 0)), hV0, Equal.cong(Nat, List<&2, Bool>, x => S.app(S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), S.bbits(Rd.seg(x, Wp.win(z, I, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))), Nat.sub(SUB, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), Nat.sub(Wr.ew(k, eof, N), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), Dc.sub.sub(Wr.ew(k, eof, N), P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))))
          +hv0 = Tr.HT(eof, z, k, I, N, Hdr.HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, P0, 0n, 0, Wh.HPX(k, eof, N, P0, hP0E), Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), 0n, 0, Wh.HPX(k, eof, N, Nat.add(P0, U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), hPM), S.bbits(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), hVW)
          +hMl0 = Nt.le.trans(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat(W.min(left, W.room(pos, lim))), U32.to_nat(left), Wsl.min.l(W.min(left, W.room(pos, lim)), Wh.sa(eof, p0, n)), Wsl.min.l(left, W.room(pos, lim)))
          +hlm = Arr.BP.U.sub(left, Wh.sm(eof, p0, n, left, pos, lim), Nt.le.nlt(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat(left), hMl0))
          +hlc = Equal.sym(Nat, Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), U32.to_nat(left), Equal.trans(Nat, Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(U32.to_nat(left), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), U32.to_nat(left), Equal.trans(Nat, Nat.add(St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Nat.sub(U32.to_nat(left), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)))), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32))), St.lenb(Rd.seg(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Dc.seg.len(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), Wp.win(z, I, N), P0)), Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), x), U32.to_nat((left - Wh.sm(eof, p0, n, left, pos, lim) : U32)), Nat.sub(U32.to_nat(left), U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim))), hlm)), Rd.add.sub(U32.to_nat(Wh.sm(eof, p0, n, left, pos, lim)), U32.to_nat(left), hMl0)))
          SLS.d(U32.is_eq((left - Wh.sm(eof, p0, n, left, pos, lim) : U32), 0), q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, I, N, n, inb, eof, ss, base, acc, os, pos, p0, P0, bs, fin, o, fs, ps, left, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, hk}, hL, hv, rec, ih, hi1, hat1, hO1, hP1w, hL1, hv0, hlc, hx, {==}, eo2)

# Exported: one slice in a stored block (left > 0 bytes to go)
def SLS(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +p0: U32, +P0: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +left: U32, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p0, P0, bs, fin, o, fs, ps, left})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}):
  SLS.r(U32.is_eq(W.room(pos, lim), 0), U32.is_eq(Wh.sm(eof, p0, n, left, pos, lim), 0), q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, I, N, n, inb, eof, ss, base, acc, os, pos, p0, P0, bs, fin, o, fs, ps, left, L, j, hL, hv, rec, ih, {==}, {==}, {==})
