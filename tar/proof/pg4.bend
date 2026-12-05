# tar cz's batches from the world (pg.bend), part 4: n gzip batches
# (gzl2's gzok) from a window, a stream shorter than n dl bytes and a
# batch count k with k + n <= KB < 2^13 (GZI); at the world's first
# stream, 4096 batches (GZ0). B23, P24 and B29 stay abstract in GZI. The
# step's facts are lemmas of their own (S.*, N.*): built inside GZI's
# match, their windows' carries expand.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/bign.bend as Bn
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./fi.bend as I
import ./gl.bend as GL
import ./pc.bend as PC
import ./cc2.bend as CC2
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzl5.bend as G5
import ./pd2.bend as A
import ./pd3.bend as B
import ./pd4.bend as D
import ./pg2.bend as Q
import ./pg3.bend as P3

# the archive is not empty
def AP(W: List<&2, Tar.Wf>) -> {Nat.is_lt(0n, Pk.lenn(T.xarchive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +At = T.xarchive(Wo.members(t))
      +MB = T.xmember_bytes(n, b)
      Bn.LTLE(0n, Pk.lenn(At), Pk.lenn(T.app(MB, At)), AP(t), D.LAPPR(MB, At))

# One step
# --------

# k < KB
def S.kx(+m: Nat, +b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool}) -> {Nat.is_lt(U32.to_nat(k), KB) == True{} : Bool}:
  Bn.LTLE(U32.to_nat(k), 1n+Nat.add(m, U32.to_nat(k)), KB, C2.le.addl(m, U32.to_nat(k)), hkb)

def S.pk(+m: Nat, +b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool}) -> {M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th))) == True{} : Bool}:
  B.B.pok(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg)

def S.bf(+m: Nat, +b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool}) -> {G2.bf(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29) == True{} : Bool}:
  P3.BF(b, th, W, g, H, dc, hP, hA, hg, k, B23, P24, B29, e23, e24, hb0, hbs, hpos, hHG, Q.KS(k, KB, S.kx(m, b, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), hKB), dl, hd1, hd2, h32, eb)

def S.ort(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == True{} : Bool}) -> {Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)) == True{} : Bool}:
  Equal.trans(Bool, Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)), Bool.or(True{}, G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)), M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), True{}, eb), {==})

def S.orf(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}, +ih: {G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}) -> {Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)) == True{} : Bool}:
  Equal.trans(Bool, Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)), Bool.or(False{}, G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)), M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), False{}, eb), ih)

def S.gz(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +B23: Nat, +P24: Nat, +B29: Nat,
    +hPK: {M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th))) == True{} : Bool},
    +hBF: {G2.bf(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29) == True{} : Bool},
    +hOR: {Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)) == True{} : Bool})
    -> {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}:
  I.andI(Bool.and(M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th))), G2.bf(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29)), Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29)),
    I.andI(M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th))), G2.bf(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29), hPK, hBF), hOR)

# The next state (not done)
# -------------------------

# the next window holds 32768 bytes
def N.e0(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])) == 32768n : Nat}:
  +eW = G2.st.win(g, H, dc, PC.pay(th), W)
  +nlt = C2.le.flip(32768n, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), P3.H32(th, W, g, H, dc, hP, hA, hg, dl, hd1, hd2, h32, eb))
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), Pk.lenn(Lk.rev_onto(R.carry(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), [])), 32768n, Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), []), Lk.rev_onto(R.carry(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), []), Equal.sym(List<&2, U32>, Lk.rev_onto(R.carry(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), []), Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), []), eW)), CC2.D1.len(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), nlt))

def W.rb(+x: Bool) -> {x == x : Bool}:
  {==}

def W.rf(+x: Nat) -> {x == x : Nat}:
  {==}

# the carry of nothing
def W.CG(n: Nat, +acc: List<&2, U32>) -> {R.carry_go(n, [], acc) == acc : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# x = 32768: its U32, its bound, not 0
def W.P(+x: Nat, +e0: {x == 32768n : Nat}) -> {U32.to_nat(32768) == x : Nat}:
  Equal.trans(Nat, U32.to_nat(32768), 32768n, x, Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, x, 32768n, e0))

def W.A(+x: Nat, +e0: {x == 32768n : Nat}) -> {Nat.is_lt(x, 1n+32768n) == True{} : Bool}:
  I.ltL(32768n, x, 1n+32768n, True{}, Equal.sym(Nat, x, 32768n, e0), C2.le.refl(32768n))

def W.Z(+x: Nat, +e0: {x == 32768n : Nat}) -> {Nat.is_lt(0n, x) == True{} : Bool}:
  I.ltR(0n, 32768n, x, True{}, Equal.sym(Nat, x, 32768n, e0), {==})

def N.P(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {U32.to_nat(32768) == Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])) : Nat}:
  W.P(Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), N.e0(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb))

def N.A(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), 1n+32768n) == True{} : Bool}:
  W.A(Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), N.e0(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb))

def N.g(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {I.gok(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))) == True{} : Bool}:
  B.B.gok(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg)

def N.bs(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {T.bytes_ok(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))) == True{} : Bool}:
  B.B.bg(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg, hb0, hbs)

def N.b0(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {T.bytes_ok(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])) == True{} : Bool}:
  +eW = G2.st.win(g, H, dc, PC.pay(th), W)
  +C = Lk.rev_onto(R.carry(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), [])
  +hw = B.bro.in(R.carry(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), [], Q.BCG(32768n, M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), [], B.B.ba(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg, hb0, hbs), {==}), {==})
  Equal.trans(Bool, T.bytes_ok(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), T.bytes_ok(C), True{}, Equal.cong(List<&2, U32>, Bool, z => T.bytes_ok(z), Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), []), C, Equal.sym(List<&2, U32>, C, Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), []), eW)), hw)

def N.pos(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])))) == True{} : Bool}:
  Bn.LTLE(0n, Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), Nat.add(Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), []))), W.Z(Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), [])), N.e0(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb)), C2.le.addl(Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Pk.lenn(Lk.rev_onto(R.carry(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), []))))

def N.HG(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), B29) == True{} : Bool}:
  +lH = Pk.lenn(H)
  +eG = P3.Z.gs(th, W, g, H, dc, hP, hA, hg)
  +E = Equal.trans(Nat, Nat.add(Pk.lenn(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), lH), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(lH, Pk.lenn(M.gs(W, g))),
    Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Pk.lenn(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), lH), G5.LH(H, G1.pb(g, dc, PC.pay(th), W))),
    Equal.trans(Nat, Nat.add(Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), lH), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(Nat.add(lH, Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(lH, Pk.lenn(M.gs(W, g))),
      Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), lH), Nat.add(lH, Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Arr.C4.Nat.add_comm(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), lH)),
      Equal.trans(Nat, Nat.add(Nat.add(lH, Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(lH, Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))))), Nat.add(lH, Pk.lenn(M.gs(W, g))),
        Arr.C4.Nat.add_assoc(lH, Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))),
        Equal.cong(Nat, Nat, z => Nat.add(lH, z), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Pk.lenn(M.gs(W, g)), Equal.sym(Nat, Pk.lenn(M.gs(W, g)), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), eG)))))
  I.ltL(Nat.add(lH, Pk.lenn(M.gs(W, g))), Nat.add(Pk.lenn(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), B29, True{}, Equal.sym(Nat, Nat.add(Pk.lenn(R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(lH, Pk.lenn(M.gs(W, g))), E), hHG)

def N.m(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Nat.mul(m, dl)) == True{} : Bool}:
  +Md = Nat.mul(m, dl)
  +eG = P3.Z.gs(th, W, g, H, dc, hP, hA, hg)
  +pg = C2.le.rwb(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Pk.lenn(M.gs(W, g)), Equal.sym(Nat, Pk.lenn(M.gs(W, g)), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), eG), C2.add.le.l(dl, Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), P3.PRG(th, W, g, H, dc, hP, hA, hg, dl, hd1, hd2, eb)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Md), Nat.is_lt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(dl, Md)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(dl, Md)), Nat.is_lt(Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Md), Arr.V.Lt.sh(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), Md)),
    C2.lelt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Pk.lenn(M.gs(W, g)), Nat.add(dl, Md), pg, hm))

def N.kb(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(1n+m, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(1n+m, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(m, U32.to_nat((k + 1 : U32))), 1n+KB) == True{} : Bool}:
  +ek = Q.KINC(k, KB, S.kx(m, False{}, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), hKB)
  +E2 = Equal.trans(Nat, Nat.add(m, U32.to_nat((k + 1 : U32))), Nat.add(m, 1n+U32.to_nat(k)), 1n+Nat.add(m, U32.to_nat(k)), Equal.cong(Nat, Nat, z => Nat.add(m, z), U32.to_nat((k + 1 : U32)), 1n+U32.to_nat(k), ek), Arr.C4.Nat.add_succ(m, U32.to_nat(k)))
  I.ltL(1n+Nat.add(m, U32.to_nat(k)), Nat.add(m, U32.to_nat((k + 1 : U32))), 1n+KB, True{}, Equal.sym(Nat, Nat.add(m, U32.to_nat((k + 1 : U32))), 1n+Nat.add(m, U32.to_nat(k)), E2), hkb)

# n batches
# ---------

def GZI(n: Nat, b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +KB: Nat, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool},
    +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(n, dl)) == True{} : Bool}, +hkb: {Nat.is_lt(Nat.add(n, U32.to_nat(k)), 1n+KB) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool})
    -> {G2.gzok(n, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.ft({G2.gzok(0n, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Pk.lenn(M.gs(W, g)), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(M.gs(W, g)), 0n), False{}, Arr.V.Lt.no0(Pk.lenn(M.gs(W, g)))), hm))
    case 1n+(+m):
      match b:
        case True{}:
          S.gz(m, th, W, g, H, dc, k, B23, P24, B29, S.pk(m, True{}, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), S.bf(m, True{}, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), S.ort(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb))
        case False{}:
          S.gz(m, th, W, g, H, dc, k, B23, P24, B29, S.pk(m, False{}, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), S.bf(m, False{}, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb),
            S.orf(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb, GZI(m, M.pf.done(G1.fr(M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, PC.pay(th), W)), th, W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32,
              N.P(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.A(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.g(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.b0(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.bs(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.pos(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.HG(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.m(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), N.kb(m, th, W, g, H, dc, k, B23, P24, B29, e23, e24, KB, hKB, dl, hd1, hd2, h32, hP, hA, hg, hb0, hbs, hpos, hHG, hm, hkb, eb), W.rb(M.pf.done(G1.fr(M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, PC.pay(th), W))))))

# the world's first stream: 4096 batches, KB = 4096, dl = 2^19
def GZ0(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {G2.gzok(4096n, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}:
  +AR = T.xarchive(Wo.members(W))
  +hG0 = I.ltR(0n, Pk.lenn(AR), Pk.lenn(M.gs(W, PC.g0(W))), True{}, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), AR, M.gs(W, PC.g0(W)), Equal.sym(List<&2, U32>, M.gs(W, PC.g0(W)), AR, GL.GL(W, D.hW(W, ok)))), AP(W))
  +e00 = Equal.trans(List<&2, U32>, Lk.rev_onto(R.carry([]), []), Lk.rev_onto([], []), [], Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, []), R.carry([]), [], W.CG(32768n, [])), {==})
  +eL0 = Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(R.carry([]), []), [], e00)
  +hP0 = Equal.trans(Nat, U32.to_nat(0), 0n, Pk.lenn(Lk.rev_onto(R.carry([]), [])), Arr.BP.U.zero(), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(R.carry([]), [])), 0n, eL0))
  +hA0 = I.ltL(0n, Pk.lenn(Lk.rev_onto(R.carry([]), [])), 1n+32768n, True{}, Equal.sym(Nat, Pk.lenn(Lk.rev_onto(R.carry([]), [])), 0n, eL0), {==})
  +hb00 = Equal.trans(Bool, T.bytes_ok(Lk.rev_onto(R.carry([]), [])), T.bytes_ok([]), True{}, Equal.cong(List<&2, U32>, Bool, z => T.bytes_ok(z), Lk.rev_onto(R.carry([]), []), [], e00), {==})
  +ep = Equal.trans(Nat, Pk.lenn(M.gs(W, PC.g0(W))), Nat.add(Pk.lenn(M.gs(W, PC.g0(W))), 0n), Nat.add(Pk.lenn(M.gs(W, PC.g0(W))), Pk.lenn(Lk.rev_onto(R.carry([]), []))), Equal.sym(Nat, Nat.add(Pk.lenn(M.gs(W, PC.g0(W))), 0n), Pk.lenn(M.gs(W, PC.g0(W))), Arr.C4.Nat.add_zero(Pk.lenn(M.gs(W, PC.g0(W))))), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(M.gs(W, PC.g0(W))), z), 0n, Pk.lenn(Lk.rev_onto(R.carry([]), [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(R.carry([]), [])), 0n, eL0)))
  +hpos = I.ltR(0n, Pk.lenn(M.gs(W, PC.g0(W))), Nat.add(Pk.lenn(M.gs(W, PC.g0(W))), Pk.lenn(Lk.rev_onto(R.carry([]), []))), True{}, ep, hG0)
  +hm0 = I.ltR(Pk.lenn(M.gs(W, PC.g0(W))), Lk.Bd(29n), Nat.mul(4096n, Arr.AR.P2(19n)), True{}, Equal.sym(Nat, Nat.mul(4096n, Arr.AR.P2(19n)), Lk.Bd(29n), A.K4()), D.G0(W, ok))
  +ek = Equal.trans(Nat, Nat.add(4096n, U32.to_nat(0)), Nat.add(4096n, 0n), 4096n, Equal.cong(Nat, Nat, z => Nat.add(4096n, z), U32.to_nat(0), 0n, Arr.BP.U.zero()), Arr.C4.Nat.add_zero(4096n))
  +hkb = I.ltL(4096n, Nat.add(4096n, U32.to_nat(0)), 1n+4096n, True{}, Equal.sym(Nat, Nat.add(4096n, U32.to_nat(0)), 4096n, ek), C2.le.refl(4096n))
  GZI(4096n, M.pf.done(G1.fr(PC.g0(W), [], 0, PC.pay(th), W)), th, W, PC.g0(W), [], 0, 0, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), W.rf(Lk.Bd(23n)), W.rf(1n+Arr.AR.P2(24n)), 4096n, Q.K13(),
    Arr.AR.P2(19n), A.PAY(th), A.K3(), Q.L32(), hP0, hA0, D.gok0(W, ok), hb00, D.bs0(W, ok), hpos, I.ltL(Pk.lenn(M.gs(W, PC.g0(W))), Nat.add(Pk.lenn([]), Pk.lenn(M.gs(W, PC.g0(W)))), Lk.Bd(29n), True{}, {==}, D.G0(W, ok)), hm0, hkb, W.rb(M.pf.done(G1.fr(PC.g0(W), [], 0, PC.pay(th), W))))
