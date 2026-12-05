# tar cz's batches from the world (pg.bend), part 5: the fuel. gzok's
# batches make at most C requests each (k <= 16384 fills, fewer than 64
# parts from cdi4's E2, 2 for the end), C = 16384 + 63 + 2 kept abstract
# (GT); at 4096 batches that is below 2^27, and names + requests + 2 stay
# below 2^32 (F).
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
import ./pc.bend as PC
import ./cf.bend as CF
import ./cm.bend as CM
import ./em.bend as EM
import ./gzb.bend as GB
import ./cdi4.bend as I4
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzl6.bend as G6
import ./pd2.bend as A
import ./pd3.bend as B
import ./pd4.bend as D
import ./pg2.bend as Q
import ./pg3.bend as P3
import ./pg4.bend as P4

# k <= Ck, p <= Cp, t <= 2 + M: k + (p + t) <= (Ck + (Cp + 2)) + M
def ST(+k: Nat, +p: Nat, +t: Nat, +Ck: Nat, +Cp: Nat, +M: Nat, +hk: {Nat.is_lt(k, 1n+Ck) == True{} : Bool}, +hp: {Nat.is_lt(p, 1n+Cp) == True{} : Bool}, +ht: {Nat.is_lt(t, 1n+Nat.add(2n, M)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(k, Nat.add(p, t)), 1n+Nat.add(Nat.add(Ck, Nat.add(Cp, 2n)), M)) == True{} : Bool}:
  +h1 = C2.add.le(p, t, Cp, Nat.add(2n, M), hp, ht)
  +h2 = C2.add.le(k, Nat.add(p, t), Ck, Nat.add(Cp, Nat.add(2n, M)), hk, h1)
  +e = Equal.trans(Nat, Nat.add(Nat.add(Ck, Nat.add(Cp, 2n)), M), Nat.add(Ck, Nat.add(Nat.add(Cp, 2n), M)), Nat.add(Ck, Nat.add(Cp, Nat.add(2n, M))),
    Arr.C4.Nat.add_assoc(Ck, Nat.add(Cp, 2n), M), Equal.cong(Nat, Nat, z => Nat.add(Ck, z), Nat.add(Nat.add(Cp, 2n), M), Nat.add(Cp, Nat.add(2n, M)), Arr.C4.Nat.add_assoc(Cp, 2n, M)))
  C2.le.rwb(Nat.add(k, Nat.add(p, t)), Nat.add(Ck, Nat.add(Cp, Nat.add(2n, M))), Nat.add(Nat.add(Ck, Nat.add(Cp, 2n)), M), Equal.sym(Nat, Nat.add(Nat.add(Ck, Nat.add(Cp, 2n)), M), Nat.add(Ck, Nat.add(Cp, Nat.add(2n, M))), e), h2)

# u <= c as U32s, c abstract
def ULC(+c: U32, +u: U32, +v: U32, +e: {u == v : U32}, +h: {U32.is_le(v, c) == True{} : Bool}) -> {U32.is_le(u, c) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(u, c), U32.is_le(v, c), True{}, Equal.cong(U32, Bool, z => U32.is_le(z, c), u, v, e), h)

# One batch's parts: fewer than 64
def PN(+m: Nat, +b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool}) -> {Nat.is_lt(EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), 64n) == True{} : Bool}:
  +hbf = G2.ok.bf(m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29, hok)
  +eN = G2.st.ep(g, H, dc, k, PC.pay(th), W, U32.to_nat(PC.dep(th)), B23, P24, B29, hbf)
  +e8 = Pk.eq.true(U32.to_nat(R.len(G1.pb(g, dc, PC.pay(th), W))), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), G2.bf.c8(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29, hbf))
  +e7 = Pk.eq.true(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])), G2.bf.c7(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29, hbf))
  +eNL = Equal.trans(Nat, U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32)), U32.to_nat(R.len(G1.pb(g, dc, PC.pay(th), W))), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Equal.cong(U32, Nat, z => U32.to_nat(z), (M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32), R.len(G1.pb(g, dc, PC.pay(th), W)), eN), e8)
  +hL = Equal.trans(Nat, Nat.add(U32.to_nat(dc), U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32))), Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))),
    Equal.trans(Nat, Nat.add(U32.to_nat(dc), U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32))), Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32))), Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32))), U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])), e7), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), z), U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32)), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), eNL)),
    Equal.trans(Nat, Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Arr.C4.Nat.add_comm(Pk.lenn(Lk.rev_onto(R.carry(H), [])), Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Equal.sym(Nat, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), P3.Z.fa(th, W, g, H, dc))))
  +h6 = I.ltR(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), P24, 1n+Arr.AR.P2(24n), True{}, Equal.sym(Nat, 1n+Arr.AR.P2(24n), P24, e24), G2.bf.c6(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29, hbf))
  +hDN = I.ltL(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Nat.add(U32.to_nat(dc), U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32))), 1n+Arr.AR.P2(24n), True{}, Equal.sym(Nat, Nat.add(U32.to_nat(dc), U32.to_nat((M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), hL), h6)
  +hle = ULC(15237120, (M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32), R.len(G1.pb(g, dc, PC.pay(th), W)), eN, G2.bf.c11(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29, hbf))
  Q.PN64(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W))), I4.E2(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, (M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)) - dc : U32), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), U32.to_nat(PC.dep(th)), CF.d31(th), hL, hDN, G2.bf.c2(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29, hbf), hle))

# One batch's requests: k + (parts + t) <= C + M for t <= 2 + M
def GS(+m: Nat, +b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool}, +t: Nat, +ht: {Nat.is_lt(t, 1n+Nat.add(2n, Nat.mul(m, C))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(M.pf.k(G1.fr(g, H, dc, PC.pay(th), W)), Nat.add(EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), t)), 1n+Nat.add(C, Nat.mul(m, C))) == True{} : Bool}:
  +Mm = Nat.mul(m, C)
  +hk = I.ltR(M.pf.k(G1.fr(g, H, dc, PC.pay(th), W)), 1n+16384n, 1n+Ck, True{}, Equal.cong(Nat, Nat, z => 1n+z, 16384n, Ck, eK), B.B.k(th, W, g, Lk.rev_onto(R.carry(H), []), dc))
  +hp = I.ltR(EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), 64n, 1n+Cp, True{}, Equal.cong(Nat, Nat, z => 1n+z, 63n, Cp, eP), PN(m, b, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb))
  +h = ST(M.pf.k(G1.fr(g, H, dc, PC.pay(th), W)), EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), t, Ck, Cp, Mm, hk, hp, ht)
  I.ltR(Nat.add(M.pf.k(G1.fr(g, H, dc, PC.pay(th), W)), Nat.add(EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), t)), 1n+Nat.add(Nat.add(Ck, Nat.add(Cp, 2n)), Mm), 1n+Nat.add(C, Mm), True{}, Equal.cong(Nat, Nat, z => 1n+Nat.add(z, Mm), Nat.add(Ck, Nat.add(Cp, 2n)), C, eC), h)

# the last batch: its end's 2
def HT(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == True{} : Bool}) -> {Nat.is_lt(G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), 1n+Nat.add(2n, Nat.mul(m, C))) == True{} : Bool}:
  +e = Equal.trans(Nat, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), G2.pick_n(True{}, G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), 2n, Equal.cong(Bool, Nat, z => G2.pick_n(z, G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), True{}, eb), {==})
  I.ltL(2n, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), 1n+Nat.add(2n, Nat.mul(m, C)), True{}, Equal.sym(Nat, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), 2n, e), C2.le.addr(2n, Nat.mul(m, C)))

# not the last: the rest's
def HF(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}, +ih: {Nat.is_lt(G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W), 1n+Nat.mul(m, C)) == True{} : Bool}) -> {Nat.is_lt(G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), 1n+Nat.add(2n, Nat.mul(m, C))) == True{} : Bool}:
  +e = Equal.trans(Nat, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), G2.pick_n(False{}, G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W), Equal.cong(Bool, Nat, z => G2.pick_n(z, G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), False{}, eb), {==})
  I.ltL(G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W), G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), 1n+Nat.add(2n, Nat.mul(m, C)), True{}, Equal.sym(Nat, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W), e), C2.le.trans(G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W), Nat.mul(m, C), Nat.add(2n, Nat.mul(m, C)), ih, C2.le.addl(2n, Nat.mul(m, C))))

# the next gzok
def NX(+m: Nat, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {G2.gzok(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}:
  G2.ok.next(m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29, eb, hok)

# from the step to gzt's
def GL(+m: Nat, +b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(1n+m, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool}, +h: {Nat.is_lt(Nat.add(M.pf.k(G1.fr(g, H, dc, PC.pay(th), W)), Nat.add(EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)))), 1n+Nat.add(C, Nat.mul(m, C))) == True{} : Bool}) -> {Nat.is_lt(G2.gzt(1n+m, g, H, dc, level, PC.dep(th), PC.pay(th), W), 1n+Nat.mul(1n+m, C)) == True{} : Bool}:
  +X = Nat.add(M.pf.k(G1.fr(g, H, dc, PC.pay(th), W)), Nat.add(EM.pn(GB.bps(PC.dep(th), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), dc, M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W)), level, M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)))), G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W))))
  I.ltL(X, G2.gzt(1n+m, g, H, dc, level, PC.dep(th), PC.pay(th), W), 1n+Nat.mul(1n+m, C), True{}, {==}, I.ltR(X, 1n+Nat.add(C, Nat.mul(m, C)), 1n+Nat.mul(1n+m, C), True{}, {==}, h))

# n batches: gzt <= n C
def GT(n: Nat, b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +level: U32,
    +B23: Nat, +P24: Nat, +B29: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +Ck: Nat, +Cp: Nat, +C: Nat, +eK: {16384n == Ck : Nat}, +eP: {63n == Cp : Nat}, +eC: {Nat.add(Ck, Nat.add(Cp, 2n)) == C : Nat},
    +hok: {G2.gzok(n, g, H, dc, k, PC.dep(th), PC.pay(th), W, B23, P24, B29) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool})
    -> {Nat.is_lt(G2.gzt(n, g, H, dc, level, PC.dep(th), PC.pay(th), W), 1n+Nat.mul(n, C)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      match b:
        case True{}:
          GL(m, True{}, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb, GS(m, True{}, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), HT(m, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb)))
        case False{}:
          GL(m, False{}, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb, GS(m, False{}, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb, G2.pick_n(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), G2.gzt(m, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, level, PC.dep(th), PC.pay(th), W)), HF(m, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb,
            GT(m, M.pf.done(G1.fr(M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, PC.pay(th), W)), th, W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, (k + 1 : U32), level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, NX(m, th, W, g, H, dc, k, level, B23, P24, B29, e24, Ck, Cp, C, eK, eP, eC, hok, eb), P4.W.rb(M.pf.done(G1.fr(M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), R.push_bytes(G1.pb(g, dc, PC.pay(th), W), H), 32768, PC.pay(th), W)))))))

# 4096 C <= 2^27
def K27() -> {Nat.is_lt(Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n))), 1n+Arr.AR.P2(27n)) == True{} : Bool}:
  +a3 = Bn.MR(4096n, Nat.add(16384n, Nat.add(63n, 2n)), Arr.C4.Nat.up(15n, 1n), C2.nlt.le(Nat.add(16384n, Nat.add(63n, 2n)), Arr.C4.Nat.up(15n, 1n), {==}))
  +e = Equal.trans(Nat, Nat.mul(4096n, Arr.C4.Nat.up(15n, 1n)), Arr.C4.Nat.up(15n, 4096n), Arr.AR.P2(27n), A.mup(15n, 4096n),
    Equal.trans(Nat, Arr.C4.Nat.up(15n, 4096n), Arr.C4.Nat.up(15n, Arr.C4.Nat.up(12n, 1n)), Arr.AR.P2(27n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(15n, z), 4096n, Arr.C4.Nat.up(12n, 1n), {==}),
      Equal.trans(Nat, Arr.C4.Nat.up(15n, Arr.C4.Nat.up(12n, 1n)), Arr.C4.Nat.up(Nat.add(15n, 12n), 1n), Arr.AR.P2(27n), Bn.upa(15n, 12n, 1n),
        Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(15n, 12n), 1n), Arr.C4.Nat.up(27n, 1n), Arr.AR.P2(27n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(15n, 12n), 27n, {==}), Equal.sym(Nat, Arr.AR.P2(27n), Arr.C4.Nat.up(27n, 1n), A.p2u(27n))))))
  I.ltR(Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n))), 1n+Nat.mul(4096n, Arr.C4.Nat.up(15n, 1n)), 1n+Arr.AR.P2(27n), True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(4096n, Arr.C4.Nat.up(15n, 1n)), Arr.AR.P2(27n), e), a3)

# gztT unfolded, at any nb
def GTE(+nb: Nat, +W: List<&2, Tar.Wf>, +th: U32, +level: U32) -> {G2.gzt(nb, PC.g0(W), [], 0, level, PC.dep(th), PC.pay(th), W) == G6.gztT(nb, W, th, level) : Nat}:
  {==}

# the world's 4096 batches: their requests
def GTW(+W: List<&2, Tar.Wf>, +th: U32, +level: U32, +hok: {G2.gzok(4096n, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool})
    -> {Nat.is_lt(G2.gzt(4096n, PC.g0(W), [], 0, level, PC.dep(th), PC.pay(th), W), 1n+Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n)))) == True{} : Bool}:
  GT(4096n, M.pf.done(G1.fr(PC.g0(W), [], 0, PC.pay(th), W)), th, W, PC.g0(W), [], 0, 0, level, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), P4.W.rf(1n+Arr.AR.P2(24n)),
    16384n, 63n, Nat.add(16384n, Nat.add(63n, 2n)), P4.W.rf(16384n), P4.W.rf(63n), P4.W.rf(Nat.add(16384n, Nat.add(63n, 2n))), hok, P4.W.rb(M.pf.done(G1.fr(PC.g0(W), [], 0, PC.pay(th), W))))

def GTT(+W: List<&2, Tar.Wf>, +th: U32, +level: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(G6.gztT(4096n, W, th, level), 1n+Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n)))) == True{} : Bool}:
  I.ltL(G2.gzt(4096n, PC.g0(W), [], 0, level, PC.dep(th), PC.pay(th), W), G6.gztT(4096n, W, th, level), 1n+Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n))), True{}, GTE(4096n, W, th, level), GTW(W, th, level, P4.GZ0(W, th, ok)))

# the fuel: names + requests + 2 < 2^32
def F(+W: List<&2, Tar.Wf>, +th: U32, +level: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlen(Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), U32.to_nat(4294967295)) == True{} : Bool}:
  +NL = CM.nlen(Wo.names(W))
  +TG = G6.gztT(4096n, W, th, level)
  +Y = Arr.AR.P2(1n+29n)
  +h1 = C2.le.trans(TG, Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n))), Arr.AR.P2(27n), GTT(W, th, level, ok), K27())
  +h2 = C2.lelt(TG, Arr.AR.P2(27n), Y, h1, Arr.AR.p2.lt(27n, 1n+29n, {==}))
  +fu = A.FU2(Y, NL, 1n+TG, D.NL(W, ok), A.ltS(TG, Y, h2), A.hY())
  +hf = I.ltR(2n+Nat.add(NL, 1n+(1n+TG)), Nat.double(Nat.double(Y)), Arr.C4.Nat.up(32n, 1n), True{}, A.E32(), fu)
  +hg = I.ltL(2n+Nat.add(NL, 1n+(1n+TG)), 1n+(1n+Nat.add(NL, 1n+(1n+TG))), Arr.C4.Nat.up(32n, 1n), True{}, {==}, hf)
  +fs = A.FUS(U32.to_nat(4294967295), 1n+Nat.add(NL, 1n+(1n+TG)), A.ONEx(4294967295, {==}), hg)
  I.ltL(1n+Nat.add(NL, 1n+(1n+TG)), 1n+Nat.add(NL, 2n+TG), U32.to_nat(4294967295), True{}, {==}, fs)

# the same, verbose or not
def Fv(+vb: Bool, +W: List<&2, Tar.Wf>, +th: U32, +level: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 2n+G6.gztT(4096n, W, th, level)), U32.to_nat(4294967295)) == True{} : Bool}:
  +NL = CM.nlv(vb, Wo.names(W))
  +TG = G6.gztT(4096n, W, th, level)
  +Y = Arr.AR.P2(1n+29n)
  +h1 = C2.le.trans(TG, Nat.mul(4096n, Nat.add(16384n, Nat.add(63n, 2n))), Arr.AR.P2(27n), GTT(W, th, level, ok), K27())
  +h2 = C2.lelt(TG, Arr.AR.P2(27n), Y, h1, Arr.AR.p2.lt(27n, 1n+29n, {==}))
  +fu = A.FU2(Y, NL, 1n+TG, D.NLv(vb, W, ok), A.ltS(TG, Y, h2), A.hY())
  +hf = I.ltR(2n+Nat.add(NL, 1n+(1n+TG)), Nat.double(Nat.double(Y)), Arr.C4.Nat.up(32n, 1n), True{}, A.E32(), fu)
  +hg = I.ltL(2n+Nat.add(NL, 1n+(1n+TG)), 1n+(1n+Nat.add(NL, 1n+(1n+TG))), Arr.C4.Nat.up(32n, 1n), True{}, {==}, hf)
  +fs = A.FUS(U32.to_nat(4294967295), 1n+Nat.add(NL, 1n+(1n+TG)), A.ONEx(4294967295, {==}), hg)
  I.ltL(1n+Nat.add(NL, 1n+(1n+TG)), 1n+Nat.add(NL, 2n+TG), U32.to_nat(4294967295), True{}, {==}, fs)
