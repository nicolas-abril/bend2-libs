# C, batch by batch: the CRC of a byte list is a fold (clm), so the CRC
# carried across tar cz's batches as prior is the CRC of all their bytes
# (CF), and the CRC tar x computes over the decoded archive is the same
# fold (EXT). pm, pure's fold, over a packed list reads its bytes in
# order (PMA).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/divmod.bend as DM
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../crc32/crc32.bend as Crc32
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./crc.bend as Crc
import ./crcl.bend as L
import ./crcf.bend as F
import ./gget.bend as G
import ./fm.bend as M
import ./gzm.bend as GZM
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzb.bend as GB

# The fold
# --------

# the CRC register over a byte list, each byte masked
def clm.go(xs: List<&2, U32>, +c: U32) -> U32:
  match xs:
    case Nil{}:
      c
    case Con{x, t}:
      clm.go(t, Crc32.byte(c, U32.and(x, 255)))

def clm(+c: U32, xs: List<&2, U32>) -> U32:
  clm.go(xs, c)

# the same, unmasked
def cl.go(xs: List<&2, U32>, +c: U32) -> U32:
  match xs:
    case Nil{}:
      c
    case Con{x, t}:
      cl.go(t, Crc32.byte(c, x))

def cl(+c: U32, xs: List<&2, U32>) -> U32:
  cl.go(xs, c)

def CLA(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) -> {clm(c, T.app(xs, ys)) == clm(clm(c, xs), ys) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      CLA(t, ys, Crc32.byte(c, U32.and(x, 255)))

def CLB(xs: List<&2, U32>, +c: U32) -> {cl(c, R.bytes(xs)) == clm(c, xs) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      CLB(t, Crc32.byte(c, U32.and(x, 255)))

# n bytes of zs from i
def sub.go(n: Nat, +zs: List<&2, U32>, +i: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{T3.at(zs, i), sub.go(k, zs, 1n+i)}

def sub(+zs: List<&2, U32>, +i: Nat, n: Nat) -> List<&2, U32>:
  sub.go(n, zs, i)

def SUBC(n: Nat, +z: U32, +t: List<&2, U32>, +i: Nat) -> {sub(Con{z, t}, 1n+i, n) == sub(t, i, n) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{T3.at(t, i), l}, sub(Con{z, t}, 2n+i, k), sub(t, 1n+i, k), SUBC(k, z, t, 1n+i))

def SUBB(zs: List<&2, U32>) -> {sub(zs, 0n, Pk.lenn(zs)) == R.bytes(zs) : List<&2, U32>}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +t}:
      Equal.trans(List<&2, U32>, Con{U32.and(z, 255), sub(Con{z, t}, 1n, Pk.lenn(t))}, Con{U32.and(z, 255), sub(t, 0n, Pk.lenn(t))}, Con{U32.and(z, 255), R.bytes(t)},
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(z, 255), l}, sub(Con{z, t}, 1n, Pk.lenn(t)), sub(t, 0n, Pk.lenn(t)), SUBC(Pk.lenn(t), z, t, 0n)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(z, 255), l}, sub(t, 0n, Pk.lenn(t)), R.bytes(t), SUBB(t)))

def XX(+x: U32) -> {U32.xor(U32.xor(x, 4294967295), 4294967295) == x : U32}:
  Equal.trans(U32, U32.xor(U32.xor(x, 4294967295), 4294967295), U32.xor(x, U32.xor(4294967295, 4294967295)), x, L.u.xa(x, 4294967295, 4294967295), L.u.x0(x))

# Reading a packed list
# ---------------------

def snd(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# pm's byte at j is the packed byte at j
def PBL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {L.pB(t, j) == Pk.M.byte(d, t, P) : U32}:
  -A = Array<U32> & U32
  +q = (j >> 2n : U32)
  +sh = ((j .&. 3) << 3n : U32)
  +ba = Equal.cong(A, A, r => Words.wb_of(r, sh), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.D.bt.get(t, q)), G.gget(t, q))
  +e = Equal.trans(A, (Arr.AR.toArr(t), L.pB(t, j)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), Equal.sym(A, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), L.pB(t, j)), ba), Lk.bt(d, hd, t, h, j, P, hj, hb))
  Equal.cong(A, U32, r => snd(r), (Arr.AR.toArr(t), L.pB(t, j)), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), e)

# n steps of pm over zs reversed onto acc, from position lenn(acc) + i,
# fold zs's bytes from i
def PMA(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zs: List<&2, U32>, +acc: List<&2, U32>, +c: U32, +j: U32, +i: Nat, +P: Nat,
    +hP: {Nat.add(Pk.lenn(acc), i) == P : Nat}, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, n), Lk.Bd(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zs, acc)), Lk.Bd(d)) == True{} : Bool})
    -> {Crc.m2.c(L.pm(n, Pk.packr(d, Lk.rev_onto(zs, acc)), Crc.mm(c, j))) == cl(c, sub(zs, i, n)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      +rs = Lk.rev_onto(zs, acc)
      +t = Pk.packr(d, rs)
      +Bd = Lk.Bd(d)
      +hPb = Arr.BP.le.lt.trans(P, Nat.add(P, 1n+k), Bd, DM.nlt_add(P, 1n+k), hb)
      +e1 = PBL(d, hd, t, Pk.packr.perf(d, rs), j, P, hj, hPb)
      +e2 = Pk.Read(d, rs, P, Pk.q4.lt(P, Arr.AR.P2(d), hPb), hl)
      +e3 = Equal.trans(U32, Pk.Sp(rs, P), Pk.Sp(rs, Nat.add(Pk.lenn(acc), i)), T3.at(zs, i), Equal.cong(Nat, U32, z => Pk.Sp(rs, z), P, Nat.add(Pk.lenn(acc), i), Equal.sym(Nat, Nat.add(Pk.lenn(acc), i), P, hP)), T3.G(zs, acc, i))
      +eb = Equal.trans(U32, L.pB(t, j), Pk.M.byte(d, t, P), T3.at(zs, i), e1, Equal.trans(U32, Pk.M.byte(d, t, P), Pk.Sp(rs, P), T3.at(zs, i), e2, e3))
      +x = T3.at(zs, i)
      +eA = F.ADDS(P, k)
      +h1n = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 1n+k), 1n+P), Nat.is_lt(1n+Nat.add(P, k), 1n+P), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), Nat.add(P, 1n+k), 1n+Nat.add(P, k), eA), DM.nlt_add(P, k))
      +h1P = Arr.BP.le.lt.trans(1n+P, Nat.add(P, 1n+k), Bd, h1n, hb)
      +hj1 = Lk.succ.ok(d, h2, j, P, hj, h1P)
      +hP1 = Equal.trans(Nat, Nat.add(Pk.lenn(acc), 1n+i), 1n+Nat.add(Pk.lenn(acc), i), 1n+P, F.ADDS(Pk.lenn(acc), i), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Pk.lenn(acc), i), P, hP))
      +hb1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(P, k), Bd), Nat.is_lt(Nat.add(P, 1n+k), Bd), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bd), 1n+Nat.add(P, k), Nat.add(P, 1n+k), Equal.sym(Nat, Nat.add(P, 1n+k), 1n+Nat.add(P, k), eA)), hb)
      +ih = PMA(k, d, hd, h2, zs, acc, Crc32.byte(c, x), (j + 1 : U32), 1n+i, 1n+P, hP1, hj1, hb1, hl)
      Equal.trans(U32, Crc.m2.c(L.pm(k, t, Crc.mm(Crc32.byte(c, L.pB(t, j)), (j + 1 : U32)))), Crc.m2.c(L.pm(k, t, Crc.mm(Crc32.byte(c, x), (j + 1 : U32)))), cl(c, sub(zs, i, 1n+k)),
        Equal.cong(U32, U32, z => Crc.m2.c(L.pm(k, t, Crc.mm(Crc32.byte(c, z), (j + 1 : U32)))), L.pB(t, j), x, eb),
        ih)

# a word-aligned position
def al(+u: Word(30n)) -> U32:
  U32{WCon{False{}, WCon{False{}, u}}}

# 32768.s two low bits are clear
def tl2(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      match w:
        case WCon{a, w1}:
          match w1:
            case WCon{b, t}:
              t

# A batch
# -------

# a batch's CRC, from a word-aligned start: the fold over its payload
def BCV(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +u: Word(30n), +hu: {dc == U32{WCon{False{}, WCon{False{}, u}}} : U32}, +crc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool},
    +hb: {G2.bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, U32.to_nat(dep), B23, P24, B29) == True{} : Bool})
    -> {GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc) == U32.xor(clm(U32.xor(crc, 4294967295), G1.pb(g, dc, pay, W)), 4294967295) : U32}:
  -LU = List<&2, U32>
  +D = U32.to_nat(dep)
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +w = Lk.rev_onto(R.carry(H), [])
  +a = M.pf.acc(r)
  +pos = M.pf.pos(r)
  +n = (pos - dc : U32)
  +cc = U32.xor(crc, 4294967295)
  +S = al(u)
  +ra = Lk.rev_onto(b, w)
  +t1 = Pk.packr(D, ra)
  +FA = G1.FA(g, H, dc, pay, W)
  +ep = Equal.trans(Nat, U32.to_nat(n), U32.to_nat(R.len(b)), Pk.lenn(b), Equal.cong(U32, Nat, z => U32.to_nat(z), n, R.len(b), G2.st.ep(g, H, dc, k, pay, W, D, B23, P24, B29, hb)), Pk.eq.true(U32.to_nat(R.len(b)), Pk.lenn(b), G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)))
  +e7 = Pk.eq.true(U32.to_nat(dc), Pk.lenn(w), G2.bf.c7(r, b, H, dc, k, D, B23, P24, B29, hb))
  +hjS = Equal.trans(Nat, U32.to_nat(S), U32.to_nat(dc), Pk.lenn(w), Equal.cong(U32, Nat, z => U32.to_nat(z), S, dc, Equal.sym(U32, dc, S, hu)), e7)
  +c2 = G2.bf.c2(r, b, H, dc, k, D, B23, P24, B29, hb)
  +ela = Equal.cong(LU, Nat, z => Pk.lenn(z), a, ra, FA)
  +eLa = Equal.trans(Nat, Pk.lenn(a), Pk.lenn(ra), Nat.add(Pk.lenn(w), Pk.lenn(b)), ela, Equal.trans(Nat, Pk.lenn(ra), Nat.add(Pk.lenn(b), Pk.lenn(w)), Nat.add(Pk.lenn(w), Pk.lenn(b)), GZM.lro(b, w), Arr.C4.Nat.add_comm(Pk.lenn(b), Pk.lenn(w))))
  +hbB = Arr.BP.le.lt.trans(Nat.add(Pk.lenn(w), Pk.lenn(b)), Nat.add(Pk.lenn(a), 16n), Lk.Bd(D),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), Nat.is_lt(Nat.add(Nat.add(Pk.lenn(w), Pk.lenn(b)), 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 16n), Nat.add(Pk.lenn(w), Pk.lenn(b))), Pk.lenn(a), Nat.add(Pk.lenn(w), Pk.lenn(b)), eLa),
      DM.nlt_add(Nat.add(Pk.lenn(w), Pk.lenn(b)), 16n)), c2)
  +hl = Arr.BP.le.lt.trans(Pk.lenn(ra), Nat.add(Pk.lenn(a), 16n), Lk.Bd(D),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Pk.lenn(ra)), Nat.is_lt(Nat.add(Pk.lenn(ra), 16n), Pk.lenn(ra)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 16n), Pk.lenn(ra)), Pk.lenn(a), Pk.lenn(ra), ela),
      DM.nlt_add(Pk.lenn(ra), 16n)), c2)
  +pma = PMA(Pk.lenn(b), D, hd, h2, b, w, cc, S, 0n, Pk.lenn(w), F.ADD0(Pk.lenn(w)), hjS, hbB, hl)
  Equal.trans(U32, Crc.CV(Pk.packr(D, a), dc, n, crc), Crc.CV(t1, dc, n, crc), U32.xor(clm(cc, b), 4294967295),
    Equal.cong(LU, U32, z => Crc.CV(Pk.packr(D, z), dc, n, crc), a, ra, FA),
    Equal.trans(U32, Crc.CV(t1, dc, n, crc), Crc.CV(t1, S, n, crc), U32.xor(clm(cc, b), 4294967295),
      Equal.cong(U32, U32, z => Crc.CV(t1, z, n, crc), dc, S, hu),
      Equal.trans(U32, Crc.CV(t1, S, n, crc), U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t1, Crc.mm(cc, S))), 4294967295), U32.xor(clm(cc, b), 4294967295),
        F.FASTA(t1, u, n, crc),
        Equal.trans(U32, U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t1, Crc.mm(cc, S))), 4294967295), U32.xor(Crc.m2.c(L.pm(Pk.lenn(b), t1, Crc.mm(cc, S))), 4294967295), U32.xor(clm(cc, b), 4294967295),
          Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t1, Crc.mm(cc, S))), 4294967295), U32.to_nat(n), Pk.lenn(b), ep),
          Equal.trans(U32, U32.xor(Crc.m2.c(L.pm(Pk.lenn(b), t1, Crc.mm(cc, S))), 4294967295), U32.xor(cl(cc, sub(b, 0n, Pk.lenn(b))), 4294967295), U32.xor(clm(cc, b), 4294967295),
            Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(b), t1, Crc.mm(cc, S))), cl(cc, sub(b, 0n, Pk.lenn(b))), pma),
            Equal.trans(U32, U32.xor(cl(cc, sub(b, 0n, Pk.lenn(b))), 4294967295), U32.xor(cl(cc, R.bytes(b)), 4294967295), U32.xor(clm(cc, b), 4294967295),
              Equal.cong(LU, U32, z => U32.xor(cl(cc, z), 4294967295), sub(b, 0n, Pk.lenn(b)), R.bytes(b), SUBB(b)),
              Equal.cong(U32, U32, z => U32.xor(z, 4294967295), cl(cc, R.bytes(b)), clm(cc, b), CLB(b, cc))))))))

# The batches
# -----------

# the CRC carried as prior across the batches is the fold over all their
# payloads
def CF(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +u: Word(30n), +hu: {dc == U32{WCon{False{}, WCon{False{}, u}}} : U32}, +crc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +B23: Nat, +P24: Nat, +B29: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool},
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {G2.crcF(nb, g, H, dc, crc, dep, pay, W) == U32.xor(clm(U32.xor(crc, 4294967295), R.all_bytes(G2.bsF(nb, g, H, dc, pay, W))), 4294967295) : U32}:
  match nb, B:
    case 0n, bb:
      Arr.C1.Bool.clash.ft({G2.crcF(0n, g, H, dc, crc, dep, pay, W) == U32.xor(clm(U32.xor(crc, 4294967295), R.all_bytes(G2.bsF(0n, g, H, dc, pay, W))), 4294967295) : U32}, hk)
    case 1n+(+n), True{}:
      -LU = List<&2, U32>
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +cc = U32.xor(crc, 4294967295)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
      +X0 = G2.pick_u(d, BC, CN)
      +X2 = U32.xor(clm(cc, b), 4294967295)
      +X3 = U32.xor(clm(cc, R.cat_bytes(b, [])), 4294967295)
      +X4 = U32.xor(clm(cc, R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295)
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, BC, CN), d, True{}, eb)
      +e2 = BCV(g, H, dc, u, hu, crc, k, dep, pay, W, B23, P24, B29, hd, h2, hb)
      +ecat = Equal.trans(LU, R.cat_bytes(b, []), T.app(b, []), b, G1.capp(b, []), T1.app.nil(b))
      +e3 = Equal.cong(LU, U32, z => U32.xor(clm(cc, z), 4294967295), b, R.cat_bytes(b, []), Equal.sym(LU, R.cat_bytes(b, []), b, ecat))
      +e4 = Equal.cong(Bool, U32, z => U32.xor(clm(cc, R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295), True{}, d, Equal.sym(Bool, d, True{}, eb))
      Equal.trans(U32, X0, BC, X4, e1, Equal.trans(U32, BC, X2, X4, e2, Equal.trans(U32, X2, X3, X4, e3, e4)))
    case 1n+(+n), False{}:
      -LU = List<&2, U32>
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +cc = U32.xor(crc, 4294967295)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +ih = CF(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, tl2(32768), {==}, BC, (k + 1 : U32), dep, pay, W, B23, P24, B29, hd, h2, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +ebc = Equal.trans(U32, U32.xor(BC, 4294967295), U32.xor(U32.xor(clm(cc, b), 4294967295), 4294967295), clm(cc, b),
        Equal.cong(U32, U32, z => U32.xor(z, 4294967295), BC, U32.xor(clm(cc, b), 4294967295), BCV(g, H, dc, u, hu, crc, k, dep, pay, W, B23, P24, B29, hd, h2, hb)),
        XX(clm(cc, b)))
      +X0 = G2.pick_u(d, BC, CN)
      +X2 = U32.xor(clm(U32.xor(BC, 4294967295), A1), 4294967295)
      +X3 = U32.xor(clm(clm(cc, b), A1), 4294967295)
      +X4 = U32.xor(clm(cc, T.app(b, A1)), 4294967295)
      +X5 = U32.xor(clm(cc, R.cat_bytes(b, A1)), 4294967295)
      +X6 = U32.xor(clm(cc, R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295)
      +e1 = Equal.cong(Bool, U32, z => G2.pick_u(z, BC, CN), d, False{}, eb)
      +e3 = Equal.cong(U32, U32, z => U32.xor(clm(z, A1), 4294967295), U32.xor(BC, 4294967295), clm(cc, b), ebc)
      +e4 = Equal.cong(U32, U32, z => U32.xor(z, 4294967295), clm(clm(cc, b), A1), clm(cc, T.app(b, A1)), Equal.sym(U32, clm(cc, T.app(b, A1)), clm(clm(cc, b), A1), CLA(b, A1, cc)))
      +e5 = Equal.cong(LU, U32, z => U32.xor(clm(cc, z), 4294967295), T.app(b, A1), R.cat_bytes(b, A1), Equal.sym(LU, R.cat_bytes(b, A1), T.app(b, A1), G1.capp(b, A1)))
      +e6 = Equal.cong(Bool, U32, z => U32.xor(clm(cc, R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))})), 4294967295), False{}, d, Equal.sym(Bool, d, False{}, eb))
      Equal.trans(U32, X0, CN, X6, e1, Equal.trans(U32, CN, X2, X6, ih, Equal.trans(U32, X2, X3, X6, e3, Equal.trans(U32, X3, X4, X6, e4, Equal.trans(U32, X4, X5, X6, e5, e6)))))

# The decoded archive
# -------------------

# tar x's CRC over the decoded bytes A, packed at depth E: the same fold
def EXT(+E: Nat, +hd: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +A: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(A) : Nat}, +hb: {Nat.is_lt(Pk.lenn(A), Lk.Bd(E)) == True{} : Bool})
    -> {Crc32.fast(Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, []))), 0, n, 0) == (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, []))), U32.xor(clm(U32.xor(0, 4294967295), A), 4294967295)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  +t = Pk.packr(E, Lk.rev_onto(A, []))
  +cc = U32.xor(0, 4294967295)
  +S = al(Word.zero(30n))
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(A, [])), Lk.Bd(E)), Nat.is_lt(Nat.add(Pk.lenn(A), 0n), Lk.Bd(E)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(E)), Pk.lenn(Lk.rev_onto(A, [])), Nat.add(Pk.lenn(A), 0n), GZM.lro(A, [])),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(A), 0n), Lk.Bd(E)), Nat.is_lt(Pk.lenn(A), Lk.Bd(E)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(E)), Nat.add(Pk.lenn(A), 0n), Pk.lenn(A), F.ADD0(Pk.lenn(A))), hb))
  +pma = PMA(Pk.lenn(A), E, hd, h2, A, [], cc, S, 0n, 0n, {==}, {==}, hb, hl)
  +V0 = U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(cc, S))), 4294967295)
  +V1 = U32.xor(Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), 4294967295)
  +V2 = U32.xor(cl(cc, sub(A, 0n, Pk.lenn(A))), 4294967295)
  +V3 = U32.xor(cl(cc, R.bytes(A)), 4294967295)
  +V4 = U32.xor(clm(cc, A), 4294967295)
  +ev = Equal.trans(U32, Crc.CV(t, S, n, 0), V0, V4, F.FASTA(t, Word.zero(30n), n, 0),
    Equal.trans(U32, V0, V1, V4, Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t, Crc.mm(cc, S))), 4294967295), U32.to_nat(n), Pk.lenn(A), hn),
      Equal.trans(U32, V1, V2, V4, Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), cl(cc, sub(A, 0n, Pk.lenn(A))), pma),
        Equal.trans(U32, V2, V3, V4, Equal.cong(List<&2, U32>, U32, z => U32.xor(cl(cc, z), 4294967295), sub(A, 0n, Pk.lenn(A)), R.bytes(A), SUBB(A)),
          Equal.cong(U32, U32, z => U32.xor(z, 4294967295), cl(cc, R.bytes(A)), clm(cc, A), CLB(A, cc))))))
  Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, 0), (Arr.AR.toArr(t), Crc.CV(t, S, n, 0)), (Arr.AR.toArr(t), V4), Crc.fast.ok(t, S, n, 0), Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), Crc.CV(t, S, n, 0), V4, ev))
