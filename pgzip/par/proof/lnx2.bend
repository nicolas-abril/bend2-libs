# MT at the next key's snapshot, in the next region's view (PAR-PLAN.md
# 10, item 1): lnx1's MTE at a region's end, moved by MTV to the view Sx
# bytes on; there the moved snapshot is the restart snapshot at byte
# ck_b - sw of the new view (RSH: the snapshot's byte is the same input
# byte in both views, SPV). MTX: lgr's MT at the region's end (block head,
# not last, buffer check passed) gives MT in the next view at
# r0(ck_b - sw, ..), over the window's last Q bytes: the MT lft's SPGK
# takes at the next region's key.
import Base
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/cs2.bend as C2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/divmod.bend as DM
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ./lgr.bend as Lg1
import ./lchk.bend as Lck
import ./lkey.bend as Lky
import ./lmk.bend as Lmk
import ./lmt1.bend as Lm1
import ./lview.bend as Lv
import ./lnx1.bend as Lx1

# Bytes of a window
# -----------------

def ATK(xs: List<&2, U32>, n: Nat, i: Nat, +h: {Nat.is_lt(i, n) == True{} : Bool}) -> {Lk.at(List.take(&2, U32, xs, n), i) == Lk.at(xs, i) : U32}:
  match xs, n, i:
    case Nil{}, n, i:
      {==}
    case Con{+x, +t}, 0n, i:
      Nt.lt0.no({Lk.at(List.take(&2, U32, Con{x, t}, 0n), i) == Lk.at(Con{x, t}, i) : U32}, i, h)
    case Con{+x, +t}, 1n+p, 0n:
      {==}
    case Con{+x, +t}, 1n+p, 1n+q:
      ATK(t, p, q, h)

def ATD(xs: List<&2, U32>, k: Nat, +i: Nat) -> {Lk.at(List.drop(&2, U32, xs, k), i) == Lk.at(xs, Nat.add(k, i)) : U32}:
  match xs, k:
    case Nil{}, k:
      {==}
    case Con{+x, +t}, 0n:
      {==}
    case Con{+x, +t}, 1n+p:
      ATD(t, p, i)

# byte j of the window (I, N) is z's byte I + j
def SPN(+z: List<&2, U32>, +I: Nat, +N: Nat, +j: Nat, +h: {Nat.is_lt(j, N) == True{} : Bool}) -> {Pk.Sp(Wp.win(z, I, N), j) == Lk.at(z, Nat.add(I, j)) : U32}:
  +X = List.drop(&2, U32, z, I)
  Equal.trans(U32, Pk.Sp(Wp.win(z, I, N), j), Lk.at(List.take(&2, U32, X, N), j), Lk.at(z, Nat.add(I, j)), Lk.at.ro(List.take(&2, U32, X, N), [], j),
    Equal.trans(U32, Lk.at(List.take(&2, U32, X, N), j), Lk.at(X, j), Lk.at(z, Nat.add(I, j)), ATK(X, N, j, h), ATD(z, I, j)))

# Exported: the same byte seen from the view Sx bytes on
def SPV(+z: List<&2, U32>, +I: Nat, +N: Nat, +N2: Nat, +Sx: Nat, +j: Nat, +hjN: {Nat.is_lt(j, N) == True{} : Bool}, +hS: {Nat.is_lt(j, Sx) == False{} : Bool}, +hj2: {Nat.is_lt(Nat.sub(j, Sx), N2) == True{} : Bool})
    -> {Pk.Sp(Wp.win(z, I, N), j) == Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), Nat.sub(j, Sx)) : U32}:
  +I2 = Nat.add(I, Sx)
  +j2 = Nat.sub(j, Sx)
  Equal.trans(U32, Pk.Sp(Wp.win(z, I, N), j), Lk.at(z, Nat.add(I, j)), Pk.Sp(Wp.win(z, I2, N2), j2), SPN(z, I, N, j, hjN),
    Equal.trans(U32, Lk.at(z, Nat.add(I, j)), Lk.at(z, Nat.add(I2, j2)), Pk.Sp(Wp.win(z, I2, N2), j2),
      Equal.cong(Nat, U32, v => Lk.at(z, v), Nat.add(I, j), Nat.add(I2, j2), Equal.sym(Nat, Nat.add(I2, j2), Nat.add(I, j), Lv.EVV(I, j, Sx, hS))),
      Equal.sym(U32, Pk.Sp(Wp.win(z, I2, N2), j2), Lk.at(z, Nat.add(I2, j2)), SPN(z, I2, N2, j2, hj2))))

# Numbers
# -------

def SUBA(B: Nat, S: Nat, +h: {Nat.is_lt(B, S) == False{} : Bool}) -> {Nat.sub(Nat.add(B, 1n), S) == Nat.add(Nat.sub(B, S), 1n) : Nat}:
  match B, S:
    case 0n, 0n:
      {==}
    case 1n+b, 0n:
      {==}
    case 0n, 1n+s:
      Nt.clash.ft({Nat.sub(Nat.add(0n, 1n), 1n+s) == Nat.add(Nat.sub(0n, 1n+s), 1n) : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+b, 1n+s:
      SUBA(b, s, h)

def SUB1(B: Nat, S: Nat, +h: {Nat.is_lt(B, S) == False{} : Bool}) -> {Nat.sub(1n+B, S) == 1n+Nat.sub(B, S) : Nat}:
  match B, S:
    case 0n, 0n:
      {==}
    case 1n+b, 0n:
      {==}
    case 0n, 1n+s:
      Nt.clash.ft({Nat.sub(1n, 1n+s) == 1n+Nat.sub(0n, 1n+s) : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+b, 1n+s:
      SUB1(b, s, h)

def GE1(B: Nat, S: Nat, +h: {Nat.is_lt(B, S) == False{} : Bool}) -> {Nat.is_lt(Nat.add(B, 1n), S) == False{} : Bool}:
  match B, S:
    case 0n, 0n:
      {==}
    case 1n+b, 0n:
      {==}
    case 0n, 1n+s:
      Nt.clash.ft({Nat.is_lt(Nat.add(0n, 1n), 1n+s) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+b, 1n+s:
      GE1(b, s, h)

# a difference below its minuend's bound
def SUBLT(+X: Nat, +S: Nat, +U: Nat, +hge: {Nat.is_lt(X, S) == False{} : Bool}, +h: {Nat.is_lt(X, U) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(X, S), U) == True{} : Bool}:
  Nt.lt.k(S, Nat.sub(X, S), U, (%Equal.sym(Nat, Nat.add(S, Nat.sub(X, S)), X, DM.add_sub(S, X, hge)) : {Nat.is_lt(_, U) == True{} : Bool}; h))

def ADD1(+x: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(Nat.add(U32.to_nat(x), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {U32.to_nat((x + 1 : U32)) == Nat.add(U32.to_nat(x), 1n) : Nat}:
  %Nt.one() : {U32.to_nat((x + 1 : U32)) == Nat.add(U32.to_nat(x), _) : Nat}
  Arr.BP.U.add(x, 1, (%h32e : {Nat.is_lt(Nat.add(U32.to_nat(x), U32.to_nat(1)), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; (%Equal.sym(Nat, U32.to_nat(1), 1n, Nt.one()) : {Nat.is_lt(Nat.add(U32.to_nat(x), _), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; h)))

# a snapshot's next byte, moved back by sw
def U1(+b: U32, +sw: U32, +hge: {Nat.is_lt(U32.to_nat(b), U32.to_nat(sw)) == False{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h32: {Nat.is_lt(Nat.add(U32.to_nat(b), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {((b + 1 : U32) - sw : U32) == ((b - sw : U32) + 1 : U32) : U32}:
  +tb = U32.to_nat(b)
  +ts = U32.to_nat(sw)
  +a1 = ADD1(b, e32, h32e, h32)
  +eB = Arr.BP.U.sub(b, sw, hge)
  +hlo = Equal.trans(Bool, Nat.is_lt(U32.to_nat((b + 1 : U32)), ts), Nat.is_lt(Nat.add(tb, 1n), ts), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, ts), U32.to_nat((b + 1 : U32)), Nat.add(tb, 1n), a1), GE1(tb, ts, hge))
  +n1 = Equal.trans(Nat, U32.to_nat(((b + 1 : U32) - sw : U32)), Nat.sub(U32.to_nat((b + 1 : U32)), ts), Nat.add(Nat.sub(tb, ts), 1n), Arr.BP.U.sub((b + 1 : U32), sw, hlo),
    Equal.trans(Nat, Nat.sub(U32.to_nat((b + 1 : U32)), ts), Nat.sub(Nat.add(tb, 1n), ts), Nat.add(Nat.sub(tb, ts), 1n), Equal.cong(Nat, Nat, v => Nat.sub(v, ts), U32.to_nat((b + 1 : U32)), Nat.add(tb, 1n), a1), SUBA(tb, ts, hge)))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((b - sw : U32)), 1n), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(Nat.add(Nat.sub(tb, ts), 1n), Arr.C4.Nat.up(e32, 1n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(v, 1n), Arr.C4.Nat.up(e32, 1n)), U32.to_nat((b - sw : U32)), Nat.sub(tb, ts), eB),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.sub(tb, ts), 1n), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(Nat.sub(Nat.add(tb, 1n), ts), Arr.C4.Nat.up(e32, 1n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(e32, 1n)), Nat.add(Nat.sub(tb, ts), 1n), Nat.sub(Nat.add(tb, 1n), ts), Equal.sym(Nat, Nat.sub(Nat.add(tb, 1n), ts), Nat.add(Nat.sub(tb, ts), 1n), SUBA(tb, ts, hge))),
      SUBLT(Nat.add(tb, 1n), ts, Arr.C4.Nat.up(e32, 1n), GE1(tb, ts, hge), h32)))
  +n2 = Equal.trans(Nat, U32.to_nat(((b - sw : U32) + 1 : U32)), Nat.add(U32.to_nat((b - sw : U32)), 1n), Nat.add(Nat.sub(tb, ts), 1n), ADD1((b - sw : U32), e32, h32e, hb2),
    Equal.cong(Nat, Nat, v => Nat.add(v, 1n), U32.to_nat((b - sw : U32)), Nat.sub(tb, ts), eB))
  Nt.uinj(((b + 1 : U32) - sw : U32), ((b - sw : U32) + 1 : U32), Equal.trans(Nat, U32.to_nat(((b + 1 : U32) - sw : U32)), Nat.add(Nat.sub(tb, ts), 1n), U32.to_nat(((b - sw : U32) + 1 : U32)), n1, Equal.sym(Nat, U32.to_nat(((b - sw : U32) + 1 : U32)), Nat.add(Nat.sub(tb, ts), 1n), n2)))

# The snapshot moved
# ------------------

# Exported: the restart snapshot at byte b of the view (I, N), moved Sx
# bytes on, is the restart snapshot at byte b - sw of the view (I + Sx, N2)
def RSH(+z: List<&2, U32>, +I: Nat, +N: Nat, +N2: Nat, +Sx: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +b: U32, +j: U32, +Cn: Nat,
    +hge: {Nat.is_lt(U32.to_nat(b), Sx) == False{} : Bool}, +hbN: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(b), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h32: {Nat.is_lt(Nat.add(U32.to_nat(b), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Wf.rsh(As.r0(b, U32.to_nat(b), j, Cn, Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), sw, Sx) == As.r0((b - sw : U32), U32.to_nat((b - sw : U32)), j, Cn, Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((b - sw : U32)))) : Hb.RS}:
  +tb = U32.to_nat(b)
  +b2 = (b - sw : U32)
  +W2 = Wp.win(z, Nat.add(I, Sx), N2)
  +SP1 = Pk.Sp(Wp.win(z, I, N), tb)
  +SP2 = Pk.Sp(W2, U32.to_nat(b2))
  +hge2 = Equal.trans(Bool, Nat.is_lt(tb, U32.to_nat(sw)), Nat.is_lt(tb, Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(tb, v), U32.to_nat(sw), Sx, hs), hge)
  +eB = Equal.trans(Nat, U32.to_nat(b2), Nat.sub(tb, U32.to_nat(sw)), Nat.sub(tb, Sx), Arr.BP.U.sub(b, sw, hge2), Equal.cong(Nat, Nat, v => Nat.sub(tb, v), U32.to_nat(sw), Sx, hs))
  +eSp = Equal.trans(U32, SP1, Pk.Sp(W2, Nat.sub(tb, Sx)), SP2, SPV(z, I, N, N2, Sx, tb, hbN, hge, hb2), Equal.cong(Nat, U32, v => Pk.Sp(W2, v), Nat.sub(tb, Sx), U32.to_nat(b2), Equal.sym(Nat, U32.to_nat(b2), Nat.sub(tb, Sx), eB)))
  +eP = Equal.trans(Nat, Nat.sub(1n+tb, Sx), 1n+Nat.sub(tb, Sx), 1n+U32.to_nat(b2), SUB1(tb, Sx, hge), Equal.cong(Nat, Nat, v => 1n+v, Nat.sub(tb, Sx), U32.to_nat(b2), Equal.sym(Nat, U32.to_nat(b2), Nat.sub(tb, Sx), eB)))
  %U1(b, sw, hge2, e32, h32e, h32) : {Wf.rsh(As.r0(b, tb, j, Cn, SP1), sw, Sx) == Hb.RS{_, U32.shrn(SP2, U32.to_nat(j)), (8 - j : U32), 1n+U32.to_nat(b2), Cn} : Hb.RS}
  %eSp : {Wf.rsh(As.r0(b, tb, j, Cn, SP1), sw, Sx) == Hb.RS{((b + 1 : U32) - sw : U32), U32.shrn(_, U32.to_nat(j)), (8 - j : U32), 1n+U32.to_nat(b2), Cn} : Hb.RS}
  %eP : {Wf.rsh(As.r0(b, tb, j, Cn, SP1), sw, Sx) == Hb.RS{((b + 1 : U32) - sw : U32), U32.shrn(SP1, U32.to_nat(j)), (8 - j : U32), _, Cn} : Hb.RS}
  {==}

# lmt1's rk moved: the state of the next view's restart snapshot
def RKV(+z: List<&2, U32>, +I: Nat, +N: Nat, +N2: Nat, +Sx: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hbN: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h32: {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Wf.ssh(Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, sw, Sx) == Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}} : Ws.Sp}:
  +b = CK.ck_b(Hb.rpos(r), Hb.rcnt(r))
  +j = CK.ck_j(Hb.rpos(r), Hb.rcnt(r))
  +Cn = U32.to_nat((8 - j : U32))
  Equal.cong(Hb.RS, Ws.Sp, x => Ws.SH{x, oN, fs, ps, False{}}, Wf.rsh(Lm1.rk(z, I, N, r), sw, Sx), As.r0((b - sw : U32), U32.to_nat((b - sw : U32)), j, Cn, Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((b - sw : U32)))),
    RSH(z, I, N, N2, Sx, sw, hs, b, j, Cn, hge, hbN, hb2, e32, h32e, h32))

# Exported: a region's end reader (block head, not last, MT over the
# chunk's bytes os, at least Q of them), its buffer check passed: MT in
# the view Sx bytes on, at the restart snapshot at byte ck_b - sw there,
# over the window's last Q bytes at pos p. The view facts (the snapshot's
# byte in both views, hq for MTV) are hypotheses (step 11).
def MTX(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool},
    +hq: {Nat.is_lt(Hb.rP(Lm1.rk(z, I, N, r)), Nat.add(C2.halfk(3n, Hb.rC(Lm1.rk(z, I, N, r))), Sx)) == False{} : Bool},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h32: {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}}, done, D>:
  %RKV(z, I, N, N2, Sx, sw, hs, r, oN, fs, ps, hge, hbn, hb2, e32, h32e, h32) : Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, _, done, D>
  Lx1.MTV(K, out, z, I, N, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, done, D, Sx, N2, sw, hs, hN, hq, Equal.trans(Bool, Lmk.mid(Ws.srd(Wf.ssh(Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, sw, Sx))), Lmk.mid(Ws.srd(Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}})), False{}, Equal.cong(Ws.Sp, Bool, v => Lmk.mid(Ws.srd(v)), Wf.ssh(Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, sw, Sx), Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}}, RKV(z, I, N, N2, Sx, sw, hs, r, oN, fs, ps, hge, hbn, hb2, e32, h32e, h32)), Lmk.RKM((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32))), Lky.DEC8L(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))))),
    Lx1.MTE(K, out, z, I, N, n, d, Q, G, os, pos, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, e15, h15, hQ, hbn, hck, hB, p, hp, mt))
