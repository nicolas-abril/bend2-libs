# A next region's records (PAR-PLAN.md 10, item 2, the run's part A):
# the region before ends at a block head with its MT (lrs's XH), the
# chain's key there is xq, and the next view's region is taken at that key
# (the hit): lok2's NXO gives the good region spec_go finds, lrs's GOJ its
# records (NR). GOR: GOJ from lok's GO. NTW, XOK, NHT: the previous
# region's JST and end give NXO's hT0 and hck, and ljr1's H1 step.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/hufflens.bend as Hl
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ../chain.bend as C
import ./lchk.bend as Lck
import ./lft.bend as Lft
import ./lgr.bend as Lg1
import ./linvx.bend as Lix
import ./lkey.bend as Lky
import ./lmt1.bend as Lm1
import ./lmt4.bend as Lm4
import ./lnx2.bend as Lx2
import ./lnx3.bend as Lx3
import ./lok.bend as Ok
import ./ltab.bend as Tb
import ./lfin.bend as Lfin
import ./lja.bend as Lj
import ./ljr1.bend as Ljr
import ./lok2.bend as Ok2
import ./lrs.bend as Lrs

# Exported: JST's next table T2 is NXO's hT0 (item 3's lapp(_, []))
def NTW(+T2: Arr.D.BT, +Q: Nat, +os: List<&2, U32>, +h: {Tb.TW(T2, Wo.tk(Q, os)) == True{} : Bool}) -> {Tb.TW(T2, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool}:
  Equal.trans(Bool, Tb.TW(T2, Lk.lapp(Wo.tk(Q, os), [])), Tb.TW(T2, Wo.tk(Q, os)), True{},
    Equal.cong(List<&2, U32>, Bool, w => Tb.TW(T2, w), Lk.lapp(Wo.tk(Q, os), []), Wo.tk(Q, os), Lk.lapp.nil(Wo.tk(Q, os))), h)

# Exported: the buffer check at a region's end that ends at a block head
# is NXO's hck
def XOK(+x: Lg1.Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +t: Arr.D.BT, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +k: Ws.Sk,
    +hx: {x == Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k} : Lg1.Xd}, +h: {Lfin.xok(x, z, I, N, d) == True{} : Bool})
    -> {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}:
  Equal.trans(Bool, Lfin.xok(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, z, I, N, d), Lfin.xok(x, z, I, N, d), True{},
    Equal.cong(Lg1.Xd, Bool, y => Lfin.xok(y, z, I, N, d), Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, x, Equal.sym(Lg1.Xd, x, Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, hx)), h)

# Exported: JST's step when the flag stays up (xk), as ljr1's H1 wants it
def NHT(+z: List<&2, U32>, +x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +rs0: List<&2, Ljr.Rg>,
    +T0: Arr.D.BT, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +key: U32, +T2: Arr.D.BT, +hb: {Lfin.xk(x, z, I, N, d) == True{} : Bool},
    +es: {C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), []} : C.Ja})
    -> {C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), True{}, []} : C.Ja}:
  %hb : {C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), _, []} : C.Ja}
  es

# Exported: a good region taken at the chain's key kc, its records
type NR<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -vn: U32, -inb: U32, -eof: Bool, -vs: U32, -kk: U32, -kc: U32, -rs0: List<&2, Ljr.Rg>, -s: C.Sx> is Data:
  NR{x: Lg1.Xd, ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, hs: {s == Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, kk) : C.Sx}, rj: Lrs.RJ<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms, vn, inb, eof, vs, kk, kc, rs0>}

# Exported: lrs's GOJ from lok's GO
def GOR(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32}, +rs0: List<&2, Ljr.Rg>, -s: C.Sx,
    go: Ok.GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, kk, s>) -> NR<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, kk, kc, rs0, s>:
  match go:
    case Ok.GO{+x, +ks, +ms, +hs, +rg}:
      NR{x, ks, ms, hs, Lrs.GOJ(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, x, ks, ms, vn, inb, eof, vs, kk, kc, hk, rs0, rg)}

# Exported: the next region, taken at the key the region before left
def NRJ(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool},
    +hq: {Nat.is_lt(Hb.rP(Lm1.rk(z, I, N, r)), Nat.add(C2.halfk(3n, Hb.rC(Lm1.rk(z, I, N, r))), Sx)) == False{} : Bool},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h32: {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +n2: U32, +d2: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32,
    +inb: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +k2: U32, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +t: Arr.D.BT, +k: Ws.Sk, +rs0: List<&2, Ljr.Rg>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> NR<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), rs0, C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  GOR(K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, ev2, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), Nt.ueq((U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), hk), rs0, C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0),
    Ok2.NXO(K, hok, out, z, I, N, n, d, Q, G, os, pos, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, hNd, e15, h15, hQ, hbn, hck, hB, p, hp, hp32, Sx, N2, sw, hs, hN, hq, hge, hb2, e32, h32e, h32, n2, d2, lim, e0, m, P, Q6, T0, ev2, h1, stop, inb, inb2, eof2, vs2, k2, hT0, hk, hI2, hX, hX2, mt))
