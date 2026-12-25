# The views run.bend reads as lcr2's VR (PAR-PLAN.md 12, xpb 51's plan
# item 4): each view of a batch after the view before it is RZ (empty, past
# the input), RN (spec_go gave SNone) or RG (it gave SGot, at the view's key
# 8 inb + k), with its HY built from its EV (lgr) and the chain's constant
# facts CF (lround). VRS takes one view in the input given what spec_go
# gives (lvk's SV, from SPGV); the batch's recursion is VRB.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/topa.bend as Ta
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lgr.bend as Lg1
import ./lrg.bend as Lrg
import ./lvk.bend as Lvk
import ./lht.bend as Lht
import ./lvf.bend as Lvf
import ./lcr2.bend as Lcr2
import ./lbad.bend as Lb
import ../run.bend as Rn
import ./lkey.bend as Lky
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvb.bend as Lvb
import ./lvr.bend as Lvr
import ../../../u64/u64.bend as U64
import ../../../u64/proof/word.bend as Uw

# HY
# --

# d8 is e8
def D8E(x: Nat) -> {Ta.d8(x) == Rd.e8(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => Nat.add(8n, k), Ta.d8(p), Rd.e8(p), D8E(p))

# ew's bound from N + 15
def EWB(eof: Bool, +N: Nat, +d: Nat, +h: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.lt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), h)
    case False{}:
      Nt.le.lt(N, Nat.add(N, 15n), Lk.Bd(d), Nt.le.addr(N, 15n), h)

# Exported: a view's HY from its EV and the chain's CF
def HYE(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32,
    +l0: U32, +e0: Nat, +m: Nat, +Pq: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, l0, e0, m, Pq, Q6>, +cf: Lr.CF(P, e, lim, Q),
    +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool},
    +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool},
    +ht: {Nat.is_lt(U32.to_nat(stop), Ta.d8(U32.to_nat(base))) == False{} : Bool})
    -> Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop):
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      ((hd, (h2, (hn, (hzI, (hE, (EWB(eof, N, d, hN15), (Lr.CF.he(P, e, lim, Q, cf), (Lr.CF.h2(P, e, lim, Q, cf), (Lr.CF.hlim(P, e, lim, Q, cf), (hQ, (dF1, (FL, (lf, (ef, (dF2, (FD, (ld, (ed, (hh, (hF1, (hF2, hN64))))))))))))))))))))),
        (cf, (hN15, (hNU, (hK, (hv, (hB, ht)))))))

# a key 8 inb + k in its view is not below the view's first bit
def KT8(+inb2: U32, +k2: U32, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hK2: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
    +hE2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(((inb2 << 3n) + k2 : U32)), Ta.d8(U32.to_nat(inb2))) == False{} : Bool}:
  +X = U32.to_nat(inb2)
  +K = U32.to_nat(k2)
  +Y = U32.to_nat(((inb2 << 3n) + k2 : U32))
  +eY = Lvf.LHS(inb2, k2, N2, e32, h32e, Lvf.K8(k2, N2, hK2), hE2)
  +h1 = Nt.le.rwb(Rd.e8(X), Nat.add(Rd.e8(X), K), Y, Equal.sym(Nat, Y, Nat.add(Rd.e8(X), K), eY), Nt.le.addr(Rd.e8(X), K))
  Nt.le.flip(Ta.d8(X), Y, Nt.le.rw(Ta.d8(X), Rd.e8(X), Y, D8E(X), h1))

# What spec_go gives
# ------------------

def VQE(-A: Array<U32>, -n: U32, -inb: U32, -eof: Bool, -stop: U32, -a: Array<U32>, -n2: U32, -inb2: U32, -eof2: Bool, -stop2: U32, +q: Lvk.VQ<A, n, inb, eof, stop, a, n2, inb2, eof2, stop2>)
    -> {C.Vw{a, n2, inb2, eof2, stop2} == C.Vw{A, n, inb, eof, stop} : C.Vw}:
  match q:
    case Lvk.VQ{+qa, +qn, +qi, +qe, +qs}:
      Equal.trans(C.Vw, C.Vw{a, n2, inb2, eof2, stop2}, C.Vw{A, n2, inb2, eof2, stop2}, C.Vw{A, n, inb, eof, stop}, Equal.cong(Array<U32>, C.Vw, x => C.Vw{x, n2, inb2, eof2, stop2}, a, A, qa),
        Equal.trans(C.Vw, C.Vw{A, n2, inb2, eof2, stop2}, C.Vw{A, n, inb2, eof2, stop2}, C.Vw{A, n, inb, eof, stop}, Equal.cong(U32, C.Vw, x => C.Vw{A, x, inb2, eof2, stop2}, n2, n, qn),
          Equal.trans(C.Vw, C.Vw{A, n, inb2, eof2, stop2}, C.Vw{A, n, inb, eof2, stop2}, C.Vw{A, n, inb, eof, stop}, Equal.cong(U32, C.Vw, x => C.Vw{A, n, x, eof2, stop2}, inb2, inb, qi),
            Equal.trans(C.Vw, C.Vw{A, n, inb, eof2, stop2}, C.Vw{A, n, inb, eof, stop2}, C.Vw{A, n, inb, eof, stop}, Equal.cong(Bool, C.Vw, x => C.Vw{A, n, inb, x, stop2}, eof2, eof, qe),
              Equal.cong(U32, C.Vw, x => C.Vw{A, n, inb, eof, x}, stop2, stop, qs)))))

# a view's region is its spec_go (every argument a variable)
def VSE(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +m: Nat, +e0: Nat)
    -> {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0) == C.spec_go(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, m, e0) : C.Sx}:
  {==}

# One view in the input
# ---------------------

# an RG view from its VX (ok2: spec_go ran), its key and SGE
def VRG(+z: List<&2, U32>, +e: Nat, +lim: U32, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +hd: Bool, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +Tq: Lcr2.Vq,
    +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool},
    +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool},
    +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
    +P2: Nat, +vv2: Nat, +stop2: U32, +ok2: Bool, +k2: U32, +vs2: U32,
    +ev: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, S.p2(15n), C.pl_lim(e0), e0, ml, Pv, Q6>, +cf: Lr.CF(P2, e, lim, S.p2(15n)),
    +hE: {Bool.or(Bool.not(eof2), Nat.is_eq(Nat.add(Nat.add(I, Sx), N2), Pk.lenn(z))) == True{} : Bool},
    +hv: {Nat.is_lt(2n+vv2, 32n) == True{} : Bool}, +hBv: {Nat.is_lt(Nat.add(N2, U32.to_nat(inb2)), Arr.AR.P2(vv2)) == True{} : Bool},
    +ht: {Nat.is_lt(U32.to_nat(stop2), Ta.d8(U32.to_nat(inb2))) == False{} : Bool},
    +hB: {Nat.is_lt(Nat.add(4n+N2, ob), B) == True{} : Bool},
    +vx: Lcr2.OX(hd, ok2, z, S.p2(15n), lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2),
    +pv: Lcr2.VR<z, e, lim, S.p2(15n), ml, e0, Pv, Q6, e32, ob, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>,
    +vq: Lcr2.OX(hd, True{}, z, S.p2(15n), lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2), +key: U32, +hkey: {key == ((inb2 << 3n) + k2 : U32) : U32}, +hsg: Lcr2.SGE(Lrg.vsx(z, Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, ml, e0), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, key))
    -> Lcr2.VR<z, e, lim, S.p2(15n), ml, e0, Pv, Q6, e32, ob, B, hd, I, N, eof, base, stop, Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vt}, Tq>:
  match vq:
    case Lcr2.VX{+hP1, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +hLL}:
      Lcr2.RG{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vt, {==}, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, HYE(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, S.p2(15n), P2, vv2, inb2, stop2, C.pl_lim(e0), e0, ml, Pv, Q6, ev, cf, hE, hv, hBv, ht), hB, key,
        HYE(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, S.p2(15n), P2, vv2, inb2, key, C.pl_lim(e0), e0, ml, Pv, Q6, ev, cf, hE, hv, hBv, (%Equal.sym(U32, key, ((inb2 << 3n) + k2 : U32), hkey) : {Nat.is_lt(U32.to_nat(_), Ta.d8(U32.to_nat(inb2))) == False{} : Bool}; KT8(inb2, k2, N2, e32, h32e, hK2, hE2))),
        hsg, pv, ok2, k2, vs2, {==}, vx}

# Exported: the view (I + Sx, N2, inb2, ...) after the view (I, N, eof,
# base, stop) with the views vt after it (pv), by what its spec_go gave (v,
# with lvk's SV): SNone is RN, SGot is RG (its key's HY by KT8)
# What spec_go gives, as data: SNone of its view, or SGot at its key
type KD<-ok: Bool, -A: Array<U32>, -k: U32, -n: U32, -inb: U32, -eof: Bool, -vs: U32, -stop: U32, -l: Nat, -e: Nat> is Data:
  KN{hsx: {C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e) == C.SNone{C.Vw{A, n, inb, eof, vs}} : C.Sx}}
  KG{key: U32, hkey: {key == ((inb << 3n) + k : U32) : U32}, hok: {ok == True{} : Bool}, hsg: Lcr2.SGE(C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e), A, n, inb, eof, vs, key)}

def KGM(+ok: Bool, -A: Array<U32>, +k: U32, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, +key: U32, +hkey: {key == ((inb << 3n) + k : U32) : U32}, +hok: {ok == True{} : Bool},
    +hsg: Lcr2.SGE(C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e), A, n, inb, eof, vs, key)) -> KD<ok, A, k, n, inb, eof, vs, stop, l, e>:
  KG{key, hkey, hok, hsg}

def KOV(v: C.Sx, +ok: Bool, -A: Array<U32>, +k: U32, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat,
    +hp: Lvk.SV(A, n, inb, eof, vs, v), +hx: {C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e) == v : C.Sx}) -> KD<ok, A, k, n, inb, eof, vs, stop, l, e>:
  match v:
    case C.SNone{vw}:
      match vw:
        case C.Vw{a, +n3, +inb3, +eof3, +stop3}:
          KN{Equal.trans(C.Sx, C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e), C.SNone{C.Vw{a, n3, inb3, eof3, stop3}}, C.SNone{C.Vw{A, n, inb, eof, vs}}, hx,
            Equal.cong(C.Vw, C.Sx, w => C.SNone{w}, C.Vw{a, n3, inb3, eof3, stop3}, C.Vw{A, n, inb, eof, vs}, VQE(A, n, inb, eof, vs, a, n3, inb3, eof3, stop3, hp)))}
    case C.SOn{+st}:
      Nt.clash.ft(KD<ok, A, k, n, inb, eof, vs, stop, l, e>, Equal.sym(Bool, True{}, False{}, hp))
    case C.SGot{vw, x, +key}:
      match vw:
        case C.Vw{a, +n3, +inb3, +eof3, +stop3}:
          match hp:
            case Lvk.VQ{+qa, +qn, +qi, +qe, +qs}:
              KGM(ok, A, k, n, inb, eof, vs, stop, l, e, key, Lht.SGK(ok, a, k, n, inb, eof, vs, stop, l, e, C.Vw{a, n3, inb3, eof3, stop3}, x, key, (%Equal.sym(Array<U32>, a, A, qa) : {C.spec_go(ok, _, k, n, inb, eof, vs, stop, l, e) == C.SGot{C.Vw{a, n3, inb3, eof3, stop3}, x, key} : C.Sx}; hx)),
                Lht.SGT(ok, a, k, n, inb, eof, vs, stop, l, e, C.Vw{a, n3, inb3, eof3, stop3}, x, key, (%Equal.sym(Array<U32>, a, A, qa) : {C.spec_go(ok, _, k, n, inb, eof, vs, stop, l, e) == C.SGot{C.Vw{a, n3, inb3, eof3, stop3}, x, key} : C.Sx}; hx)),
                (%Equal.sym(C.Sx, C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e), C.SGot{C.Vw{a, n3, inb3, eof3, stop3}, x, key}, hx) : Lcr2.SGE(_, A, n, inb, eof, vs, key); (VQE(A, n, inb, eof, vs, a, n3, inb3, eof3, stop3, Lvk.VQ{qa, qn, qi, qe, qs}), {==})))

# Exported: KD from lvk's SPGV
def KOF(-x: C.Sx, +ok: Bool, -A: Array<U32>, +k: U32, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, r: Sigma<&1, &1, C.Sx, v => {v == x : C.Sx} & Lvk.SV(A, n, inb, eof, vs, v)>,
    +hxs: {x == C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e) : C.Sx}) -> KD<ok, A, k, n, inb, eof, vs, stop, l, e>:
  match r:
    case (v, q):
      match q:
        case (+ex, +hp):
          KOV(v, ok, A, k, n, inb, eof, vs, stop, l, e, hp, Equal.sym(C.Sx, v, C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e), Equal.trans(C.Sx, v, x, C.spec_go(ok, A, k, n, inb, eof, vs, stop, l, e), ex, hxs)))

def VRK(+z: List<&2, U32>, +e: Nat, +lim: U32, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +hd: Bool, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +Tq: Lcr2.Vq,
    +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool},
    +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool},
    +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2),
    +P2: Nat, +vv2: Nat, +stop2: U32, +ok2: Bool, +k2: U32, +vs2: U32,
    +ev: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, S.p2(15n), C.pl_lim(e0), e0, ml, Pv, Q6>, +cf: Lr.CF(P2, e, lim, S.p2(15n)),
    +hE: {Bool.or(Bool.not(eof2), Nat.is_eq(Nat.add(Nat.add(I, Sx), N2), Pk.lenn(z))) == True{} : Bool},
    +hv: {Nat.is_lt(2n+vv2, 32n) == True{} : Bool}, +hBv: {Nat.is_lt(Nat.add(N2, U32.to_nat(inb2)), Arr.AR.P2(vv2)) == True{} : Bool},
    +ht: {Nat.is_lt(U32.to_nat(stop2), Ta.d8(U32.to_nat(inb2))) == False{} : Bool},
    +hB: {Nat.is_lt(Nat.add(4n+N2, ob), B) == True{} : Bool},
    +vx: Lcr2.OX(hd, ok2, z, S.p2(15n), lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2),
    +pv: Lcr2.VR<z, e, lim, S.p2(15n), ml, e0, Pv, Q6, e32, ob, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>,
    +hne: {U32.is_eq(n2, 0) == False{} : Bool},
    +kd: KD<ok2, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, stop2, vs2, ml, e0>)
    -> Lcr2.VR<z, e, lim, S.p2(15n), ml, e0, Pv, Q6, e32, ob, B, hd, I, N, eof, base, stop, Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vt}, Tq>:
  match kd:
    case KN{+hsx}:
      Lcr2.RN{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vt, {==}, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2,
        HYE(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, S.p2(15n), P2, vv2, inb2, stop2, C.pl_lim(e0), e0, ml, Pv, Q6, ev, cf, hE, hv, hBv, ht), hB,
        Equal.trans(C.Sx, Lrg.vsx(z, Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, ml, e0), C.spec_go(ok2, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, stop2, vs2, ml, e0), C.SNone{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}}, VSE(z, Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, ml, e0), hsx),
        hne, pv, ok2, k2, vs2, {==}, vx}
    case KG{+key, +hkey, +hok, +hsg}:
      VRG(z, e, lim, ml, e0, Pv, Q6, e32, h32e, ob, B, hd, I, N, eof, base, stop, Tq, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, ok2, k2, vs2, ev, cf, hE, hv, hBv, ht, hB, vx, pv,
        (%hok : Lcr2.OX(hd, _, z, S.p2(15n), lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2); vx), key, hkey,
        (%Equal.sym(C.Sx, Lrg.vsx(z, Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, ml, e0), C.spec_go(ok2, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, stop2, vs2, ml, e0), VSE(z, Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, ml, e0)) : Lcr2.SGE(_, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, key); hsg))

# A view's own facts
# ------------------

# the two spellings of 2^k v agree
def UPE(k: Nat, +v: Nat) -> {U64.up(k, v) == Arr.C4.Nat.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.double(x), U64.up(p, v), Arr.C4.Nat.up(p, v), UPE(p, v))

# 2^32 = m + 1 for the largest word m (as gzip-frame's gq2 UM)
def UMX(+m: Nat, +t: Nat, +y: Nat, +one: Nat, +hm: {Nat.add(t, U64.up(32n, y)) == Nat.add(m, one) : Nat}, +ht: {t == 0n : Nat}, +hy: {y == 1n : Nat}, +hone: {one == 1n : Nat}) -> {U64.up(32n, 1n) == Nat.add(m, 1n) : Nat}:
  +ea = Equal.cong(Nat, Nat, x => Nat.add(x, U64.up(32n, y)), t, 0n, ht)
  +eb = Equal.cong(Nat, Nat, x => U64.up(32n, x), y, 1n, hy)
  +ec = Equal.cong(Nat, Nat, x => Nat.add(m, x), one, 1n, hone)
  Equal.trans(Nat, U64.up(32n, 1n), U64.up(32n, y), Nat.add(m, 1n), Equal.sym(Nat, U64.up(32n, y), U64.up(32n, 1n), eb),
    Equal.trans(Nat, U64.up(32n, y), Nat.add(t, U64.up(32n, y)), Nat.add(m, 1n), Equal.sym(Nat, Nat.add(t, U64.up(32n, y)), U64.up(32n, y), ea),
      Equal.trans(Nat, Nat.add(t, U64.up(32n, y)), Nat.add(m, one), Nat.add(m, 1n), hm, ec)))

# the largest word u is no less than any X below 2^32 (u a variable: the
# checker must not compare two closed forms of its value)
def MXL(+u: U32, +hu: {u == 4294967295 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +X: Nat, +hX: {Nat.is_lt(X, Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(u), X) == False{} : Bool}:
  +m = U32.to_nat(u)
  +e1 = UMX(m, U32.to_nat(U32.add(u, 1)), U64.bit(U32.is_lt(U32.add(u, 1), u)), U32.to_nat(1), Uw.A32(u, 1),
    (%Equal.sym(U32, u, 4294967295, hu) : {U32.to_nat(U32.add(_, 1)) == 0n : Nat}; {==}),
    (%Equal.sym(U32, u, 4294967295, hu) : {U64.bit(U32.is_lt(U32.add(_, 1), _)) == 1n : Nat}; {==}), {==})
  +e2 = Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), 1n+m, Equal.sym(Nat, U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), UPE(32n, 1n)),
    Equal.trans(Nat, U64.up(32n, 1n), Nat.add(m, 1n), 1n+m, e1, Arr.C4.Nat.add_comm(m, 1n)))
  Nt.le.nlt(X, m, (%e2 : {Nat.is_lt(X, _) == True{} : Bool}; (%h32e : {Nat.is_lt(X, Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; hX)))

# not b false gives b
def NOTF(b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

# Exported: ht, a view's stop (vvs) is no earlier than its first bit
def HTV.c(c: Bool, +z: List<&2, U32>, +size: U32, +cs: U32, +p2: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hp2: {U32.is_lt(p2, size) == True{} : Bool},
    +hc: {U32.is_le(Lw0.vlf(size, p2), cs) == c : Bool})
    -> {Nat.is_lt(U32.to_nat(D.pick(c, 4294967295, ((p2 + cs) << 3n : U32))), Ta.d8(U32.to_nat(p2))) == False{} : Bool}:
  match c:
    case True{}:
      +P2 = U32.to_nat(p2)
      MXL(D.pick(True{}, 4294967295, ((p2 + cs) << 3n : U32)), {==}, e32, h32e, Ta.d8(P2), (%Equal.sym(Nat, Ta.d8(P2), Rd.e8(P2), D8E(P2)) : {Nat.is_lt(_, Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; Lw0.E8Z(z, P2, Arr.C4.Nat.up(e32, 1n), Lw2.HPZ(z, size, p2, hsz, hp2), hz)))
    case False{}:
      +P2 = U32.to_nat(p2)
      +C = U32.to_nat(cs)
      +LF = U32.to_nat(Lw0.vlf(size, p2))
      +hcl = NOTF(Nat.is_lt(C, LF), Equal.trans(Bool, Bool.not(Nat.is_lt(C, LF)), U32.is_le(Lw0.vlf(size, p2), cs), False{}, Equal.sym(Bool, U32.is_le(Lw0.vlf(size, p2), cs), Bool.not(Nat.is_lt(C, LF)), Arr.BP.U.le(Lw0.vlf(size, p2), cs)), hc))
      +e2 = Lw0.NWR(z, size, cs, p2, e32, h32e, hsz, hzc, hp2)
      +hs = Nt.lt.le1(Nat.add(P2, C), Pk.lenn(z), Lvb.LTR(Nat.add(P2, C), Nat.add(P2, LF), Pk.lenn(z), Equal.trans(Nat, Nat.add(P2, LF), U32.to_nat(size), Pk.lenn(z), Lw0.VLF(size, p2, hp2), hsz), Nt.lt.addl(P2, C, LF, hcl)))
      +eS = Lky.SHL3((p2 + cs : U32), U32.to_nat((p2 + cs : U32)), {==}, e32, h32e, (%Equal.sym(Nat, U32.to_nat((p2 + cs : U32)), Nat.add(P2, C), e2) : {Nat.is_lt(Rd.e8(_), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; Lw0.E8Z(z, Nat.add(P2, C), Arr.C4.Nat.up(e32, 1n), hs, hz)))
      +eq = Equal.sym(Nat, U32.to_nat(((p2 + cs) << 3n : U32)), Rd.e8(Nat.add(P2, C)), Equal.trans(Nat, U32.to_nat(((p2 + cs) << 3n : U32)), Rd.e8(U32.to_nat((p2 + cs : U32))), Rd.e8(Nat.add(P2, C)), eS, Equal.cong(Nat, Nat, x => Rd.e8(x), U32.to_nat((p2 + cs : U32)), Nat.add(P2, C), e2)))
      Nt.le.flip(Ta.d8(P2), U32.to_nat(((p2 + cs) << 3n : U32)), Nt.le.rwb(Ta.d8(P2), Rd.e8(Nat.add(P2, C)), U32.to_nat(((p2 + cs) << 3n : U32)), eq, Nt.le.rw(Ta.d8(P2), Rd.e8(P2), Rd.e8(Nat.add(P2, C)), D8E(P2), Lvf.E8L(P2, C))))

def HTV(+z: List<&2, U32>, +size: U32, +cs: U32, +p2: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hp2: {U32.is_lt(p2, size) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(Lw1.vvs(size, cs, p2)), Ta.d8(U32.to_nat(p2))) == False{} : Bool}:
  HTV.c(U32.is_le(Lw0.vlf(size, p2), cs), z, size, cs, p2, e32, h32e, hsz, hz, hzc, hp2, {==})

# a view in the input is not empty (cs > 0, cs + look no wrap)
def VPOS.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat},
    +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool}, +hp: {U32.is_lt(p, size) == True{} : Bool})
    -> {Nat.is_lt(0n, U32.to_nat(D.pick(c, (cs + look : U32), Lw0.vlf(size, p)))) == True{} : Bool}:
  match c:
    case True{}:
      +C = U32.to_nat(cs)
      (%Equal.sym(Nat, U32.to_nat((cs + look : U32)), Nat.add(C, U32.to_nat(look)), hcl) : {Nat.is_lt(0n, _) == True{} : Bool}; Nt.lt.le(C, 0n, Nat.add(C, U32.to_nat(look)), hc0, Nt.le.addr(C, U32.to_nat(look))))
    case False{}:
      +P = U32.to_nat(p)
      +LF = U32.to_nat(Lw0.vlf(size, p))
      +h1 = Lvb.LTR(P, U32.to_nat(size), Nat.add(P, LF), Equal.sym(Nat, Nat.add(P, LF), U32.to_nat(size), Lw0.VLF(size, p, hp)), Nt.u.lt(p, size, hp))
      Nt.lt.addl.inv(P, 0n, LF, Nt.lt.rw(Nat.add(P, 0n), P, Nat.add(P, LF), Arr.C4.Nat.add_zero(P), h1))

def NZ.c(c: Bool, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}, +h: {Nat.is_lt(0n, U32.to_nat(n)) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, (%Nt.ueq(n, 0, hc) : {Nat.is_lt(0n, U32.to_nat(_)) == True{} : Bool}; h))

# Exported: hne
def NZV(+size: U32, +look: U32, +cs: U32, +p2: U32, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat},
    +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool}, +hp2: {U32.is_lt(p2, size) == True{} : Bool})
    -> {U32.is_eq(Rn.vw_n(size, look, cs, p2), 0) == False{} : Bool}:
  NZ.c(U32.is_eq(Rn.vw_n(size, look, cs, p2), 0), Rn.vw_n(size, look, cs, p2), {==}, VPOS.c(U32.is_lt((cs + look : U32), Lw0.vlf(size, p2)), size, look, cs, p2, hcl, hc0, hp2))

# Exported: hE, a view that ends the input ends at its end
def HEV.c(c: Bool, +z: List<&2, U32>, +size: U32, +n2: U32, +p2: U32, +I2: Nat, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +e2: {U32.to_nat(p2) == I2 : Nat},
    +hp2: {U32.is_lt(p2, size) == True{} : Bool}, +hc: {U32.is_eq(n2, Lw0.vlf(size, p2)) == c : Bool})
    -> {Bool.or(Bool.not(c), Nat.is_eq(Nat.add(I2, U32.to_nat(n2)), Pk.lenn(z))) == True{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +LF = U32.to_nat(Lw0.vlf(size, p2))
      +P2 = U32.to_nat(p2)
      +ea = Equal.trans(Nat, Nat.add(I2, U32.to_nat(n2)), Nat.add(P2, U32.to_nat(n2)), Nat.add(P2, LF), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(n2)), I2, P2, Equal.sym(Nat, P2, I2, e2)),
        Equal.cong(U32, Nat, x => Nat.add(P2, U32.to_nat(x)), n2, Lw0.vlf(size, p2), Nt.ueq(n2, Lw0.vlf(size, p2), hc)))
      +eb = Equal.trans(Nat, Nat.add(I2, U32.to_nat(n2)), Nat.add(P2, LF), Pk.lenn(z), ea, Equal.trans(Nat, Nat.add(P2, LF), U32.to_nat(size), Pk.lenn(z), Lw0.VLF(size, p2, hp2), hsz))
      (%Equal.sym(Nat, Nat.add(I2, U32.to_nat(n2)), Pk.lenn(z), eb) : {Nat.is_eq(_, Pk.lenn(z)) == True{} : Bool}; Lvb.EQR(Pk.lenn(z)))

# Exported: hBv, the view and its start fit in 2^v (the input does)
def HBV(+z: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p2: U32, +vv: Nat, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hp2: {U32.is_lt(p2, size) == True{} : Bool},
    +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat(Rn.vw_n(size, look, cs, p2)), U32.to_nat(p2)), Arr.AR.P2(vv)) == True{} : Bool}:
  +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p2))
  +P2 = U32.to_nat(p2)
  Nt.lelt(Nat.add(N2, P2), Pk.lenn(z), Arr.AR.P2(vv), Nt.le.rw(Nat.add(N2, P2), Nat.add(P2, N2), Pk.lenn(z), Arr.C4.Nat.add_comm(N2, P2), Lw2.HZI(z, size, look, cs, p2, P2, hsz, {==}, hp2)), hzv)

# Exported: hB, from the bound on a full view (cs + look)
def HBW(+size: U32, +look: U32, +cs: U32, +p2: U32, +ob: Nat, +B: Nat, +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(4n+U32.to_nat(Rn.vw_n(size, look, cs, p2)), ob), B) == True{} : Bool}:
  +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p2))
  Nt.lt.rw(Nat.add(Nat.add(4n, N2), ob), Nat.add(N2, Nat.add(4n, ob)), B,
    Equal.trans(Nat, Nat.add(Nat.add(4n, N2), ob), Nat.add(Nat.add(N2, 4n), ob), Nat.add(N2, Nat.add(4n, ob)), Equal.cong(Nat, Nat, x => Nat.add(x, ob), Nat.add(4n, N2), Nat.add(N2, 4n), Arr.C4.Nat.add_comm(4n, N2)), Arr.C4.Nat.add_assoc(N2, 4n, ob)),
    Lw0.HNK(size, look, cs, p2, Nat.add(4n, ob), B, hcB))

# One view of run.bend
# --------------------

# Exported: VX if the view's spec_go runs
def VXB.c(c: Bool, +z: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p2: U32, +k: U32, +d: Nat, +lim: U32, +e32: Nat, +hd: Bool, +I2: Nat, +Sx: Nat,
    +hc: {U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)) == c : Bool}, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +e2: {U32.to_nat(p2) == I2 : Nat}, +hp2: {U32.is_lt(p2, size) == True{} : Bool}, +hP1: {Bool.or(hd, Nat.is_lt(0n, Sx)) == True{} : Bool},
    +hS2: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, U32.to_nat(Rn.vw_n(size, look, cs, p2)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool})
    -> Lcr2.OX(hd, c, z, S.p2(15n), lim, 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, I2, Sx, U32.to_nat(Rn.vw_n(size, look, cs, p2)), Rn.vw_n(size, look, cs, p2), d, k, p2):
  match c:
    case False{}:
      {==}
    case True{}:
      +P2 = U32.to_nat(p2)
      +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p2))
      Lcr2.VX{hP1, Lw0.E8Z(z, P2, Arr.C4.Nat.up(e32, 1n), Lw2.HPZ(z, size, p2, hsz, hp2), hz), Nt.u.lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2), hc),
        Lw0.E8Z(z, Nat.add(P2, N2), Arr.C4.Nat.up(e32, 1n), Lw2.HZI(z, size, look, cs, p2, P2, hsz, {==}, hp2), hz), hS2,
        Lw2.EVN(z, size, look, cs, p2, I2, d, hsz, e2, hp2, hd32, h2d, hd29, hc1), h6,
        Nt.le.lt(N2, Nat.add(N2, 15n), Lk.Bd(d), Nt.le.addr(N2, 15n), Lw0.HNK(size, look, cs, p2, 15n, Lk.Bd(d), hc1)), hLL}

# Exported: run.bend's view at p2 (in the input, key k) after the view (I,
# N, eof, base, stop): the step's facts (hs ... he, hP1, hS2) are the
# caller's, the view's own come from the batch's constant facts and what its
# spec_go gives (lvk's SPGV)
def VRW(+z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +hd: Bool, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +Tq: Lcr2.Vq, +vt: List<&2, Lrg.Vd>, +p2: U32, +k: U32, +Sx: Nat,
    +hs: {U32.to_nat((p2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(p2), U32.to_nat(base)) == False{} : Bool},
    +hst: {stop == (p2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool},
    +hN: {Nat.is_lt(Nat.add(Sx, U32.to_nat(Rn.vw_n(size, look, cs, p2))), N) == False{} : Bool}, +he: Lv.EOK(eof, U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), N, Sx, U32.to_nat(Rn.vw_n(size, look, cs, p2))),
    +hP1: {Bool.or(hd, Nat.is_lt(0n, Sx)) == True{} : Bool}, +hS2: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, U32.to_nat(Rn.vw_n(size, look, cs, p2)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +e2: {U32.to_nat(p2) == Nat.add(I, Sx) : Nat}, +hp2: {U32.is_lt(p2, size) == True{} : Bool},
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +pv: Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, Nat.add(I, Sx), U32.to_nat(Rn.vw_n(size, look, cs, p2)), U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), p2, Lw1.vvs(size, cs, p2), vt, Tq>)
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, I, N, eof, base, stop, Con{Lrg.Vd{Nat.add(I, Sx), U32.to_nat(Rn.vw_n(size, look, cs, p2)), Rn.vw_n(size, look, cs, p2), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), k, p2, U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), Lw1.vvs(size, cs, p2), D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32))}, vt}, Tq>:
  VRK(z, e, lim, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, h32e, ob, B, hd, I, N, eof, base, stop, Tq, vt, p2, Sx, hs, hib, hst, hSN, hr, U32.to_nat(Rn.vw_n(size, look, cs, p2)), d, Rn.vw_n(size, look, cs, p2), U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), hN, he, Pc, vv, Lw1.vvs(size, cs, p2), U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), k, D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32)),
    Lw2.EVN(z, size, look, cs, p2, Nat.add(I, Sx), d, hsz, e2, hp2, hd32, h2d, hd29, hc1), cf,
    HEV.c(U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), z, size, Rn.vw_n(size, look, cs, p2), p2, Nat.add(I, Sx), hsz, e2, hp2, {==}), hv, HBV(z, size, look, cs, p2, vv, hsz, hp2, hzv), HTV(z, size, cs, p2, e32, h32e, hsz, hz, hzc, hp2), HBW(size, look, cs, p2, ob, B, hcB),
    VXB.c(U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), z, size, look, cs, p2, k, d, lim, e32, hd, Nat.add(I, Sx), Sx, {==}, hsz, hz, e2, hp2, hP1, hS2, hd32, h2d, h6, hd29, hc1, hLL), pv,
    NZV(size, look, cs, p2, hcl, hc0, hp2),
    KOF(C.spec_go(U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, Sx), U32.to_nat(Rn.vw_n(size, look, cs, p2))))), k, Rn.vw_n(size, look, cs, p2), p2, U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), Lw1.vvs(size, cs, p2), D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32)), 16384n, 17n), U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, Sx), U32.to_nat(Rn.vw_n(size, look, cs, p2))))), k, Rn.vw_n(size, look, cs, p2), p2, U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), Lw1.vvs(size, cs, p2), D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32)), 16384n, 17n,
      Lvk.SPGV(Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, Sx), U32.to_nat(Rn.vw_n(size, look, cs, p2))))), U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, Sx), U32.to_nat(Rn.vw_n(size, look, cs, p2))))), k, Rn.vw_n(size, look, cs, p2), p2, U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), Lw1.vvs(size, cs, p2), D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32)), 16384n, 17n, {==}), {==}))

# The views of a batch
# --------------------

# Exported: run.bend's view at p as the chain is at it (lcr2's Vq)
def vqv(+size: U32, +look: U32, +cs: U32, +p: U32) -> Lcr2.Vq:
  Lcr2.Vq{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p)}

def vqp(c: Bool, +a: Lcr2.Vq, +b: Lcr2.Vq) -> Lcr2.Vq:
  match c:
    case True{}:
      a
    case False{}:
      b

# Exported: the view a chain is at once the views after run.bend's view at p
# (keys ks) are gone: the last of them in the input, or p's own
def lvt(ks: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p: U32) -> Lcr2.Vq:
  match ks:
    case Nil{}:
      vqv(size, look, cs, p)
    case Con{+k, +t}:
      vqp(U32.is_lt((p + cs : U32), size), lvt(t, size, look, cs, (p + cs : U32)), vqv(size, look, cs, p))

# Exported: the same for a batch's views from p0 at the head (VRH)
def lvh(ks: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p0: U32) -> Lcr2.Vq:
  match ks:
    case Nil{}:
      Lcr2.Vq{U32.to_nat(p0), U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), p0, (p0 << 3n : U32)}
    case Con{+k, +t}:
      lvt(t, size, look, cs, p0)


# Exported: the views from q + cs on, q past the input: each RZ (empty, its
# spec_go does not run) after the view (I, N, eof, base, stop) before them
def VRZ(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +q: U32, +d: Nat, +e: Nat, +lim: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat,
    +hd: Bool, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +hq: {U32.is_lt(q, size) == False{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(q), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, I, N, eof, base, stop, Lw2.bvs(ks, spec, size, look, cs, (q + cs : U32), d), Lcr2.Vq{I, N, eof, base, stop}>:
  match ks:
    case Nil{}:
      Lcr2.RE{{==}, {==}}
    case Con{+k, +t}:
      +e2 = Lw2.NWK(cs, q, k, t, e32, h32e, hw)
      +hq2 = Lw2.PNX(size, cs, q, hq, e2)
      Lcr2.RZ{Lrg.Vd{U32.to_nat((q + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs : U32))), Rn.vw_n(size, look, cs, (q + cs : U32)), d, False{}, k, (q + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (q + cs : U32)), Lw0.vlf(size, (q + cs : U32))), Lw1.vvs(size, cs, (q + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (q + cs : U32)), 4294967295), Lw1.vvs(size, cs, (q + cs : U32)), (Lw1.vss(spec, size, cs, (q + cs : U32)) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, ((q + cs : U32) + cs : U32), d),
        Lw2.VFE(k, t, spec, size, look, cs, (q + cs : U32), d, Lw2.OKF(size, look, cs, (q + cs : U32), (k >> 3n : U32), hq2)),
        Equal.trans(Bool, U32.is_eq(Rn.vw_n(size, look, cs, (q + cs : U32)), 0), U32.is_eq(0, 0), True{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), Rn.vw_n(size, look, cs, (q + cs : U32)), 0, Lw2.VZP(size, look, cs, (q + cs : U32), hq2)), Nt.ueqr(0)),
        VRZ(t, z, spec, size, look, cs, (q + cs : U32), d, e, lim, e32, h32e, ob, B, hd, I, N, eof, base, stop, hq2, Lw2.HWT(cs, q, k, t, e32, e2, hw)),
        U32.to_nat((q + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs : U32))), Rn.vw_n(size, look, cs, (q + cs : U32)), d, k, (q + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (q + cs : U32)), Lw0.vlf(size, (q + cs : U32))), Lw1.vvs(size, cs, (q + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (q + cs : U32)), 4294967295), Lw1.vvs(size, cs, (q + cs : U32)), (Lw1.vss(spec, size, cs, (q + cs : U32)) << 3n : U32)), {==}}

# a head that is True or not
def ORZ(+hd: Bool, +X: Nat, +h: {Nat.is_lt(0n, X) == True{} : Bool}) -> {Bool.or(hd, Nat.is_lt(0n, X)) == True{} : Bool}:
  Equal.trans(Bool, Bool.or(hd, Nat.is_lt(0n, X)), Bool.or(hd, True{}), True{}, Equal.cong(Bool, Bool, b => Bool.or(hd, b), Nat.is_lt(0n, X), True{}, h), Lvb.ORT(hd))

# the view at p + cs after the view at p: in the input (VRW, the views
# after it by rec) or past it (RZ, the views after it by VRZ)
def VRB1.c(c2: Bool, +k: U32, +t: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +hd: Bool, +p: U32,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hc2: {U32.is_lt((p + cs : U32), size) == c2 : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    rec: {U32.is_lt((p + cs : U32), size) == True{} : Bool} -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), (p + cs : U32), Lw1.vvs(size, cs, (p + cs : U32)), Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d), lvt(t, size, look, cs, (p + cs : U32))>)
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), Lw2.bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d), vqp(c2, lvt(t, size, look, cs, (p + cs : U32)), vqv(size, look, cs, p))>:
  match c2:
    case True{}:
      +e2 = Lw2.NWK(cs, p, k, t, e32, h32e, hw)
      (%Equal.sym(Lcr2.Vq, vqp(True{}, lvt(t, size, look, cs, (p + cs : U32)), vqv(size, look, cs, p)), lvt(t, size, look, cs, (p + cs : U32)), {==}) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), Lw2.bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d), _>;
        (%Equal.sym(List<&2, Lrg.Vd>, Lw2.bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d), Con{Lrg.Vd{Nat.add(U32.to_nat(p), U32.to_nat(cs)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, (p + cs : U32))), k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d)},
            Equal.trans(List<&2, Lrg.Vd>, Lw2.bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d), Con{Lrg.Vd{U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, (p + cs : U32))), k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d)}, Con{Lrg.Vd{Nat.add(U32.to_nat(p), U32.to_nat(cs)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, (p + cs : U32))), k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d)},
              Lw2.BV1(k, t, spec, size, look, cs, (p + cs : U32), d),
              Equal.cong(Nat, List<&2, Lrg.Vd>, x => Con{Lrg.Vd{x, U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, (p + cs : U32))), k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d)}, U32.to_nat((p + cs : U32)), Nat.add(U32.to_nat(p), U32.to_nat(cs)), e2)))
          : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), _, lvt(t, size, look, cs, (p + cs : U32))>;
          VRW(z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), lvt(t, size, look, cs, (p + cs : U32)), Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d), (p + cs : U32), k, U32.to_nat(cs),
            Lvb.HSX(cs, p, e2), Lvb.HIB(cs, p, e2), Lvb.HST(size, cs, p, hp, hc2, e2), Lvb.HSN(size, look, cs, p, hcl, hp, hc2, e2), Lvb.HR(size, look, cs, p, hcl, hlk),
            Lw0.HNV(size, look, cs, p, (p + cs : U32), hp, hc2, e2), Lvb.HEO(size, look, cs, p, hp, hc2, e2), ORZ(hd, U32.to_nat(cs), hc0), Lw0.HS2(size, look, cs, (p + cs : U32), Arr.C4.Nat.up(e32, 1n), hc3),
            e2, hc2, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL,
            (%e2 : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, _, U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), (p + cs : U32), Lw1.vvs(size, cs, (p + cs : U32)), Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d), lvt(t, size, look, cs, (p + cs : U32))>; rec(hc2)))))
    case False{}:
      +e2 = Lw2.NWK(cs, p, k, t, e32, h32e, hw)
      (%Equal.sym(Lcr2.Vq, vqp(False{}, lvt(t, size, look, cs, (p + cs : U32)), vqv(size, look, cs, p)), Lcr2.Vq{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p)}, {==}) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), Lw2.bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d), _>;
        Lcr2.RZ{Lrg.Vd{U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, False{}, k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d),
          Lw2.VFE(k, t, spec, size, look, cs, (p + cs : U32), d, Lw2.OKF(size, look, cs, (p + cs : U32), (k >> 3n : U32), hc2)),
          Equal.trans(Bool, U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), 0), U32.is_eq(0, 0), True{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), Rn.vw_n(size, look, cs, (p + cs : U32)), 0, Lw2.VZP(size, look, cs, (p + cs : U32), hc2)), Nt.ueqr(0)),
          VRZ(t, z, spec, size, look, cs, (p + cs : U32), d, e, lim, e32, h32e, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), hc2, Lw2.HWT(cs, p, k, t, e32, e2, hw)),
          U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32)), {==}})

# Exported: the views after run.bend's view at p (in the input) to the
# batch's end (hw: their starts do not wrap) as VR at head hd
def VRB(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +hd: Bool, +p: U32,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), Lw2.bvs(ks, spec, size, look, cs, (p + cs : U32), d), lvt(ks, size, look, cs, p)>:
  match ks:
    case Nil{}:
      Lcr2.RE{{==}, {==}}
    case Con{+k, +t}:
      (%Equal.sym(Lcr2.Vq, lvt(Con{k, t}, size, look, cs, p), vqp(U32.is_lt((p + cs : U32), size), lvt(t, size, look, cs, (p + cs : U32)), vqv(size, look, cs, p)), {==}) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), p, Lw1.vvs(size, cs, p), Lw2.bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d), _>;
        VRB1.c(U32.is_lt((p + cs : U32), size), k, t, z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, hd, p, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL, hp, {==}, hw,
          h => VRB(t, z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, False{}, (p + cs : U32), hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL, h, Lw2.HWT(cs, p, k, t, e32, Lw2.NWK(cs, p, k, t, e32, h32e, hw), hw))))

# A batch's first view
# --------------------
# The first view a chain meets (hd) sits after a view of its own (I, N,
# eof) = (p0, its length, its eof) with base p0 and stop 8 p0: Sx = 0.

# a word less itself is 0
def SUB0(+p: U32) -> {U32.to_nat((p - p : U32)) == 0n : Nat}:
  +P = U32.to_nat(p)
  Lw0.ACAN(P, U32.to_nat((p - p : U32)), 0n, Equal.trans(Nat, Nat.add(P, U32.to_nat((p - p : U32))), P, Nat.add(P, 0n),
    Equal.sym(Nat, P, Nat.add(P, U32.to_nat((p - p : U32))), Lvr.SUBN(p, p, Nt.le.nlt(P, P, Nt.le.refl(P)))), Equal.sym(Nat, Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P))))

# a view ends the input as itself does
def EOK0(b: Bool, +N: Nat) -> Lv.EOK(b, b, N, 0n, N):
  match b:
    case False{}:
      {==}
    case True{}:
      Lvb.EQR(N)

# not not
def NN(b: Bool) -> {b == Bool.not(Bool.not(b)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# hr with Sx = 0 from hr with Sx = cs
def HR0(b: Bool, +N: Nat, +C: Nat, +h: {Bool.or(b, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, C), 1024n)))) == True{} : Bool})
    -> {Bool.or(b, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, 0n), 1024n)))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      +hf = Equal.trans(Bool, Nat.is_lt(N, Nat.add(Nat.add(3n, C), 1024n)), Bool.not(Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, C), 1024n)))), False{}, NN(Nat.is_lt(N, Nat.add(Nat.add(3n, C), 1024n))), Equal.cong(Bool, Bool, x => Bool.not(x), Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, C), 1024n))), True{}, h))
      +eY = Equal.cong(Nat, Nat, v => 3n+v, Nat.add(C, 1024n), Nat.add(1024n, C), Arr.C4.Nat.add_comm(C, 1024n))
      +h3 = Nt.le.trans(1027n, Nat.add(1027n, C), N, Nt.le.addr(1027n, C), Nt.nlt.le(Nat.add(1027n, C), N, (%eY : {Nat.is_lt(N, _) == False{} : Bool}; hf)))
      Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(N, 1027n), False{}, Nt.le.nlt(1027n, N, h3))

# hS2 with Sx = 0
def HS0(+size: U32, +look: U32, +cs: U32, +p0: U32, +U: Nat,
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(0n, U32.to_nat(Rn.vw_n(size, look, cs, p0)))), 64n), U) == True{} : Bool}:
  +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p0))
  +C = U32.to_nat(cs)
  Nt.lelt(Nat.add(Rd.e8(N2), 64n), Nat.add(Rd.e8(Nat.add(C, N2)), 64n), U,
    Nt.add.le.l(Rd.e8(N2), Rd.e8(Nat.add(C, N2)), 64n, Nt.le.rwb(Rd.e8(N2), Rd.e8(Nat.add(N2, C)), Rd.e8(Nat.add(C, N2)), Equal.cong(Nat, Nat, x => Rd.e8(x), Nat.add(N2, C), Nat.add(C, N2), Arr.C4.Nat.add_comm(N2, C)), Lvf.E8L(N2, C))),
    Lw0.HS2(size, look, cs, p0, U, hc3))

# the views after the first start no later
def HWD(+cs: U32, +p: U32, +k: U32, +t: List<&2, U32>, +e32: Nat, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, t), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +M = Nat.mul(List.length(&2, U32, t), C)
  Nt.le.lt(Nat.add(P, M), Nat.add(P, Nat.add(C, M)), Arr.C4.Nat.up(e32, 1n), Nt.add.le(P, M, P, Nat.add(C, M), Nt.le.refl(P), Nt.le.rwb(M, Nat.add(M, C), Nat.add(C, M), Arr.C4.Nat.add_comm(M, C), Nt.le.addr(M, C))), hw)

# Exported: a batch's views from p0 (in the input) as VR at the head (hd
# True), after the view of p0 itself
def VRH(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +p0: U32,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hp0: {U32.is_lt(p0, size) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p0), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, True{}, U32.to_nat(p0), U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), p0, (p0 << 3n : U32), Lw2.bvs(ks, spec, size, look, cs, p0, d), lvh(ks, size, look, cs, p0)>:
  match ks:
    case Nil{}:
      Lcr2.RE{{==}, {==}}
    case Con{+k, +t}:
      (%Equal.sym(Lcr2.Vq, lvh(Con{k, t}, size, look, cs, p0), lvt(t, size, look, cs, p0), {==}) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, True{}, U32.to_nat(p0), U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), p0, (p0 << 3n : U32), Lw2.bvs(Con{k, t}, spec, size, look, cs, p0, d), _>;
        (%Equal.sym(List<&2, Lrg.Vd>, Lw2.bvs(Con{k, t}, spec, size, look, cs, p0, d), Con{Lrg.Vd{Nat.add(U32.to_nat(p0), 0n), U32.to_nat(Rn.vw_n(size, look, cs, p0)), Rn.vw_n(size, look, cs, p0), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p0)), k, p0, U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), Lw1.vvs(size, cs, p0), D.pick(U32.is_eq(Lw1.vvs(size, cs, p0), 4294967295), Lw1.vvs(size, cs, p0), (Lw1.vss(spec, size, cs, p0) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, (p0 + cs : U32), d)},
            Equal.trans(List<&2, Lrg.Vd>, Lw2.bvs(Con{k, t}, spec, size, look, cs, p0, d), Con{Lrg.Vd{U32.to_nat(p0), U32.to_nat(Rn.vw_n(size, look, cs, p0)), Rn.vw_n(size, look, cs, p0), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p0)), k, p0, U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), Lw1.vvs(size, cs, p0), D.pick(U32.is_eq(Lw1.vvs(size, cs, p0), 4294967295), Lw1.vvs(size, cs, p0), (Lw1.vss(spec, size, cs, p0) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, (p0 + cs : U32), d)}, Con{Lrg.Vd{Nat.add(U32.to_nat(p0), 0n), U32.to_nat(Rn.vw_n(size, look, cs, p0)), Rn.vw_n(size, look, cs, p0), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p0)), k, p0, U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), Lw1.vvs(size, cs, p0), D.pick(U32.is_eq(Lw1.vvs(size, cs, p0), 4294967295), Lw1.vvs(size, cs, p0), (Lw1.vss(spec, size, cs, p0) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, (p0 + cs : U32), d)},
              Lw2.BV1(k, t, spec, size, look, cs, p0, d),
              Equal.cong(Nat, List<&2, Lrg.Vd>, x => Con{Lrg.Vd{x, U32.to_nat(Rn.vw_n(size, look, cs, p0)), Rn.vw_n(size, look, cs, p0), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p0)), k, p0, U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), Lw1.vvs(size, cs, p0), D.pick(U32.is_eq(Lw1.vvs(size, cs, p0), 4294967295), Lw1.vvs(size, cs, p0), (Lw1.vss(spec, size, cs, p0) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, (p0 + cs : U32), d)}, U32.to_nat(p0), Nat.add(U32.to_nat(p0), 0n), Equal.sym(Nat, Nat.add(U32.to_nat(p0), 0n), U32.to_nat(p0), Arr.C4.Nat.add_zero(U32.to_nat(p0))))))
          : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, True{}, U32.to_nat(p0), U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), p0, (p0 << 3n : U32), _, lvt(t, size, look, cs, p0)>;
          VRW(z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, True{}, U32.to_nat(p0), U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), p0, (p0 << 3n : U32), lvt(t, size, look, cs, p0), Lw2.bvs(t, spec, size, look, cs, (p0 + cs : U32), d), p0, k, 0n,
            SUB0(p0), Nt.le.nlt(U32.to_nat(p0), U32.to_nat(p0), Nt.le.refl(U32.to_nat(p0))), {==}, {==}, HR0(U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.to_nat(cs), Lvb.HR(size, look, cs, p0, hcl, hlk)),
            Nt.le.nlt(U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.to_nat(Rn.vw_n(size, look, cs, p0)), Nt.le.refl(U32.to_nat(Rn.vw_n(size, look, cs, p0)))), EOK0(U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), U32.to_nat(Rn.vw_n(size, look, cs, p0))), {==}, HS0(size, look, cs, p0, Arr.C4.Nat.up(e32, 1n), hc3),
            Equal.sym(Nat, Nat.add(U32.to_nat(p0), 0n), U32.to_nat(p0), Arr.C4.Nat.add_zero(U32.to_nat(p0))), hp0, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL,
            (%Equal.sym(Nat, Nat.add(U32.to_nat(p0), 0n), U32.to_nat(p0), Arr.C4.Nat.add_zero(U32.to_nat(p0))) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, _, U32.to_nat(Rn.vw_n(size, look, cs, p0)), U32.is_eq(Rn.vw_n(size, look, cs, p0), Lw0.vlf(size, p0)), p0, Lw1.vvs(size, cs, p0), Lw2.bvs(t, spec, size, look, cs, (p0 + cs : U32), d), lvt(t, size, look, cs, p0)>;
              VRB(t, z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, False{}, p0, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL, hp0, HWD(cs, p0, k, t, e32, hw))))))
