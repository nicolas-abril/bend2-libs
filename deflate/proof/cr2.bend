# The model against SPEC.bend, compressed data (PROOF-PLAN.md, "SPEC.bend
# and the model", law conforms): the converse of cs6. Tokens the decoder
# accepts (tsw) that SPEC allows too (tsx: no length code 284 with extra
# bits 31), written with encts, are a `Codes` derivation of their output.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs4.bend as C4
import ./cs5.bend as C5
import ./cs6.bend as C6
import ./cr1.bend as R1
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# the fixed distance code: the model's 30 lengths read as SPEC's 32
def fix.dvr() -> {C4.dv(30n, St.fixdst(), Hl.mt(Sp.FIXED_DL()), 0n) == True{} : Bool}:
  {==}

# Outputs
# -------

def onto2(a: List<&2, U32>, +h: List<&2, U32>, +g: List<&2, U32>) -> {St.onto(St.onto(a, h), g) == St.onto(h, List.append(&2, U32, a, g)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      onto2(t, Con{x, h}, g)

def app.nil(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, t, []), t, app.nil(t))

def onto.inv(+a: List<&2, U32>) -> {St.onto(St.onto(a, []), []) == a : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(St.onto(a, []), []), List.append(&2, U32, a, []), a, onto2(a, [], []), app.nil(a))

# an output is its history
def onto.inj(+a: List<&2, U32>, +b: List<&2, U32>, +h: {St.onto(a, []) == St.onto(b, []) : List<&2, U32>}) -> {a == b : List<&2, U32>}:
  Equal.trans(List<&2, U32>, a, St.onto(St.onto(a, []), []), b, Equal.sym(List<&2, U32>, St.onto(St.onto(a, []), []), a, onto.inv(a)),
    Equal.trans(List<&2, U32>, St.onto(St.onto(a, []), []), St.onto(St.onto(b, []), []), b, Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(z, []), St.onto(a, []), St.onto(b, []), h), onto.inv(b)))

# Length codes
# ------------

def uadd(+a: U32, +b: U32, +ha: {Nat.is_lt(U32.to_nat(a), 512n) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 512n) == True{} : Bool}) -> {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Arr.BP.U.add(a, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(10n), Arr.C4.Nat.up(32n, 1n), Nt.addlt(U32.to_nat(a), U32.to_nat(b), 512n, Nt.lt.succ(U32.to_nat(a), 512n, ha), hb), Nt.p2up(10n, 32n, {==})))

# SPEC's code for the model's length code lc < 29 is 257 + lc
def c.nat(+lc: U32, +h29: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {U32.to_nat((lc + 257 : U32)) == Nat.add(257n, U32.to_nat(lc)) : Nat}:
  Equal.trans(Nat, U32.to_nat((lc + 257 : U32)), Nat.add(U32.to_nat(lc), 257n), Nat.add(257n, U32.to_nat(lc)), uadd(lc, 257, Arr.BP.lt.trans(U32.to_nat(lc), 29n, 512n, h29, {==}), {==}), Nt.add.comm(U32.to_nat(lc), 257n))

def c.back(+lc: U32, +h29: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {((lc + 257 : U32) - 257 : U32) == lc : U32}:
  +c = (lc + 257 : U32)
  +x = U32.to_nat(lc)
  +e1 = c.nat(lc, h29)
  +lo = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), 257n), Nat.is_lt(Nat.add(257n, x), 257n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 257n), U32.to_nat(c), Nat.add(257n, x), e1),
    Equal.trans(Bool, Nat.is_lt(Nat.add(257n, x), 257n), Nat.is_lt(x, 0n), False{}, {==}, Arr.V.Lt.no0(x)))
  +es = Equal.trans(Nat, U32.to_nat((c - 257 : U32)), Nat.sub(U32.to_nat(c), 257n), x, Arr.BP.U.sub(c, 257, lo),
    Equal.trans(Nat, Nat.sub(U32.to_nat(c), 257n), Nat.sub(Nat.add(257n, x), 257n), x, Equal.cong(Nat, Nat, z => Nat.sub(z, 257n), U32.to_nat(c), Nat.add(257n, x), e1),
      Equal.trans(Nat, Nat.sub(Nat.add(257n, x), 257n), Nat.sub(x, 0n), x, {==}, C5.sub0(x))))
  Nt.uinj((c - 257 : U32), lc, es)

def c.eq(+lc: U32, +h29: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {U32.is_eq((lc + 257 : U32), 284) == U32.is_eq(lc, 27) : Bool}:
  +c = (lc + 257 : U32)
  +x = U32.to_nat(lc)
  Equal.trans(Bool, U32.is_eq(c, 284), Nat.is_eq(U32.to_nat(c), 284n), U32.is_eq(lc, 27), C2.ueqn(c, 284),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(c), 284n), Nat.is_eq(Nat.add(257n, x), 284n), U32.is_eq(lc, 27), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 284n), U32.to_nat(c), Nat.add(257n, x), c.nat(lc, h29)),
      Equal.trans(Bool, Nat.is_eq(Nat.add(257n, x), 284n), Nat.is_eq(x, 27n), U32.is_eq(lc, 27), {==}, Equal.sym(Bool, U32.is_eq(lc, 27), Nat.is_eq(x, 27n), C2.ueqn(lc, 27)))))

# a model length code that is tkx is a SPEC length code
def c.ok(+lc: U32, +lx: U32, +h29: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hx: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}) -> {Sp.len_code_ok((lc + 257 : U32), lx) == True{} : Bool}:
  +c = (lc + 257 : U32)
  +x = U32.to_nat(lc)
  +e1 = c.nat(lc, h29)
  +l1 = R1.u.le.r(257, c, Equal.trans(Bool, Nat.is_le(257n, U32.to_nat(c)), Nat.is_le(257n, Nat.add(257n, x)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(257n, z), U32.to_nat(c), Nat.add(257n, x), e1),
    Equal.trans(Bool, Nat.is_le(257n, Nat.add(257n, x)), Bool.not(Nat.is_lt(x, 0n)), True{}, Arr.V.Le.lt(0n, x), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)))))
  +l2 = R1.u.le.r(c, 285, Equal.trans(Bool, Nat.is_le(U32.to_nat(c), 285n), Nat.is_le(Nat.add(257n, x), 285n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 285n), U32.to_nat(c), Nat.add(257n, x), e1),
    Equal.trans(Bool, Nat.is_le(Nat.add(257n, x), 285n), Bool.not(Nat.is_lt(28n, x)), True{}, Arr.V.Le.lt(x, 28n), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(28n, x), False{}, Nt.le.flip(x, 28n, h29)))))
  +l3 = Equal.trans(Bool, Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(lx, 31))), Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))), True{},
    Equal.cong(Bool, Bool, b => Bool.not(Bool.and(b, U32.is_eq(lx, 31))), U32.is_eq(c, 284), U32.is_eq(lc, 27), c.eq(lc, h29)), hx)
  Arr.BP.and.mk(Bool.and(U32.is_le(257, c), U32.is_le(c, 285)), Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(lx, 31))), Arr.BP.and.mk(U32.is_le(257, c), U32.is_le(c, 285), l1, l2), l3)

# Copies
# ------

# The facts of a copy token TC{lc, lx, dc, dx} the decoder accepts on the
# history of out, read as SPEC's code c = 257 + lc
def RF(+lc: U32, +lx: U32, +dc: U32, +dx: U32, +out: List<&2, U32>) -> Data:
  +c = (lc + 257 : U32)
  +lN = U32.to_nat(Sp.length(c, lx))
  +dN = U32.to_nat(Sp.distance(dc, dx))
  Sigma<&2, &2, {Sp.len_code_ok(c, lx) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_le(dN, List.length(&2, U32, out)) == True{} : Bool}, _ => Sigma<&2, &2, {St.onto(Sp.copy(lN, out, dN), []) == St.rep(St.tlen(lc, lx), St.tdist(dc, dx), St.onto(out, [])) : List<&2, U32>}, _ => Sigma<&2, &2, {Sp.len_extra(c) == U32.to_nat(D.len_extra(lc)) : Nat}, _ => {Sp.dist_extra(dc) == U32.to_nat(D.dist_extra(dc)) : Nat}>>>>

def rf(+L1: List<&2, Nat>, +L2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +out: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hk: {Hb.tkC(L1, L2, lc, lx, dc, dx, St.onto(out, [])) == True{} : Bool}, +hx: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}) -> RF(lc, lx, dc, dx, out):
  +c = (lc + 257 : U32)
  +H = St.onto(out, [])
  +XL = U32.to_nat(D.len_extra(lc))
  +XD = U32.to_nat(D.dist_extra(dc))
  +q7 = Bool.not(Nat.is_lt(Pk.lenn(H), St.tdist(dc, dx)))
  +q6 = Bool.and(Hb.live(L2, U32.to_nat(dc)), q7)
  +q5 = Bool.and(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6)
  +q4 = Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(XD)), q5)
  +q3 = Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(XL)), q4)
  +q2 = Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), q3)
  +h29 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(lc), 29n), q2, hk)
  +r2 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), q2, hk)
  +hd30 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(dc), 30n), q3, r2)
  +r3 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), q3, r2)
  +hlx = Arr.BP.and.l(Nat.is_lt(U32.to_nat(lx), S.p2(XL)), q4, r3)
  +r4 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(lx), S.p2(XL)), q4, r3)
  +hdx = Arr.BP.and.l(Nat.is_lt(U32.to_nat(dx), S.p2(XD)), q5, r4)
  +r5 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(dx), S.p2(XD)), q5, r4)
  +r6 = Arr.BP.and.r(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6, r5)
  +h7 = Arr.BP.and.r(Hb.live(L2, U32.to_nat(dc)), q7, r6)
  +hc = c.ok(lc, lx, h29, hx)
  +eb = c.back(lc, h29)
  +exl = Equal.trans(Nat, Sp.len_extra(c), U32.to_nat(D.len_extra((c - 257 : U32))), XL, C4.lx.eq(c, lx, hc), Equal.cong(U32, Nat, z => U32.to_nat(D.len_extra(z)), (c - 257 : U32), lc, eb))
  +exd = C4.dx.eq(dc, hd30)
  +he = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lx), S.p2(Sp.len_extra(c))), Nat.is_lt(U32.to_nat(lx), S.p2(XL)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(lx), S.p2(z)), Sp.len_extra(c), XL, exl), hlx)
  +hf = Equal.trans(Bool, Nat.is_lt(U32.to_nat(dx), S.p2(Sp.dist_extra(dc))), Nat.is_lt(U32.to_nat(dx), S.p2(XD)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(dx), S.p2(z)), Sp.dist_extra(dc), XD, exd), hdx)
  +lN = U32.to_nat(Sp.length(c, lx))
  +dN = U32.to_nat(Sp.distance(dc, dx))
  +eL = Equal.trans(Nat, lN, St.tlen((c - 257 : U32), lx), St.tlen(lc, lx), C4.len.eq(c, lx, hc, he), Equal.cong(U32, Nat, z => St.tlen(z, lx), (c - 257 : U32), lc, eb))
  +eD = C4.dist.eq(dc, dx, P, eP, hd30, hf)
  +LO = List.length(&2, U32, out)
  +eLO = Equal.trans(Nat, Pk.lenn(H), Nat.add(LO, 0n), LO, C5.onto.len(out, []), Arr.C4.Nat.add_zero(LO))
  +hlf = Equal.trans(Bool, Nat.is_lt(LO, dN), Nat.is_lt(Pk.lenn(H), St.tdist(dc, dx)), False{},
    Equal.trans(Bool, Nat.is_lt(LO, dN), Nat.is_lt(Pk.lenn(H), dN), Nat.is_lt(Pk.lenn(H), St.tdist(dc, dx)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, dN), LO, Pk.lenn(H), Equal.sym(Nat, Pk.lenn(H), LO, eLO)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.lenn(H), z), dN, St.tdist(dc, dx), eD)),
    Hl.not.t(Nat.is_lt(Pk.lenn(H), St.tdist(dc, dx)), h7))
  +hr = Equal.trans(Bool, Nat.is_le(dN, LO), Bool.not(Nat.is_lt(LO, dN)), True{}, Arr.V.Le.lt(dN, LO), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(LO, dN), False{}, hlf))
  +eR = Equal.trans(List<&2, U32>, St.onto(Sp.copy(lN, out, dN), []), St.rep(lN, dN, H), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), H), C5.copy.eq(lN, out, dN, Nt.nlt.le(dN, LO, hlf)),
    Equal.trans(List<&2, U32>, St.rep(lN, dN, H), St.rep(St.tlen(lc, lx), dN, H), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), H),
      Equal.cong(Nat, List<&2, U32>, z => St.rep(z, dN, H), lN, St.tlen(lc, lx), eL),
      Equal.cong(Nat, List<&2, U32>, z => St.rep(St.tlen(lc, lx), z, H), dN, St.tdist(dc, dx), eD)))
  (hc, (hr, (eR, (exl, exd))))

# Codes
# -----

def stop.mk(+ll: List<&2, U32>, +dl: List<&2, U32>, +L1: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool},
    +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +hw: {Hb.live(L1, 256n) == True{} : Bool}, +hs: {St.onto(out2, []) == St.onto(out, []) : List<&2, U32>}) -> Sp.Codes<ll, dl, out, S.app(S.hbits(L1, 256n), rest), out2, rest>:
  +hl = Equal.trans(Bool, Hb.live(Hl.mt(ll), 256n), Hb.live(L1, 256n), True{}, Equal.cong(List<&2, Nat>, Bool, z => Hb.live(z, 256n), Hl.mt(ll), L1, hL1), hw)
  +hb = Equal.cong(List<&2, Nat>, List<&2, Bool>, z => S.app(S.hbits(z, 256n), rest), L1, Hl.mt(ll), Equal.sym(List<&2, Nat>, Hl.mt(ll), L1, hL1))
  Sp.Stop{R1.sym.mk(ll, P, eP, hv1, hn1, 256, hl, S.app(S.hbits(L1, 256n), rest), rest, hb), onto.inj(out, out2, Equal.sym(List<&2, U32>, St.onto(out2, []), St.onto(out, []), hs))}

def ref.hw(+L1: List<&2, Nat>, +L2: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +q: List<&2, St.Tk>, +out: List<&2, U32>, +r: RF(lc, lx, dc, dx, out),
    +hq: {Hb.tsw(q, L1, L2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), St.onto(out, []))) == True{} : Bool}) -> {Hb.tsw(q, L1, L2, St.onto(Sp.copy(U32.to_nat(Sp.length((lc + 257 : U32), lx)), out, U32.to_nat(Sp.distance(dc, dx))), [])) == True{} : Bool}:
  match r:
    case (+hc, r1):
      match r1:
        case (+hr, r2):
          match r2:
            case (+eR, r3):
              +O = St.onto(Sp.copy(U32.to_nat(Sp.length((lc + 257 : U32), lx)), out, U32.to_nat(Sp.distance(dc, dx))), [])
              +RP = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), St.onto(out, []))
              Equal.trans(Bool, Hb.tsw(q, L1, L2, O), Hb.tsw(q, L1, L2, RP), True{}, Equal.cong(List<&2, U32>, Bool, z => Hb.tsw(q, L1, L2, z), O, RP, eR), hq)

def ref.hs(+lc: U32, +lx: U32, +dc: U32, +dx: U32, +q: List<&2, St.Tk>, +out: List<&2, U32>, +out2: List<&2, U32>, +r: RF(lc, lx, dc, dx, out),
    +hs: {St.onto(out2, []) == St.tsem(q, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), St.onto(out, []))) : List<&2, U32>}) -> {St.onto(out2, []) == St.tsem(q, St.onto(Sp.copy(U32.to_nat(Sp.length((lc + 257 : U32), lx)), out, U32.to_nat(Sp.distance(dc, dx))), [])) : List<&2, U32>}:
  match r:
    case (+hc, r1):
      match r1:
        case (+hr, r2):
          match r2:
            case (+eR, r3):
              +O = St.onto(Sp.copy(U32.to_nat(Sp.length((lc + 257 : U32), lx)), out, U32.to_nat(Sp.distance(dc, dx))), [])
              +RP = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), St.onto(out, []))
              Equal.trans(List<&2, U32>, St.onto(out2, []), St.tsem(q, RP), St.tsem(q, O), hs, Equal.cong(List<&2, U32>, List<&2, U32>, z => St.tsem(q, z), RP, O, Equal.sym(List<&2, U32>, O, RP, eR)))

def ref.go(+ll: List<&2, U32>, +dl: List<&2, U32>, +L1: List<&2, Nat>, +L2: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +hL2: {C4.dv(30n, L2, Hl.mt(dl), 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool}, +hv2: {S.hvalid(Hl.mt(dl), P) == True{} : Bool}, +hn2: {Nat.is_lt(512n, S.lenl(Hl.mt(dl))) == False{} : Bool},
    +lc: U32, +lx: U32, +dc: U32, +dx: U32, +q: List<&2, St.Tk>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hk: {Hb.tkC(L1, L2, lc, lx, dc, dx, St.onto(out, [])) == True{} : Bool}, +hx: {St.tkx(St.TC{lc, lx, dc, dx}) == True{} : Bool}, +r: RF(lc, lx, dc, dx, out),
    +k: Sp.Codes<ll, dl, Sp.copy(U32.to_nat(Sp.length((lc + 257 : U32), lx)), out, U32.to_nat(Sp.distance(dc, dx))), S.app(St.encts(L1, L2, q), rest), out2, rest>)
    -> Sp.Codes<ll, dl, out, S.app(St.encts(L1, L2, Con{St.TC{lc, lx, dc, dx}, q}), rest), out2, rest>:
  match r:
    case (+hc, r1):
      match r1:
        case (+hr, r2):
          match r2:
            case (+eR, r3):
              match r3:
                case (+exl, +exd):
                  +c = (lc + 257 : U32)
                  +H = St.onto(out, [])
                  +XL = U32.to_nat(D.len_extra(lc))
                  +XD = U32.to_nat(D.dist_extra(dc))
                  +q7 = Bool.not(Nat.is_lt(Pk.lenn(H), St.tdist(dc, dx)))
                  +q6 = Bool.and(Hb.live(L2, U32.to_nat(dc)), q7)
                  +q5 = Bool.and(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6)
                  +q4 = Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(XD)), q5)
                  +q3 = Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(XL)), q4)
                  +q2 = Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), q3)
                  +h29 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(lc), 29n), q2, hk)
                  +r2b = Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), q2, hk)
                  +hd30 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(dc), 30n), q3, r2b)
                  +r3b = Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), q3, r2b)
                  +hlx = Arr.BP.and.l(Nat.is_lt(U32.to_nat(lx), S.p2(XL)), q4, r3b)
                  +r4 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(lx), S.p2(XL)), q4, r3b)
                  +hdx = Arr.BP.and.l(Nat.is_lt(U32.to_nat(dx), S.p2(XD)), q5, r4)
                  +r5 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(dx), S.p2(XD)), q5, r4)
                  +hl1 = Arr.BP.and.l(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6, r5)
                  +r6 = Arr.BP.and.r(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6, r5)
                  +hl2 = Arr.BP.and.l(Hb.live(L2, U32.to_nat(dc)), q7, r6)
                  +e1 = c.nat(lc, h29)
                  +A = S.hbits(L1, Nat.add(257n, U32.to_nat(lc)))
                  +Bx = S.bitsn(XL, lx)
                  +Cd = S.hbits(L2, U32.to_nat(dc))
                  +Dx = S.bitsn(XD, dx)
                  +E = St.encts(L1, L2, q)
                  +b4 = S.app(E, rest)
                  +b3 = S.app(Dx, b4)
                  +b2 = S.app(Cd, b3)
                  +b1 = S.app(Bx, b2)
                  +BT = S.app(St.encts(L1, L2, Con{St.TC{lc, lx, dc, dx}, q}), rest)
                  +eb0 = Equal.trans(List<&2, Bool>, BT, S.app(S.app(S.app(A, S.app(Bx, S.app(Cd, Dx))), E), rest), S.app(A, b1),
                    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, rest), St.encts(L1, L2, Con{St.TC{lc, lx, dc, dx}, q}), S.app(S.app(A, S.app(Bx, S.app(Cd, Dx))), E), C6.encts.tc(L1, L2, lc, lx, dc, dx, q)),
                    Equal.sym(List<&2, Bool>, S.app(A, b1), S.app(S.app(S.app(A, S.app(Bx, S.app(Cd, Dx))), E), rest), C6.asc5(A, Bx, Cd, Dx, E, rest)))
                  +eA = Equal.trans(List<&2, Bool>, A, S.hbits(Hl.mt(ll), Nat.add(257n, U32.to_nat(lc))), S.hbits(Hl.mt(ll), U32.to_nat(c)),
                    Equal.cong(List<&2, Nat>, List<&2, Bool>, z => S.hbits(z, Nat.add(257n, U32.to_nat(lc))), L1, Hl.mt(ll), Equal.sym(List<&2, Nat>, Hl.mt(ll), L1, hL1)),
                    Equal.cong(Nat, List<&2, Bool>, z => S.hbits(Hl.mt(ll), z), Nat.add(257n, U32.to_nat(lc)), U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Nat.add(257n, U32.to_nat(lc)), e1)))
                  +hbA = Equal.trans(List<&2, Bool>, BT, S.app(A, b1), S.app(S.hbits(Hl.mt(ll), U32.to_nat(c)), b1), eb0, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, b1), A, S.hbits(Hl.mt(ll), U32.to_nat(c)), eA))
                  +hlA = Equal.trans(Bool, Hb.live(Hl.mt(ll), U32.to_nat(c)), Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), True{},
                    Equal.trans(Bool, Hb.live(Hl.mt(ll), U32.to_nat(c)), Hb.live(L1, U32.to_nat(c)), Hb.live(L1, Nat.add(257n, U32.to_nat(lc))),
                      Equal.cong(List<&2, Nat>, Bool, z => Hb.live(z, U32.to_nat(c)), Hl.mt(ll), L1, hL1),
                      Equal.cong(Nat, Bool, z => Hb.live(L1, z), U32.to_nat(c), Nat.add(257n, U32.to_nat(lc)), e1)), hl1)
                  +hbX = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.bitsn(z, lx), b2), XL, Sp.len_extra(c), Equal.sym(Nat, Sp.len_extra(c), XL, exl))
                  +h32l = Nt.lt.rw(Sp.len_extra(c), XL, 32n, exl, Arr.BP.lt.trans(XL, 6n, 32n, C4.LEb(lc, h29), {==}))
                  +hel = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lx), S.p2(Sp.len_extra(c))), Nat.is_lt(U32.to_nat(lx), S.p2(XL)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(lx), S.p2(z)), Sp.len_extra(c), XL, exl), hlx)
                  +hbC = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, b3), Cd, S.hbits(Hl.mt(dl), U32.to_nat(dc)), C4.dv.hb(L2, Hl.mt(dl), hL2, U32.to_nat(dc), hd30))
                  +hlC = C4.dv.live(L2, Hl.mt(dl), hL2, U32.to_nat(dc), hd30, hl2)
                  +hbD = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.bitsn(z, dx), b4), XD, Sp.dist_extra(dc), Equal.sym(Nat, Sp.dist_extra(dc), XD, exd))
                  +h32d = Nt.lt.rw(Sp.dist_extra(dc), XD, 32n, exd, Arr.BP.lt.trans(XD, 14n, 32n, C4.DEb(dc, hd30), {==}))
                  +hed = Equal.trans(Bool, Nat.is_lt(U32.to_nat(dx), S.p2(Sp.dist_extra(dc))), Nat.is_lt(U32.to_nat(dx), S.p2(XD)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(dx), S.p2(z)), Sp.dist_extra(dc), XD, exd), hdx)
                  +hdu = Equal.trans(Bool, U32.is_lt(dc, 30), Nat.is_lt(U32.to_nat(dc), 30n), True{}, Arr.AR.u32.lt(dc, 30), hd30)
                  Sp.Ref{c, b1, R1.sym.mk(ll, P, eP, hv1, hn1, c, hlA, BT, b1, hbA),
                    lx, b2, R1.bits.mk(Sp.len_extra(c), lx, b1, b2, h32l, hel, hbX), hc,
                    dc, b3, R1.sym.mk(dl, P, eP, hv2, hn2, dc, hlC, b2, b3, hbC), hdu,
                    dx, b4, R1.bits.mk(Sp.dist_extra(dc), dx, b3, b4, h32d, hed, hbD), hr, k}

# Tokens the decoder accepts, that are tkx, are a Codes derivation; dl's
# view of the first 30 distance codes is L2's (fix.dvr for the fixed code)
def codes.mk(+ll: List<&2, U32>, +dl: List<&2, U32>, +L1: List<&2, Nat>, +L2: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +hL2: {C4.dv(30n, L2, Hl.mt(dl), 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool}, +hv2: {S.hvalid(Hl.mt(dl), P) == True{} : Bool}, +hn2: {Nat.is_lt(512n, S.lenl(Hl.mt(dl))) == False{} : Bool},
    ts: List<&2, St.Tk>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +hw: {Hb.tsw(ts, L1, L2, St.onto(out, [])) == True{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool}, +hs: {St.onto(out2, []) == St.tsem(ts, St.onto(out, [])) : List<&2, U32>})
    -> Sp.Codes<ll, dl, out, S.app(St.encts(L1, L2, ts), rest), out2, rest>:
  match ts:
    case Nil{}:
      stop.mk(ll, dl, L1, hL1, P, eP, hv1, hn1, out, out2, rest, hw, hs)
    case Con{+t, +q}:
      match t:
        case St.TL{+x}:
          +H = St.onto(out, [])
          +k1 = Hb.tkL(L1, x)
          +hk = Arr.BP.and.l(k1, Hb.tsw(q, L1, L2, Con{x, H}), hw)
          +hq = Arr.BP.and.r(k1, Hb.tsw(q, L1, L2, Con{x, H}), hw)
          +hk2 = Arr.BP.and.r(U32.is_eq(U32.shrn(x, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(x), 256n), Hb.live(L1, U32.to_nat(x))), hk)
          +h256 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(x), 256n), Hb.live(L1, U32.to_nat(x)), hk2)
          +hlv = Arr.BP.and.r(Nat.is_lt(U32.to_nat(x), 256n), Hb.live(L1, U32.to_nat(x)), hk2)
          +hl = Equal.trans(Bool, Hb.live(Hl.mt(ll), U32.to_nat(x)), Hb.live(L1, U32.to_nat(x)), True{}, Equal.cong(List<&2, Nat>, Bool, z => Hb.live(z, U32.to_nat(x)), Hl.mt(ll), L1, hL1), hlv)
          +A = S.hbits(L1, U32.to_nat(x))
          +E = St.encts(L1, L2, q)
          +b1 = S.app(E, rest)
          +hb = Equal.trans(List<&2, Bool>, S.app(S.app(A, E), rest), S.app(A, b1), S.app(S.hbits(Hl.mt(ll), U32.to_nat(x)), b1), RB.app.assoc(A, E, rest),
            Equal.cong(List<&2, Nat>, List<&2, Bool>, z => S.app(S.hbits(z, U32.to_nat(x)), b1), L1, Hl.mt(ll), Equal.sym(List<&2, Nat>, Hl.mt(ll), L1, hL1)))
          +o1 = List.append(&2, U32, out, [x])
          +eH = C5.onto.app(out, [x], [])
          +hw1 = Equal.trans(Bool, Hb.tsw(q, L1, L2, St.onto(o1, [])), Hb.tsw(q, L1, L2, Con{x, H}), True{}, Equal.cong(List<&2, U32>, Bool, z => Hb.tsw(q, L1, L2, z), St.onto(o1, []), Con{x, H}, eH), hq)
          +hs1 = Equal.trans(List<&2, U32>, St.onto(out2, []), St.tsem(q, Con{x, H}), St.tsem(q, St.onto(o1, [])), hs, Equal.cong(List<&2, U32>, List<&2, U32>, z => St.tsem(q, z), Con{x, H}, St.onto(o1, []), Equal.sym(List<&2, U32>, St.onto(o1, []), Con{x, H}, eH)))
          +hx1 = Arr.BP.and.r(True{}, St.tsx(q), hx)
          +hxl = Equal.trans(Bool, U32.is_lt(x, 256), Nat.is_lt(U32.to_nat(x), 256n), True{}, Arr.AR.u32.lt(x, 256), h256)
          Sp.Lit{x, b1, R1.sym.mk(ll, P, eP, hv1, hn1, x, hl, S.app(S.app(A, E), rest), b1, hb), hxl,
            codes.mk(ll, dl, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, q, o1, out2, rest, hw1, hx1, hs1)}
        case St.TC{+lc, +lx, +dc, +dx}:
          +H = St.onto(out, [])
          +c = (lc + 257 : U32)
          +K = Hb.tkC(L1, L2, lc, lx, dc, dx, H)
          +RP = St.rep(St.tlen(lc, lx), St.tdist(dc, dx), H)
          +w0 = Equal.trans(Bool, Bool.and(K, Hb.tsw(q, L1, L2, RP)), Hb.tsw(Con{St.TC{lc, lx, dc, dx}, q}, L1, L2, H), True{}, Equal.sym(Bool, Hb.tsw(Con{St.TC{lc, lx, dc, dx}, q}, L1, L2, H), Bool.and(K, Hb.tsw(q, L1, L2, RP)), C6.tsw.tc(L1, L2, lc, lx, dc, dx, q, H)), hw)
          +hk = Arr.BP.and.l(K, Hb.tsw(q, L1, L2, RP), w0)
          +hq = Arr.BP.and.r(K, Hb.tsw(q, L1, L2, RP), w0)
          +hx0 = Arr.BP.and.l(St.tkx(St.TC{lc, lx, dc, dx}), St.tsx(q), hx)
          +hx1 = Arr.BP.and.r(St.tkx(St.TC{lc, lx, dc, dx}), St.tsx(q), hx)
          ref.go(ll, dl, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, lc, lx, dc, dx, q, out, out2, rest, hk, hx0, rf(L1, L2, lc, lx, dc, dx, out, P, eP, hk, hx0),
            codes.mk(ll, dl, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, q, Sp.copy(U32.to_nat(Sp.length(c, lx)), out, U32.to_nat(Sp.distance(dc, dx))), out2, rest,
              ref.hw(L1, L2, lc, lx, dc, dx, q, out, rf(L1, L2, lc, lx, dc, dx, out, P, eP, hk, hx0), hq), hx1,
              ref.hs(lc, lx, dc, dx, q, out, out2, rf(L1, L2, lc, lx, dc, dx, out, P, eP, hk, hx0), Equal.trans(List<&2, U32>, St.onto(out2, []), St.tsem(Con{St.TC{lc, lx, dc, dx}, q}, H), St.tsem(q, RP), hs, C6.tsem.tc(lc, lx, dc, dx, q, H)))))
