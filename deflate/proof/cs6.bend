# SPEC.bend against the proof's model, compressed data (PROOF-PLAN.md,
# "SPEC.bend and the model"): a `Codes` derivation under SPEC's codes ll
# and dl is the model's tokens ts under L1 (ll's values) and L2 (a code
# reading the first 30 distance codes as dl does): its bits are encts of
# ts, ts is well formed against the history (the output so far, reversed),
# and the output after it is ts's bytes on that history.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as Hi
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs4.bend as C4
import ./cs5.bend as C5
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tables.bend as Tb
import ../../proof-kit/packed.bend as Pk

def CT(+L1: List<&2, Nat>, +L2: List<&2, Nat>, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>) -> Data:
  Sigma<&2, &2, List<&2, St.Tk>, ts => Sigma<&2, &2, {bits == S.app(St.encts(L1, L2, ts), rest) : List<&2, Bool>}, _ => Sigma<&2, &2, {Hb.tsw(ts, L1, L2, St.onto(out, [])) == True{} : Bool}, _ => Sigma<&2, &2, {St.onto(out2, []) == St.tsem(ts, St.onto(out, [])) : List<&2, U32>}, _ => {St.tsx(ts) == True{} : Bool}>>>>

# Small facts
# -----------

def hk0(+k: Nat, +n: Nat, +h: {Nat.is_lt(n, S.p2(k)) == True{} : Bool}) -> {C2.halfk(k, n) == 0n : Nat}:
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+(+m):
          Nt.nolt0({C2.halfk(0n, 1n+m) == 0n : Nat}, m, h)
    case 1n+(+p):
      Equal.trans(Nat, Hi.half(C2.halfk(p, n)), C2.halfk(p, Hi.half(n)), 0n, Equal.sym(Nat, C2.halfk(p, Hi.half(n)), Hi.half(C2.halfk(p, n)), C2.hk.comm(p, n)),
        hk0(p, Hi.half(n), Hi.half.lt(n, S.p2(p), h)))

# a byte with a code is a literal token
def byte.tkL(+L1: List<&2, Nat>, +x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}, +hl: {Hb.live(L1, U32.to_nat(x)) == True{} : Bool}) -> {Hb.tkL(L1, x) == True{} : Bool}:
  +hlt = Nt.u.lt(x, 256, hx)
  +e0 = Equal.trans(Nat, U32.to_nat(U32.shrn(x, 8n)), C2.halfk(8n, U32.to_nat(x)), 0n, C2.shrn.nat(x, 8n), hk0(8n, U32.to_nat(x), hlt))
  +e8 = Equal.trans(Bool, U32.is_eq(U32.shrn(x, 8n), 0), Nat.is_eq(U32.to_nat(U32.shrn(x, 8n)), U32.to_nat(0)), True{}, C2.ueqn(U32.shrn(x, 8n), 0),
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U32.to_nat(U32.shrn(x, 8n)), 0n, e0))
  Arr.BP.and.mk(U32.is_eq(U32.shrn(x, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(x), 256n), Hb.live(L1, U32.to_nat(x))), e8, Arr.BP.and.mk(Nat.is_lt(U32.to_nat(x), 256n), Hb.live(L1, U32.to_nat(x)), hlt, hl))

def asc5(+A: List<&2, Bool>, +B: List<&2, Bool>, +C: List<&2, Bool>, +Dd: List<&2, Bool>, +E: List<&2, Bool>, +R: List<&2, Bool>) -> {S.app(A, S.app(B, S.app(C, S.app(Dd, S.app(E, R))))) == S.app(S.app(S.app(A, S.app(B, S.app(C, Dd))), E), R) : List<&2, Bool>}:
  +Y = S.app(E, R)
  +Q = S.app(B, S.app(C, Dd))
  +X = S.app(A, Q)
  +LHS = S.app(A, S.app(B, S.app(C, S.app(Dd, Y))))
  Equal.sym(List<&2, Bool>, S.app(S.app(X, E), R), LHS,
    Equal.trans(List<&2, Bool>, S.app(S.app(X, E), R), S.app(X, Y), LHS, RB.app.assoc(X, E, R),
      Equal.trans(List<&2, Bool>, S.app(X, Y), S.app(A, S.app(Q, Y)), LHS, RB.app.assoc(A, Q, Y),
        Equal.trans(List<&2, Bool>, S.app(A, S.app(Q, Y)), S.app(A, S.app(B, S.app(S.app(C, Dd), Y))), LHS,
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(A, z), S.app(Q, Y), S.app(B, S.app(S.app(C, Dd), Y)), RB.app.assoc(B, S.app(C, Dd), Y)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(A, S.app(B, z)), S.app(S.app(C, Dd), Y), S.app(C, S.app(Dd, Y)), RB.app.assoc(C, Dd, Y))))))

# Symbols under L1
# ----------------

def sym1(+ll: List<&2, U32>, +L1: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool}, +bits: List<&2, Bool>, +s: U32, +rest: List<&2, Bool>, +y: Sp.Sym<ll, bits, s, rest>) -> {bits == S.app(S.hbits(L1, U32.to_nat(s)), rest) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, bits, S.app(S.hbits(Hl.mt(ll), U32.to_nat(s)), rest), S.app(S.hbits(L1, U32.to_nat(s)), rest), C4.sym.eq(ll, P, eP, hv1, hn1, bits, s, rest, y),
    Equal.cong(List<&2, Nat>, List<&2, Bool>, l => S.app(S.hbits(l, U32.to_nat(s)), rest), Hl.mt(ll), L1, hL1))

def live1(+ll: List<&2, U32>, +L1: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +bits: List<&2, Bool>, +s: U32, +rest: List<&2, Bool>, +y: Sp.Sym<ll, bits, s, rest>) -> {Hb.live(L1, U32.to_nat(s)) == True{} : Bool}:
  Equal.trans(Bool, Hb.live(L1, U32.to_nat(s)), Hb.live(Hl.mt(ll), U32.to_nat(s)), True{}, Equal.cong(List<&2, Nat>, Bool, l => Hb.live(l, U32.to_nat(s)), L1, Hl.mt(ll), Equal.sym(List<&2, Nat>, Hl.mt(ll), L1, hL1)), C4.sym.live(ll, bits, s, rest, y))

# The three cases
# ---------------

def stop.ct(+ll: List<&2, U32>, +dl: List<&2, U32>, +L1: List<&2, Nat>, +L2: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +hL2: {C4.dv(30n, Hl.mt(dl), L2, 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool}, +hv2: {S.hvalid(Hl.mt(dl), P) == True{} : Bool}, +hn2: {Nat.is_lt(512n, S.lenl(Hl.mt(dl))) == False{} : Bool},
    +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +s: Sp.Sym<ll, bits, 256, rest>, +ho: {out == out2 : List<&2, U32>}) -> CT(L1, L2, out, bits, out2, rest):
  ([], (sym1(ll, L1, hL1, P, eP, hv1, hn1, bits, 256, rest, s), (live1(ll, L1, hL1, bits, 256, rest, s), (Equal.cong(List<&2, U32>, List<&2, U32>, o => St.onto(o, []), out2, out, Equal.sym(List<&2, U32>, out, out2, ho)), {==}))))

def lit.ct(+ll: List<&2, U32>, +dl: List<&2, U32>, +L1: List<&2, Nat>, +L2: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +hL2: {C4.dv(30n, Hl.mt(dl), L2, 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool}, +hv2: {S.hvalid(Hl.mt(dl), P) == True{} : Bool}, +hn2: {Nat.is_lt(512n, S.lenl(Hl.mt(dl))) == False{} : Bool},
    +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +x: U32, +b1: List<&2, Bool>, +s: Sp.Sym<ll, bits, x, b1>, +hx: {U32.is_lt(x, 256) == True{} : Bool}, +r: CT(L1, L2, List.append(&2, U32, out, [x]), b1, out2, rest)) -> CT(L1, L2, out, bits, out2, rest):
  match r:
    case (+ts, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hs, +hz):
                  +H = St.onto(out, [])
                  +O2 = St.onto(List.append(&2, U32, out, [x]), [])
                  +eH = C5.onto.app(out, [x], [])
                  +HB = S.hbits(L1, U32.to_nat(x))
                  +E = St.encts(L1, L2, ts)
                  +bp = Equal.trans(List<&2, Bool>, bits, S.app(HB, b1), S.app(S.app(HB, E), rest), sym1(ll, L1, hL1, P, eP, hv1, hn1, bits, x, b1, s),
                    Equal.trans(List<&2, Bool>, S.app(HB, b1), S.app(HB, S.app(E, rest)), S.app(S.app(HB, E), rest),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(HB, z), b1, S.app(E, rest), hb),
                      Equal.sym(List<&2, Bool>, S.app(S.app(HB, E), rest), S.app(HB, S.app(E, rest)), RB.app.assoc(HB, E, rest))))
                  +hw2 = Equal.trans(Bool, Hb.tsw(ts, L1, L2, Con{x, H}), Hb.tsw(ts, L1, L2, O2), True{}, Equal.cong(List<&2, U32>, Bool, h => Hb.tsw(ts, L1, L2, h), Con{x, H}, O2, Equal.sym(List<&2, U32>, O2, Con{x, H}, eH)), hw)
                  +wp = Arr.BP.and.mk(Hb.tkL(L1, x), Hb.tsw(ts, L1, L2, Con{x, H}), byte.tkL(L1, x, hx, live1(ll, L1, hL1, bits, x, b1, s)), hw2)
                  +sp = Equal.trans(List<&2, U32>, St.onto(out2, []), St.tsem(ts, O2), St.tsem(ts, Con{x, H}), hs, Equal.cong(List<&2, U32>, List<&2, U32>, h => St.tsem(ts, h), O2, Con{x, H}, eH))
                  (Con{St.TL{x}, ts}, (bp, (wp, (sp, Arr.BP.and.mk(True{}, St.tsx(ts), {==}, hz)))))

# encts of a copy token, unfolded once
def encts.tc(+L1: List<&2, Nat>, +L2: List<&2, Nat>, +lc: U32, +e: U32, +dc: U32, +f: U32, +ts: List<&2, St.Tk>) -> {St.encts(L1, L2, Con{St.TC{lc, e, dc, f}, ts}) == S.app(S.app(S.hbits(L1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), e), S.app(S.hbits(L2, U32.to_nat(dc)), S.bitsn(U32.to_nat(D.dist_extra(dc)), f)))), St.encts(L1, L2, ts)) : List<&2, Bool>}:
  {==}

def tsw.tc(+L1: List<&2, Nat>, +L2: List<&2, Nat>, +lc: U32, +e: U32, +dc: U32, +f: U32, +ts: List<&2, St.Tk>, +H: List<&2, U32>) -> {Hb.tsw(Con{St.TC{lc, e, dc, f}, ts}, L1, L2, H) == Bool.and(Hb.tkC(L1, L2, lc, e, dc, f, H), Hb.tsw(ts, L1, L2, St.rep(St.tlen(lc, e), St.tdist(dc, f), H))) : Bool}:
  {==}

def tsem.tc(+lc: U32, +e: U32, +dc: U32, +f: U32, +ts: List<&2, St.Tk>, +H: List<&2, U32>) -> {St.tsem(Con{St.TC{lc, e, dc, f}, ts}, H) == St.tsem(ts, St.rep(St.tlen(lc, e), St.tdist(dc, f), H)) : List<&2, U32>}:
  {==}

# a SPEC length code is not the model's 27 with extra bits 31
def tkx.ref(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}, a: Bool, +ea: {U32.is_eq((c - 257 : U32), 27) == a : Bool}) -> {Bool.not(Bool.and(U32.is_eq((c - 257 : U32), 27), U32.is_eq(e, 31))) == True{} : Bool}:
  match a:
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.not(Bool.and(z, U32.is_eq(e, 31))), U32.is_eq((c - 257 : U32), 27), False{}, ea)
    case True{}:
      +el = Tb.ueq((c - 257 : U32), 27, ea)
      +en = Equal.trans(Nat, U32.to_nat(c), Nat.add(257n, U32.to_nat((c - 257 : U32))), Nat.add(257n, U32.to_nat(27)), C4.lc.sym(c, e, hc), Equal.cong(U32, Nat, z => Nat.add(257n, U32.to_nat(z)), (c - 257 : U32), 27, el))
      +e284 = Nt.uinj(c, 284, en)
      +h3 = Arr.BP.and.r(Bool.and(U32.is_le(257, c), U32.is_le(c, 285)), Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(e, 31))), hc)
      +q1 = Equal.trans(Bool, U32.is_eq(c, 284), U32.is_eq(284, 284), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 284), c, 284, e284), {==})
      Equal.trans(Bool, Bool.not(Bool.and(U32.is_eq((c - 257 : U32), 27), U32.is_eq(e, 31))), Bool.not(Bool.and(True{}, U32.is_eq(e, 31))), True{},
        Equal.cong(Bool, Bool, z => Bool.not(Bool.and(z, U32.is_eq(e, 31))), U32.is_eq((c - 257 : U32), 27), True{}, ea),
        Equal.trans(Bool, Bool.not(Bool.and(True{}, U32.is_eq(e, 31))), Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(e, 31))), True{},
          Equal.cong(Bool, Bool, z => Bool.not(Bool.and(z, U32.is_eq(e, 31))), True{}, U32.is_eq(c, 284), Equal.sym(Bool, U32.is_eq(c, 284), True{}, q1)), h3))

def ref.ct(+ll: List<&2, U32>, +dl: List<&2, U32>, +L1: List<&2, Nat>, +L2: List<&2, Nat>, +hL1: {Hl.mt(ll) == L1 : List<&2, Nat>}, +hL2: {C4.dv(30n, Hl.mt(dl), L2, 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv1: {S.hvalid(Hl.mt(ll), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(ll))) == False{} : Bool}, +hv2: {S.hvalid(Hl.mt(dl), P) == True{} : Bool}, +hn2: {Nat.is_lt(512n, S.lenl(Hl.mt(dl))) == False{} : Bool},
    +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +c: U32, +b1: List<&2, Bool>, +s: Sp.Sym<ll, bits, c, b1>, +e: U32, +b2: List<&2, Bool>, +eb: Sp.Bits<Sp.len_extra(c), b1, e, b2>, +hc: {Sp.len_code_ok(c, e) == True{} : Bool},
    +dc: U32, +b3: List<&2, Bool>, +ds: Sp.Sym<dl, b2, dc, b3>, +hd: {U32.is_lt(dc, 30) == True{} : Bool}, +f: U32, +b4: List<&2, Bool>, +fb: Sp.Bits<Sp.dist_extra(dc), b3, f, b4>,
    +hr: {Nat.is_le(U32.to_nat(Sp.distance(dc, f)), List.length(&2, U32, out)) == True{} : Bool},
    +r: CT(L1, L2, Sp.copy(U32.to_nat(Sp.length(c, e)), out, U32.to_nat(Sp.distance(dc, f))), b4, out2, rest)) -> CT(L1, L2, out, bits, out2, rest):
  match r:
    case (+ts, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hs, +hz):
                  +lc = (c - 257 : U32)
                  +h29 = C4.lc.lt(c, e, hc)
                  +hd30 = Nt.u.lt(dc, 30, hd)
                  +XL = U32.to_nat(D.len_extra(lc))
                  +XD = U32.to_nat(D.dist_extra(dc))
                  +exl = C4.lx.eq(c, e, hc)
                  +exd = C4.dx.eq(dc, hd30)
                  +h32l = Nt.lt.rw(Sp.len_extra(c), XL, 32n, exl, Arr.BP.lt.trans(XL, 6n, 32n, C4.LEb(lc, h29), {==}))
                  +h32d = Nt.lt.rw(Sp.dist_extra(dc), XD, 32n, exd, Arr.BP.lt.trans(XD, 14n, 32n, C4.DEb(dc, hd30), {==}))
                  +helt = C1.B.lt(Sp.len_extra(c), b1, e, b2, h32l, eb)
                  +hflt = C1.B.lt(Sp.dist_extra(dc), b3, f, b4, h32d, fb)
                  +A = S.hbits(L1, Nat.add(257n, U32.to_nat(lc)))
                  +Bx = S.bitsn(XL, e)
                  +Cd = S.hbits(L2, U32.to_nat(dc))
                  +Dx = S.bitsn(XD, f)
                  +E = St.encts(L1, L2, ts)
                  +Y = S.app(E, rest)
                  +eb3 = Equal.trans(List<&2, Bool>, b3, S.app(S.bitsn(Sp.dist_extra(dc), f), b4), S.app(Dx, Y), C1.B.eq(Sp.dist_extra(dc), b3, f, b4, h32d, fb),
                    Equal.trans(List<&2, Bool>, S.app(S.bitsn(Sp.dist_extra(dc), f), b4), S.app(Dx, b4), S.app(Dx, Y),
                      Equal.cong(Nat, List<&2, Bool>, z => S.app(S.bitsn(z, f), b4), Sp.dist_extra(dc), XD, exd),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(Dx, z), b4, Y, hb)))
                  +eb2 = Equal.trans(List<&2, Bool>, b2, S.app(S.hbits(Hl.mt(dl), U32.to_nat(dc)), b3), S.app(Cd, S.app(Dx, Y)), C4.sym.eq(dl, P, eP, hv2, hn2, b2, dc, b3, ds),
                    Equal.trans(List<&2, Bool>, S.app(S.hbits(Hl.mt(dl), U32.to_nat(dc)), b3), S.app(Cd, b3), S.app(Cd, S.app(Dx, Y)),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, b3), S.hbits(Hl.mt(dl), U32.to_nat(dc)), Cd, C4.dv.hb(Hl.mt(dl), L2, hL2, U32.to_nat(dc), hd30)),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(Cd, z), b3, S.app(Dx, Y), eb3)))
                  +eb1 = Equal.trans(List<&2, Bool>, b1, S.app(S.bitsn(Sp.len_extra(c), e), b2), S.app(Bx, S.app(Cd, S.app(Dx, Y))), C1.B.eq(Sp.len_extra(c), b1, e, b2, h32l, eb),
                    Equal.trans(List<&2, Bool>, S.app(S.bitsn(Sp.len_extra(c), e), b2), S.app(Bx, b2), S.app(Bx, S.app(Cd, S.app(Dx, Y))),
                      Equal.cong(Nat, List<&2, Bool>, z => S.app(S.bitsn(z, e), b2), Sp.len_extra(c), XL, exl),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(Bx, z), b2, S.app(Cd, S.app(Dx, Y)), eb2)))
                  +eb0 = Equal.trans(List<&2, Bool>, bits, S.app(S.hbits(L1, U32.to_nat(c)), b1), S.app(A, S.app(Bx, S.app(Cd, S.app(Dx, Y)))), sym1(ll, L1, hL1, P, eP, hv1, hn1, bits, c, b1, s),
                    Equal.trans(List<&2, Bool>, S.app(S.hbits(L1, U32.to_nat(c)), b1), S.app(A, b1), S.app(A, S.app(Bx, S.app(Cd, S.app(Dx, Y)))),
                      Equal.cong(Nat, List<&2, Bool>, z => S.app(S.hbits(L1, z), b1), U32.to_nat(c), Nat.add(257n, U32.to_nat(lc)), C4.lc.sym(c, e, hc)),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(A, z), b1, S.app(Bx, S.app(Cd, S.app(Dx, Y))), eb1)))
                  +T1 = S.app(A, S.app(Bx, S.app(Cd, Dx)))
                  +ET = St.encts(L1, L2, Con{St.TC{lc, e, dc, f}, ts})
                  +bp = Equal.trans(List<&2, Bool>, bits, S.app(A, S.app(Bx, S.app(Cd, S.app(Dx, Y)))), S.app(ET, rest), eb0,
                    Equal.trans(List<&2, Bool>, S.app(A, S.app(Bx, S.app(Cd, S.app(Dx, Y)))), S.app(S.app(T1, E), rest), S.app(ET, rest), asc5(A, Bx, Cd, Dx, E, rest),
                      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, rest), S.app(T1, E), ET, Equal.sym(List<&2, Bool>, ET, S.app(T1, E), encts.tc(L1, L2, lc, e, dc, f, ts)))))
                  +H = St.onto(out, [])
                  +lN = U32.to_nat(Sp.length(c, e))
                  +dN = U32.to_nat(Sp.distance(dc, f))
                  +eL = C4.len.eq(c, e, hc, helt)
                  +eD = C4.dist.eq(dc, f, P, eP, hd30, hflt)
                  +LO = List.length(&2, U32, out)
                  +hlf = Hl.not.t(Nat.is_lt(LO, dN), Equal.trans(Bool, Bool.not(Nat.is_lt(LO, dN)), Nat.is_le(dN, LO), True{}, Equal.sym(Bool, Nat.is_le(dN, LO), Bool.not(Nat.is_lt(LO, dN)), Arr.V.Le.lt(dN, LO)), hr))
                  +hdl = Nt.nlt.le(dN, LO, hlf)
                  +RP = St.rep(St.tlen(lc, e), St.tdist(dc, f), H)
                  +eR = Equal.trans(List<&2, U32>, St.onto(Sp.copy(lN, out, dN), []), St.rep(lN, dN, H), RP, C5.copy.eq(lN, out, dN, hdl),
                    Equal.trans(List<&2, U32>, St.rep(lN, dN, H), St.rep(St.tlen(lc, e), dN, H), RP,
                      Equal.cong(Nat, List<&2, U32>, z => St.rep(z, dN, H), lN, St.tlen(lc, e), eL),
                      Equal.cong(Nat, List<&2, U32>, z => St.rep(St.tlen(lc, e), z, H), dN, St.tdist(dc, f), eD)))
                  +eLO = Equal.trans(Nat, Pk.lenn(H), Nat.add(LO, 0n), LO, C5.onto.len(out, []), Arr.C4.Nat.add_zero(LO))
                  +t7 = Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(Pk.lenn(H), St.tdist(dc, f)), False{},
                    Equal.trans(Bool, Nat.is_lt(Pk.lenn(H), St.tdist(dc, f)), Nat.is_lt(LO, dN), False{},
                      Equal.trans(Bool, Nat.is_lt(Pk.lenn(H), St.tdist(dc, f)), Nat.is_lt(LO, St.tdist(dc, f)), Nat.is_lt(LO, dN),
                        Equal.cong(Nat, Bool, z => Nat.is_lt(z, St.tdist(dc, f)), Pk.lenn(H), LO, eLO),
                        Equal.cong(Nat, Bool, z => Nat.is_lt(LO, z), St.tdist(dc, f), dN, Equal.sym(Nat, dN, St.tdist(dc, f), eD))),
                      hlf))
                  +t6 = C4.dv.live(Hl.mt(dl), L2, hL2, U32.to_nat(dc), hd30, C4.sym.live(dl, b2, dc, b3, ds))
                  +t5 = Equal.trans(Bool, Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), Hb.live(L1, U32.to_nat(c)), True{},
                    Equal.cong(Nat, Bool, z => Hb.live(L1, z), Nat.add(257n, U32.to_nat(lc)), U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Nat.add(257n, U32.to_nat(lc)), C4.lc.sym(c, e, hc))),
                    live1(ll, L1, hL1, bits, c, b1, s))
                  +t4 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(f), S.p2(XD)), Nat.is_lt(U32.to_nat(f), S.p2(Sp.dist_extra(dc))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(f), S.p2(z)), XD, Sp.dist_extra(dc), Equal.sym(Nat, Sp.dist_extra(dc), XD, exd)), hflt)
                  +t3 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(e), S.p2(XL)), Nat.is_lt(U32.to_nat(e), S.p2(Sp.len_extra(c))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(e), S.p2(z)), XL, Sp.len_extra(c), Equal.sym(Nat, Sp.len_extra(c), XL, exl)), helt)
                  +q7 = Bool.not(Nat.is_lt(Pk.lenn(H), St.tdist(dc, f)))
                  +q6 = Bool.and(Hb.live(L2, U32.to_nat(dc)), q7)
                  +q5 = Bool.and(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6)
                  +q4 = Bool.and(Nat.is_lt(U32.to_nat(f), S.p2(XD)), q5)
                  +q3 = Bool.and(Nat.is_lt(U32.to_nat(e), S.p2(XL)), q4)
                  +q2 = Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), q3)
                  +tkc = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(lc), 29n), q2, h29,
                    Arr.BP.and.mk(Nat.is_lt(U32.to_nat(dc), 30n), q3, hd30,
                      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(e), S.p2(XL)), q4, t3,
                        Arr.BP.and.mk(Nat.is_lt(U32.to_nat(f), S.p2(XD)), q5, t4,
                          Arr.BP.and.mk(Hb.live(L1, Nat.add(257n, U32.to_nat(lc))), q6, t5,
                            Arr.BP.and.mk(Hb.live(L2, U32.to_nat(dc)), q7, t6, t7))))))
                  +hw2 = Equal.trans(Bool, Hb.tsw(ts, L1, L2, RP), Hb.tsw(ts, L1, L2, St.onto(Sp.copy(lN, out, dN), [])), True{},
                    Equal.cong(List<&2, U32>, Bool, h => Hb.tsw(ts, L1, L2, h), RP, St.onto(Sp.copy(lN, out, dN), []), Equal.sym(List<&2, U32>, St.onto(Sp.copy(lN, out, dN), []), RP, eR)), hw)
                  +wp0 = Arr.BP.and.mk(Hb.tkC(L1, L2, lc, e, dc, f, H), Hb.tsw(ts, L1, L2, RP), tkc, hw2)
                  +wp = Equal.trans(Bool, Hb.tsw(Con{St.TC{lc, e, dc, f}, ts}, L1, L2, H), Bool.and(Hb.tkC(L1, L2, lc, e, dc, f, H), Hb.tsw(ts, L1, L2, RP)), True{}, tsw.tc(L1, L2, lc, e, dc, f, ts, H), wp0)
                  +sp = Equal.trans(List<&2, U32>, St.onto(out2, []), St.tsem(ts, St.onto(Sp.copy(lN, out, dN), [])), St.tsem(Con{St.TC{lc, e, dc, f}, ts}, H), hs,
                    Equal.trans(List<&2, U32>, St.tsem(ts, St.onto(Sp.copy(lN, out, dN), [])), St.tsem(ts, RP), St.tsem(Con{St.TC{lc, e, dc, f}, ts}, H),
                      Equal.cong(List<&2, U32>, List<&2, U32>, h => St.tsem(ts, h), St.onto(Sp.copy(lN, out, dN), []), RP, eR),
                      Equal.sym(List<&2, U32>, St.tsem(Con{St.TC{lc, e, dc, f}, ts}, H), St.tsem(ts, RP), tsem.tc(lc, e, dc, f, ts, H))))
                  (Con{St.TC{lc, e, dc, f}, ts}, (bp, (wp, (sp, Arr.BP.and.mk(St.tkx(St.TC{lc, e, dc, f}), St.tsx(ts), tkx.ref(c, e, hc, U32.is_eq(lc, 27), {==}), hz)))))

# The size of a Codes derivation (a self-call must shrink an argument
# read left to right, and a Codes' indices change, so the translation
# recurses on fuel above this size)
def csz(-ll: List<&2, U32>, -dl: List<&2, U32>, -out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, kd: Sp.Codes<ll, dl, out, bits, out2, rest>) -> Nat:
  match kd:
    case Sp.Stop{+s, +ho}:
      0n
    case Sp.Lit{+x, +b1, +s, +hx, +k2}:
      1n+csz(ll, dl, List.append(&2, U32, out, [x]), b1, out2, rest, k2)
    case Sp.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k2}:
      1n+csz(ll, dl, Sp.copy(U32.to_nat(Sp.length(c, e)), out, U32.to_nat(Sp.distance(dc, f))), b4, out2, rest, k2)

# A whole Codes derivation
def codes.ct(fu: Nat, +lA: List<&2, U32>, +dA: List<&2, U32>, +L1: List<&2, Nat>, +L2: List<&2, Nat>, +hL1: {Hl.mt(lA) == L1 : List<&2, Nat>}, +hL2: {C4.dv(30n, Hl.mt(dA), L2, 0n) == True{} : Bool}, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv1: {S.hvalid(Hl.mt(lA), P) == True{} : Bool}, +hn1: {Nat.is_lt(512n, S.lenl(Hl.mt(lA))) == False{} : Bool}, +hv2: {S.hvalid(Hl.mt(dA), P) == True{} : Bool}, +hn2: {Nat.is_lt(512n, S.lenl(Hl.mt(dA))) == False{} : Bool},
    +oA: List<&2, U32>, +bA: List<&2, Bool>, +o2A: List<&2, U32>, +rA: List<&2, Bool>, +kd: Sp.Codes<lA, dA, oA, bA, o2A, rA>, +hf: {Nat.is_lt(csz(lA, dA, oA, bA, o2A, rA, kd), fu) == True{} : Bool}) -> CT(L1, L2, oA, bA, o2A, rA):
  match fu kd:
    case 0n kd:
      Nt.nolt0(CT(L1, L2, oA, bA, o2A, rA), csz(lA, dA, oA, bA, o2A, rA, kd), hf)
    case 1n+(+p) Sp.Stop{+s, +ho}:
      stop.ct(lA, dA, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, oA, bA, o2A, rA, s, ho)
    case 1n+(+p) Sp.Lit{+x, +b1, +s, +hx, +k2}:
      lit.ct(lA, dA, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, oA, bA, o2A, rA, x, b1, s, hx, codes.ct(p, lA, dA, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, List.append(&2, U32, oA, [x]), b1, o2A, rA, k2, hf))
    case 1n+(+p) Sp.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k2}:
      ref.ct(lA, dA, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, oA, bA, o2A, rA, c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, hr,
        codes.ct(p, lA, dA, L1, L2, hL1, hL2, P, eP, hv1, hn1, hv2, hn2, Sp.copy(U32.to_nat(Sp.length(c, e)), oA, U32.to_nat(Sp.distance(dc, f))), b4, o2A, rA, k2, hf))
