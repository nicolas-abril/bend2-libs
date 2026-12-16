# One round's adv (fuel few() = 1) and ch_end (PAR-PLAN.md 10). Written by
# gen_lrnd.py.
# ONE: from a chain c with CI that is not stk, adv with fuel 1 gives
# place(c', base) for a chain c' with CI (some G2, m2), not stk, that is done
# at stop or has made progress: m2 + L(c) < m + L(c') (L = the reader's place
# in its window plus |G|; ONQ's measure).
# CEND: ch_end is ch_if on lplace's dn. RSON: a round at SOn{stop}.
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladv.bend as Ladv
import ./lons.bend as On
import ./ladvn.bend as Ladvn

# Statements
# ----------

# Exported: p is the place of its chain, with CI and not stk; it is done at
# stop, or has made progress from c with G and m
def AQ1(p: C.Pp, p2: C.Pp, p3: C.Pp, p4: C.Pp, p5: C.Pp, p6: C.Pp, p7: C.Pp, p8: C.Pp, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Lr.CI(Lp.pc(p), Lp.pc(p2), Lp.pc(p3), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), _ => Sigma<&2, &2, {Lp.stk(Lp.pc(p4)) == False{} : Bool}, _ => Sigma<&2, &2, {p5 == C.place(Lp.pc(p6), base) : C.Pp}, _ => {Bool.or(Lp.dn(p8, stop), Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(c), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(Lp.pc(p7)), Pk.lenn(G2))))) == True{} : Bool}>>>>>

# Bool
# ----

def ORC(+a: Bool, +b: Bool, +h: {Bool.or(a, b) == True{} : Bool}) -> {Bool.or(b, a) == True{} : Bool}:
  match a, b:
    case True{}, True{}:
      {==}
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      h

# AQ gives AQ1 (done)
def AQT(-p: C.Pp, -c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +h: Ladvn.AQ(p, p, p, p, p, p, p, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)) -> AQ1(p, p, p, p, p, p, p, p, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match h:
    case (+G2, +h1):
      match h1:
        case (+m2, +h2):
          match h2:
            case (+hci, +h3):
              match h3:
                case (+hd, +h4):
                  match h4:
                    case (+hk, +ep):
                      (G2, (m2, (hci, (hk, (ep, (%Equal.sym(Bool, Lp.dn(p, stop), True{}, hd) : {Bool.or(_, Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(c), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{} : Bool}; {==}))))))

# One step
# --------

# the step taken: adv with no fuel left gives the place of the stepped chain
def ONF1(+cd: Ladvn.Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +G2: List<&2, U32>, +m2: Nat, +ci2: Lr.CI(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), +hk2: {Lp.stk(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))) == False{} : Bool}, +hor: {Bool.or(Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(Ladvn.chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2)))), Lp.dn(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop)) == True{} : Bool}) -> AQ1(C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  +ep = Ladvn.PLG(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base)
  %Equal.sym(C.Pp, C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), C.Pp{C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), Ladvn.pq(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), Ladvn.pat(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Ladvn.pgo(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)))}, ep) : AQ1(C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
  (G2, (m2, (ci2, (hk2, (Equal.sym(C.Pp, C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), C.Pp{C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), Ladvn.pq(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), Ladvn.pat(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Ladvn.pgo(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)))}, ep), (%ep : {Bool.or(Lp.dn(_, stop), Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(Ladvn.chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2))))) == True{} : Bool}; ORC(Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(Ladvn.chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2)))), Lp.dn(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), hor)))))))

def ONF(+cd: Ladvn.Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +e1: {C.place(Ladvn.chd(cd, d, z, I, N, n, e), base) == C.Pp{Ladvn.chd(cd, d, z, I, N, n, e), Ladvn.pq(Ladvn.chd(cd, d, z, I, N, n, e), base), Ladvn.pat(Ladvn.chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, +eb: {Bool.and(Ladvn.pat(Ladvn.chd(cd, d, z, I, N, n, e)), U32.is_le(stop, Ladvn.pq(Ladvn.chd(cd, d, z, I, N, n, e), base))) == False{} : Bool}, r: Sigma<&2, &2, List<&2, U32>, G2 => Ladv.ONP(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G2, Nat.add(Lr.cps(Ladvn.chd(cd, d, z, I, N, n, e)), Pk.lenn(G)), m)>) -> AQ1(C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match r:
    case (+G2, +r1):
      match r1:
        case (+onq, +hk2):
          match onq:
            case (+m2, +q1):
              match q1:
                case (+ci2, +hor):
                  %Equal.sym(C.Pp, C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(C.on(C.rebase(Ladvn.chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), Ladvn.STEPEQ(0n, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, e1, eb)) : AQ1(_, _, _, _, _, _, _, _, Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
                  ONF1(cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, G2, m2, ci2, hk2, hor)

def OND(+cd: Ladvn.Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(Ladvn.chd(cd, d, z, I, N, n, e), Ladvn.chd(cd, d, z, I, N, n, e), Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(Ladvn.chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +e1: {C.place(Ladvn.chd(cd, d, z, I, N, n, e), base) == C.Pp{Ladvn.chd(cd, d, z, I, N, n, e), Ladvn.pq(Ladvn.chd(cd, d, z, I, N, n, e), base), Ladvn.pat(Ladvn.chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, b: Bool, +eb: {Bool.and(Ladvn.pat(Ladvn.chd(cd, d, z, I, N, n, e)), U32.is_le(stop, Ladvn.pq(Ladvn.chd(cd, d, z, I, N, n, e), base))) == b : Bool}) -> AQ1(C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match b:
    case True{}:
      AQT(C.adv(1n, C.adv_go(C.place(Ladvn.chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), Ladvn.chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, Ladvn.ADVDT(0n, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, e1, eb))
    case False{}:
      ONF(cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, e1, eb, On.ONS(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, Ladvn.chd(cd, d, z, I, N, n, e), hci, Ladvn.CGO(cd, d, z, I, N, n, e), hk))

def ONE1(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, r: Sigma<&2, &2, Bool, t => Ladvn.R2T(t, c, c, c, c, c, c, base, d, z, I, N, n, e)>) -> AQ1(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match r:
    case (+t, +h):
      match t:
        case True{}:
          match h:
            case (+e1, +hg):
              AQT(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, Ladvn.ADVN(1n, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, e1, hg))
        case False{}:
          match h:
            case (+cd, +ec):
              %Equal.sym(C.Ch, c, Ladvn.chd(cd, d, z, I, N, n, e), ec) : AQ1(C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(_, base), stop), lim, e, stop, base), _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)
              OND(cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci), (%ec : {Lp.stk(_) == False{} : Bool}; hk), Ladvn.PLD(cd, d, z, I, N, n, e, base), Bool.and(Ladvn.pat(Ladvn.chd(cd, d, z, I, N, n, e)), U32.is_le(stop, Ladvn.pq(Ladvn.chd(cd, d, z, I, N, n, e), base))), {==})

# Exported: adv with fuel 1 (few()) from a chain with CI that is not stk
def ONE(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}) -> AQ1(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  ONE1(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hci, hk, Ladvn.ADVS(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci))

# The round's end
# ---------------

# Exported: ch_end is ch_if on dn
def CEND(p: C.Pp, +base: U32, +stop: U32, t: List<&1, C.Sx>) -> {C.ch_end(p, base, stop, t) == C.ch_if(Lp.dn(p, stop), Lp.pc(p), base, stop, t) : C.Cr}:
  match p:
    case C.Pp{c, +q, +at, +go}:
      {==}

# Exported: a round at SOn{stop}: the chain one step on (ONE), then ch_if
def RSON(c: C.Ch, +base: U32, +stop: U32, t: List<&1, C.Sx>, +h: Bool, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_round(C.Cr{c, base, Con{C.SOn{stop}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base)), base, stop, t) : C.Cr}:
  CEND(C.adv(1n, C.adv_go(C.place(c, base), stop), lim, e, stop, base), base, stop, t)
