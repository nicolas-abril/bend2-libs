# The encoder's blocks are well formed for the decoder (PROOF-PLAN.md,
# "Encoder dispatch"): decoder.bend's okb for the stored blocks df_1's
# fallback writes (sbany's fslS) and for its dynamic block with the lengths
# sent (encdisp4's LITs / DSTs), the latter given the run-length facts and
# the tokens' check against the full 286 / 30 lengths.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./writer.bend as Wr
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./decoder.bend as Dc
import ./hblock.bend as Hb
import ./hdyn.bend as Hy
import ./tables.bend as Tb
import ./top0.bend as T0
import ./btrunc.bend as BT
import ./sbany.bend as SB
import ./header.bend as H
import ./hufflens.bend as HF
import ./hfc.bend as FC
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./encdisp4.bend as E4
import ../deflate.bend as D
import ./spr.bend as Rx

# every block well formed against the bytes before it (wfg without the
# BFINAL condition, which the chunk's composition adds)
def okF(+fs: List<&2, St.Fb>, +h: List<&2, U32>, +Q: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          Bool.and(Dc.okb(b, h, Q), okF(r, St.bsem(b, h), Q))

# Stored blocks
# -------------

def OKS(m: Nat, +k: U32, +S: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>, +h: List<&2, U32>, +Q: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}) -> {okF(SB.fslS(m, k, S, cov, count, final, rs), h, Q) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +bs = L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S, k)))
      +ok0 = T0.and.tt(Dc.bok(bs), Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)), T0.bok.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S, k))), T0.okL(L0l.blen(k, cov), rs, U32.to_nat(SB.bjS(S, k)), T0.bl16(W, eW, k, cov)))
      +ok = T0.and.tt(Dc.okc(St.BS{bs}, h, Q), True{}, ok0, {==})
      T0.and.tt(Dc.okb(St.BS{bs}, h, Q), okF(SB.fslS(p, (k + 1 : U32), S, cov, count, final, rs), St.bsem(St.BS{bs}, h), Q), ok, OKS(p, (k + 1 : U32), S, cov, count, final, rs, St.bsem(St.BS{bs}, h), Q, W, eW))

# Lists with zeros after them
# ---------------------------

def live.cut(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}, +s: Nat, +H: {Hb.live(BT.lapp(a, z), s) == True{} : Bool}) -> {Hb.live(a, s) == True{} : Bool}:
  +hn = Arr.BP.and.r(Nat.is_lt(s, S.lenl(BT.lapp(a, z))), Bool.not(Nat.is_eq(S.nth(BT.lapp(a, z), s), 0n)), H)
  +hf = Tb.not.t(Nat.is_eq(S.nth(BT.lapp(a, z), s), 0n), hn)
  +hs = BT.nz.in(a, z, hz, s, hf)
  +en = BT.nth.app(a, z, s, hs)
  +hn2 = Equal.trans(Bool, Bool.not(Nat.is_eq(S.nth(a, s), 0n)), Bool.not(Nat.is_eq(S.nth(BT.lapp(a, z), s), 0n)), True{}, Equal.cong(Nat, Bool, x => Bool.not(Nat.is_eq(x, 0n)), S.nth(a, s), S.nth(BT.lapp(a, z), s), Equal.sym(Nat, S.nth(BT.lapp(a, z), s), S.nth(a, s), en)), hn)
  T0.and.tt(Nat.is_lt(s, S.lenl(a)), Bool.not(Nat.is_eq(S.nth(a, s), 0n)), hs, hn2)

def tkC.cut(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}, +b: List<&2, Nat>, +y: List<&2, Nat>, +hy: {BT.zl(y) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +h: List<&2, U32>, +H: {Hb.tkC(BT.lapp(a, z), BT.lapp(b, y), lc, lx, dc, dx, h) == True{} : Bool}) -> {Hb.tkC(a, b, lc, lx, dc, dx, h) == True{} : Bool}:
  T0.and.tt(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(a, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(b, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), Arr.BP.and.l(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H), T0.and.tt(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(a, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(b, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.l(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H)), T0.and.tt(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(a, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(b, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))), Arr.BP.and.l(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H))), T0.and.tt(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(a, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(b, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))), Arr.BP.and.l(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H)))), T0.and.tt(Hb.live(a, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(b, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))), live.cut(a, z, hz, Nat.add(257n, U32.to_nat(lc)), Arr.BP.and.l(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H)))))), T0.and.tt(Hb.live(b, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))), live.cut(b, y, hy, U32.to_nat(dc), Arr.BP.and.l(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))), Arr.BP.and.r(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H))))))), Arr.BP.and.r(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))), Arr.BP.and.r(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))))), Arr.BP.and.r(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(BT.lapp(a, z), Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(BT.lapp(b, y), U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx)))))))), H))))))))))))

def tkL.cut(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}, +c: U32, +H: {Hb.tkL(BT.lapp(a, z), c) == True{} : Bool}) -> {Hb.tkL(a, c) == True{} : Bool}:
  T0.and.tt(U32.is_eq(U32.shrn(c, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(a, U32.to_nat(c))), Arr.BP.and.l(U32.is_eq(U32.shrn(c, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(BT.lapp(a, z), U32.to_nat(c))), H), T0.and.tt(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(a, U32.to_nat(c)), Arr.BP.and.l(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(BT.lapp(a, z), U32.to_nat(c)), Arr.BP.and.r(U32.is_eq(U32.shrn(c, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(BT.lapp(a, z), U32.to_nat(c))), H)), live.cut(a, z, hz, U32.to_nat(c), Arr.BP.and.r(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(BT.lapp(a, z), U32.to_nat(c)), Arr.BP.and.r(U32.is_eq(U32.shrn(c, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(c), 256n), Hb.live(BT.lapp(a, z), U32.to_nat(c))), H)))))

# a token stream checked against a ++ z, b ++ y (z, y zeros) is checked against a, b
def tsw.cut(+ts: List<&2, St.Tk>, +a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}, +b: List<&2, Nat>, +y: List<&2, Nat>, +hy: {BT.zl(y) == True{} : Bool}, +h: List<&2, U32>, +H: {Hb.tsw(ts, BT.lapp(a, z), BT.lapp(b, y), h) == True{} : Bool}) -> {Hb.tsw(ts, a, b, h) == True{} : Bool}:
  match ts:
    case Nil{}:
      live.cut(a, z, hz, 256n, H)
    case Con{+t, +q}:
      match t:
        case St.TL{+c}:
          T0.and.tt(Hb.tkL(a, c), Hb.tsw(q, a, b, Con{c, h}), tkL.cut(a, z, hz, c, Arr.BP.and.l(Hb.tkL(BT.lapp(a, z), c), Hb.tsw(q, BT.lapp(a, z), BT.lapp(b, y), Con{c, h}), H)), tsw.cut(q, a, z, hz, b, y, hy, Con{c, h}, Arr.BP.and.r(Hb.tkL(BT.lapp(a, z), c), Hb.tsw(q, BT.lapp(a, z), BT.lapp(b, y), Con{c, h}), H)))
        case St.TC{+lc, +lx, +dc, +dx}:
          T0.and.tt(Hb.tkC(a, b, lc, lx, dc, dx, h), Hb.tsw(q, a, b, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), tkC.cut(a, z, hz, b, y, hy, lc, lx, dc, dx, h, Arr.BP.and.l(Hb.tkC(BT.lapp(a, z), BT.lapp(b, y), lc, lx, dc, dx, h), Hb.tsw(q, BT.lapp(a, z), BT.lapp(b, y), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), H)), tsw.cut(q, a, z, hz, b, y, hy, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h), Arr.BP.and.r(Hb.tkC(BT.lapp(a, z), BT.lapp(b, y), lc, lx, dc, dx, h), Hb.tsw(q, BT.lapp(a, z), BT.lapp(b, y), St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), H)))

def le15.cut(+a: List<&2, Nat>, +z: List<&2, Nat>, +H: {S.all_le15(BT.lapp(a, z)) == True{} : Bool}) -> {S.all_le15(a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      T0.and.tt(Nat.is_le(x, 15n), S.all_le15(t), Arr.BP.and.l(Nat.is_le(x, 15n), S.all_le15(BT.lapp(t, z)), H), le15.cut(t, z, Arr.BP.and.r(Nat.is_le(x, 15n), S.all_le15(BT.lapp(t, z)), H)))

def kg.z(+z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}) -> {S.kraft_go(z) == 0n : Nat}:
  match z:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match x:
        case 0n:
          kg.z(t, hz)
        case 1n+(+m):
          Arr.C1.Bool.clash.ft({S.kraft_go(Con{1n+m, t}) == 0n : Nat}, hz)

def kg.app(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}) -> {S.kraft_go(BT.lapp(a, z)) == S.kraft_go(a) : Nat}:
  match a:
    case Nil{}:
      kg.z(z, hz)
    case Con{+x, +t}:
      match x:
        case 0n:
          kg.app(t, z, hz)
        case 1n+(+m):
          Equal.cong(Nat, Nat, n => Nat.add(S.p2(Nat.sub(15n, 1n+m)), n), S.kraft_go(BT.lapp(t, z)), S.kraft_go(t), kg.app(t, z, hz))

def hv.cut(+a: List<&2, Nat>, +z: List<&2, Nat>, +hz: {BT.zl(z) == True{} : Bool}, +P: Nat, +H: {S.hvalid(BT.lapp(a, z), P) == True{} : Bool}) -> {S.hvalid(a, P) == True{} : Bool}:
  +h1 = Arr.BP.and.l(S.all_le15(BT.lapp(a, z)), Nat.is_le(S.kraft_go(BT.lapp(a, z)), P), H)
  +h2 = Arr.BP.and.r(S.all_le15(BT.lapp(a, z)), Nat.is_le(S.kraft_go(BT.lapp(a, z)), P), H)
  +h3 = Equal.trans(Bool, Nat.is_le(S.kraft_go(a), P), Nat.is_le(S.kraft_go(BT.lapp(a, z)), P), True{}, Equal.cong(Nat, Bool, n => Nat.is_le(n, P), S.kraft_go(a), S.kraft_go(BT.lapp(a, z)), Equal.sym(Nat, S.kraft_go(BT.lapp(a, z)), S.kraft_go(a), kg.app(a, z, hz))), h2)
  T0.and.tt(S.all_le15(a), Nat.is_le(S.kraft_go(a), P), le15.cut(a, z, h1), h3)

# x >= k + 1 is k < x
def ge.lt(x: Nat, k: Nat, h: {Nat.is_lt(x, 1n+k) == False{} : Bool}) -> {Nat.is_lt(k, x) == True{} : Bool}:
  match x k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+y 0n:
      {==}
    case 0n 1n+j:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+j, 0n) == True{} : Bool}, h)
    case 1n+y 1n+j:
      ge.lt(y, j, h)

def neq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      neq.refl(m)

def eqn(+x: Nat, +n: Nat, +e: {x == n : Nat}) -> {Nat.is_eq(x, n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(x, n), Nat.is_eq(n, n), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, n), x, n, e), neq.refl(n))

def le7.all8(+xs: List<&2, Nat>, +h: {E.le7(xs) == True{} : Bool}) -> {Hy.all8(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      T0.and.tt(Nat.is_lt(x, 8n), Hy.all8(t), Arr.BP.and.l(Nat.is_lt(x, 8n), E.le7(t), h), le7.all8(t, Arr.BP.and.r(Nat.is_lt(x, 8n), E.le7(t), h)))

def lenl.mt.seg(n: Nat, +d: Nat, +t: Arr.D.BT, +k: Nat) -> {S.lenl(HF.mt(H.seg(d, t, k, n))) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, S.lenl(HF.mt(H.seg(d, t, 1n+k, m))), m, lenl.mt.seg(m, d, t, 1n+k))

def tsw.rw(+ts: List<&2, St.Tk>, +A: List<&2, Nat>, +a: List<&2, Nat>, +z: List<&2, Nat>, +eA: {A == BT.lapp(a, z) : List<&2, Nat>}, +B: List<&2, Nat>, +b: List<&2, Nat>, +y: List<&2, Nat>, +eB: {B == BT.lapp(b, y) : List<&2, Nat>}, +h: List<&2, U32>, +H: {Hb.tsw(ts, A, B, h) == True{} : Bool}) -> {Hb.tsw(ts, BT.lapp(a, z), BT.lapp(b, y), h) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Hb.tsw(ts, BT.lapp(a, z), B, h), Hb.tsw(ts, A, B, h), True{}, Equal.cong(List<&2, Nat>, Bool, q => Hb.tsw(ts, q, B, h), BT.lapp(a, z), A, Equal.sym(List<&2, Nat>, A, BT.lapp(a, z), eA)), H)
  Equal.trans(Bool, Hb.tsw(ts, BT.lapp(a, z), BT.lapp(b, y), h), Hb.tsw(ts, BT.lapp(a, z), B, h), True{}, Equal.cong(List<&2, Nat>, Bool, q => Hb.tsw(ts, BT.lapp(a, z), q, h), BT.lapp(b, y), B, Equal.sym(List<&2, Nat>, B, BT.lapp(b, y), eB)), h1)

def k0(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_lt(256n, U32.to_nat(ED.HLv(FL))) == True{} : Bool}:
  ge.lt(U32.to_nat(ED.HLv(FL)), 256n, E2.a.hl1(FL, FD))

def k1(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 289n) == True{} : Bool}:
  E2.a.hl2(FL, FD)

def k2(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(ED.HDv(FD))) == True{} : Bool}:
  ge.lt(U32.to_nat(ED.HDv(FD)), 0n, E2.a.hd1(FL, FD))

def k3(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 33n) == True{} : Bool}:
  E2.a.hd2(FL, FD)

def k4(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_lt(3n, U32.to_nat(E2.HCF(FL, FD))) == True{} : Bool}:
  ge.lt(U32.to_nat(E2.HCF(FL, FD)), 3n, E2.a.hc1(FL, FD))

def k5(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(E2.HCF(FL, FD)), 20n) == True{} : Bool}:
  E2.a.hc2(FL, FD)

def k6(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_eq(S.lenl(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))), 19n) == True{} : Bool}:
  eqn(S.lenl(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))), 19n, E2.a.hl19(FL, FD))

def k7(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Hy.all8(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))) == True{} : Bool}:
  le7.all8(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.a.h7(FL, FD))

def k9(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {S.hvalid(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), P) == True{} : Bool}:
  E.tb.v(E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), P, cd, E2.a.htc(FL, FD, P, hP, cd, hd16))

def k10(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_eq(S.lenl(E4.LITs(FL)), U32.to_nat(ED.HLv(FL))) == True{} : Bool}:
  eqn(S.lenl(E4.LITs(FL)), U32.to_nat(ED.HLv(FL)), Equal.trans(Nat, S.lenl(E4.LITs(FL)), S.lenl(HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))))), U32.to_nat(ED.HLv(FL)), Equal.cong(List<&2, Nat>, Nat, q => S.lenl(q), E4.LITs(FL), HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))), E4.LIT.sd(FL)), lenl.mt.seg(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), 0n)))

# E4.DSTs unfolded once, on its own
def DSTs.u(+FD: Arr.D.BT) -> {E4.DSTs(FD) == HF.mt(H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))) : List<&2, Nat>}:
  {==}

def k11(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {Nat.is_eq(S.lenl(E4.DSTs(FD)), U32.to_nat(ED.HDv(FD))) == True{} : Bool}:
  eqn(S.lenl(E4.DSTs(FD)), U32.to_nat(ED.HDv(FD)), Equal.trans(Nat, S.lenl(E4.DSTs(FD)), S.lenl(HF.mt(H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD))))), U32.to_nat(ED.HDv(FD)), Equal.cong(List<&2, Nat>, Nat, q => S.lenl(q), E4.DSTs(FD), HF.mt(H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))), DSTs.u(FD)), lenl.mt.seg(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), 0n)))

def k12(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {S.hvalid(E4.LITs(FL), P) == True{} : Bool}:
  hv.cut(E4.LITs(FL), E4.LITz(FL), E4.LIT.z(FL), P, Equal.trans(Bool, S.hvalid(BT.lapp(E4.LITs(FL), E4.LITz(FL)), P), S.hvalid(HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P), True{}, Equal.cong(List<&2, Nat>, Bool, q => S.hvalid(q, P), BT.lapp(E4.LITs(FL), E4.LITz(FL)), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), Equal.sym(List<&2, Nat>, HF.mt(HF.VALS(ED.GL(FL), 286, 15)), BT.lapp(E4.LITs(FL), E4.LITz(FL)), E4.LIT.split(FL))), E.tb.v(ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P, cd, E2.a.htl(FL, FD, P, hP, cd, hd16))))

def k13(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {S.hvalid(E4.DSTs(FD), P) == True{} : Bool}:
  hv.cut(E4.DSTs(FD), E4.DSTz(FD), E4.DST.z(FD), P, Equal.trans(Bool, S.hvalid(BT.lapp(E4.DSTs(FD), E4.DSTz(FD)), P), S.hvalid(HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P), True{}, Equal.cong(List<&2, Nat>, Bool, q => S.hvalid(q, P), BT.lapp(E4.DSTs(FD), E4.DSTz(FD)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), Equal.sym(List<&2, Nat>, HF.mt(HF.VALS(ED.GD(FD), 30, 15)), BT.lapp(E4.DSTs(FD), E4.DSTz(FD)), E4.DST.split(FD))), E.tb.v(ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P, cd, E2.a.htd(FL, FD, P, hP, cd, hd16))))

# dbw from its conjuncts (generic, so nothing big is unfolded)
def DBW.g(+nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +Q: Nat, +g0: {Nat.is_lt(256n, nl) == True{} : Bool}, +g1: {Nat.is_lt(nl, 289n) == True{} : Bool}, +g2: {Nat.is_lt(0n, nd) == True{} : Bool}, +g3: {Nat.is_lt(nd, 33n) == True{} : Bool}, +g4: {Nat.is_lt(3n, nc) == True{} : Bool}, +g5: {Nat.is_lt(nc, 20n) == True{} : Bool}, +g6: {Nat.is_eq(S.lenl(cl), 19n) == True{} : Bool}, +g7: {Hy.all8(cl) == True{} : Bool}, +g8: {Hy.clz(Nat.sub(19n, nc), nc, cl) == True{} : Bool}, +g9: {S.hvalid(cl, Q) == True{} : Bool}, +g10: {Nat.is_eq(S.lenl(lit), nl) == True{} : Bool}, +g11: {Nat.is_eq(S.lenl(dst), nd) == True{} : Bool}, +g12: {S.hvalid(lit, Q) == True{} : Bool}, +g13: {S.hvalid(dst, Q) == True{} : Bool}, +g14: {Hy.rwL(cl, Hy.ann(rle)) == True{} : Bool}, +g15: {Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))) == True{} : Bool}) -> {Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}:
  T0.and.tt(Nat.is_lt(256n, nl), Bool.and(Nat.is_lt(nl, 289n), Bool.and(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))))))))))))))), g0, T0.and.tt(Nat.is_lt(nl, 289n), Bool.and(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))))))))))))))), g1, T0.and.tt(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))))))))))))), g2, T0.and.tt(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))))))))))))), g3, T0.and.tt(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))))))))))), g4, T0.and.tt(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))))))))))), g5, T0.and.tt(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))))))))), g6, T0.and.tt(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))))))))), g7, T0.and.tt(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))))))), g8, T0.and.tt(S.hvalid(cl, Q), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))))))), g9, T0.and.tt(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))))), g10, T0.and.tt(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))))), g11, T0.and.tt(S.hvalid(lit, Q), Bool.and(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))))), g12, T0.and.tt(S.hvalid(dst, Q), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst)))), g13, T0.and.tt(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(H.rld(Hy.rtks(rle), 0), H.napp(Hy.LU(lit), Hy.LU(dst))), g14, g15)))))))))))))))

def OKD.g(+nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +h: List<&2, U32>, +Q: Nat, +hd: {Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}, +ht: {Hb.tsw(ts, lit, dst, h) == True{} : Bool}, +h1: {Nat.is_lt(nl, 287n) == True{} : Bool}, +h2: {St.r16(rle) == True{} : Bool}, +h3: {St.tsx(ts) == True{} : Bool}) -> {Dc.okb(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q) == True{} : Bool}:
  T0.and.tt(Dc.okc(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), St.bx(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}), T0.and.tt(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), hd, ht), T0.and.tt(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), h1, T0.and.tt(St.r16(rle), St.tsx(ts), h2, h3)))

# The dynamic block
# -----------------
# df_1's dynamic block (encdisp4's lengths sent) is okb, given: the unsent
# code-length positions are zero (hclz), the run-length tokens' classes,
# liveness and extras (hrw), that they decode to the lengths sent (hld),
# and the tokens checked against the full 286 / 30 lengths (htw)
def DBW(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +hclz: {Hy.clz(Nat.sub(19n, U32.to_nat(E2.HCF(FL, FD))), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))) == True{} : Bool}, +hrw: {Hy.rwL(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), Hy.ann(E.rts(D.trev(E2.CTK(FL, FD), [])))) == True{} : Bool}, +hld: {Hy.lueq(H.rld(Hy.rtks(E.rts(D.trev(E2.CTK(FL, FD), []))), 0), H.napp(Hy.LU(E4.LITs(FL)), Hy.LU(E4.DSTs(FD)))) == True{} : Bool}) -> {Hy.dbw(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), E4.LITs(FL), E4.DSTs(FD), P) == True{} : Bool}:
  DBW.g(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), E4.LITs(FL), E4.DSTs(FD), P, k0(FL, FD, P, hP, cd, hd16), k1(FL, FD, P, hP, cd, hd16), k2(FL, FD, P, hP, cd, hd16), k3(FL, FD, P, hP, cd, hd16), k4(FL, FD, P, hP, cd, hd16), k5(FL, FD, P, hP, cd, hd16), k6(FL, FD, P, hP, cd, hd16), k7(FL, FD, P, hP, cd, hd16), hclz, k9(FL, FD, P, hP, cd, hd16), k10(FL, FD, P, hP, cd, hd16), k11(FL, FD, P, hP, cd, hd16), k12(FL, FD, P, hP, cd, hd16), k13(FL, FD, P, hP, cd, hd16), hrw, hld)

def OKD(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +hclz: {Hy.clz(Nat.sub(19n, U32.to_nat(E2.HCF(FL, FD))), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))) == True{} : Bool}, +hrw: {Hy.rwL(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), Hy.ann(E.rts(D.trev(E2.CTK(FL, FD), [])))) == True{} : Bool}, +hld: {Hy.lueq(H.rld(Hy.rtks(E.rts(D.trev(E2.CTK(FL, FD), []))), 0), H.napp(Hy.LU(E4.LITs(FL)), Hy.LU(E4.DSTs(FD)))) == True{} : Bool}, +ts: List<&2, St.Tk>, +h: List<&2, U32>, +htw: {Hb.tsw(ts, HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), h) == True{} : Bool}, +htx: {St.tsx(ts) == True{} : Bool}) -> {Dc.okb(St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), E4.LITs(FL), E4.DSTs(FD), ts}, h, P) == True{} : Bool}:
  OKD.g(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), E4.LITs(FL), E4.DSTs(FD), ts, h, P, DBW(FL, FD, P, hP, cd, hd16, hclz, hrw, hld), tsw.cut(ts, E4.LITs(FL), E4.LITz(FL), E4.LIT.z(FL), E4.DSTs(FD), E4.DSTz(FD), E4.DST.z(FD), h, tsw.rw(ts, HF.mt(HF.VALS(ED.GL(FL), 286, 15)), E4.LITs(FL), E4.LITz(FL), E4.LIT.split(FL), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), E4.DSTs(FD), E4.DSTz(FD), E4.DST.split(FD), h, htw)), ED.HL.hi(FL), Rx.R16(FL, FD, P, hP), htx)
