# The encoder's blocks are well formed for the decoder (PROOF-PLAN.md,
# "Encoder dispatch"): decoder.bend's okb for the stored blocks df_1's
# fallback writes (sbany's fslS) and for its dynamic block with the lengths
# sent (encdisp4's LITs / DSTs), the latter given the run-length facts and
# the tokens' check against the full 286 / 30 lengths.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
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
      +ok = T0.and.tt(Dc.bok(bs), Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)), T0.bok.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S, k))), T0.okL(L0l.blen(k, cov), rs, U32.to_nat(SB.bjS(S, k)), T0.bl16(W, eW, k, cov)))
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
