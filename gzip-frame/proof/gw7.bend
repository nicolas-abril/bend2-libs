# Soundness (S6, xgs 4): gq7.bend's JF with gwp's PT (gen_gw.py; do not edit).
# JF: the feed step (inputs_ok's second mode: 9 < d < 28).
import Base
import ../SPEC.bend as Gz
import ../reader.bend as Rr
import ../sched.bend as Sc
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hfix.bend as Hx
import ../../deflate/proof/wtop.bend as Wt
import ../../u64/u64.bend as U64
import ./gs4.bend as R4
import ./gs0.bend as G0
import ./gsc.bend as Gc
import ./gzwf.bend as Wf
import ./gd1.bend as Gq
import ./gd9.bend as G9
import ./gds.bend as Gs
import ./gdt.bend as Gt
import ./gdu.bend as Gu
import ./gw1.bend as Gq1
import ./gw6.bend as G6
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: Reach's RFeed step keeps JS: a state with JS whose status is
# RIn, after Sched's feed
def JF(+K: R4.Km, u: Sc.Sv, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h9: {Nat.is_lt(9n, d) == True{} : Bool}, +h28: {Nat.is_lt(d, 28n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hcB: {U32.to_nat(cin) == Lk.Bd(d) : Nat}, +b: U64.U64, +c: Nat, js: Gq1.JS(K, u, z, out, d, cin, lim, Q, b, c), +hf: {Sc.status(u) == Rr.RIn{} : Rr.Rs})
    -> Gq1.JS(K, Sc.feed(u, z, lim), z, out, d, cin, lim, Q, b, 1n+c):
  match u:
    case Sc.Sv{r, g}:
      match js:
        case (+k, q0):
          match q0:
            case (+x, q1):
              match q1:
                case (+m, q2):
                  match q2:
                    case (+I, q3):
                      match q3:
                        case (+N, q4):
                          match q4:
                            case (+n, q5):
                              match q5:
                                case (+eof, q6):
                                  match q6:
                                    case (+inb, q7):
                                      match q7:
                                        case (+size, q8):
                                          match q8:
                                            case (+G, q9):
                                              match q9:
                                                case (+hr, q10):
                                                  match q10:
                                                    case (+hg, q11):
                                                      match q11:
                                                        case (ri, q12):
                                                          match q12:
                                                            case (+hmk, q13):
                                                              match q13:
                                                                case (+hn, q14):
                                                                  match q14:
                                                                    case (+hi, q15):
                                                                      match q15:
                                                                        case (+hzI, q16):
                                                                          match q16:
                                                                            case (+hE, q17):
                                                                              match q17:
                                                                                case (+hsz, q18):
                                                                                  match q18:
                                                                                    case (+hN, q19):
                                                                                      match q19:
                                                                                        case (+hB, +hP):
                                                                                          +hd29 = Nt.lt.succ(d, 28n, h28)
                                                                                          +hd = Wt.LT29(d, hd29)
                                                                                          +h2 = Wt.LT29b(d, hd29)
                                                                                          +hBK = Gs.BK(d, hd29)
                                                                                          +hlim3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)), Nat.is_lt(Nat.add(U32.to_nat(Rr.out_lim()), 15n), Lk.Bd(18n)), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(U32.to_nat(l), 15n), Lk.Bd(18n)), lim, Rr.out_lim(), Equal.sym(U32, Rr.out_lim(), lim, hl)), Gt.LIM3R())
                                                                                          +hW15 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)), Nat.is_lt(Nat.add(15n, N), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(d)), Nat.add(N, 15n), Nat.add(15n, N), Arr.C4.Nat.add_comm(N, 15n)), hN)
                                                                                          +hEd = G9.EWB(eof, N, Lk.Bd(d), hN)
                                                                                          +hlim = hlim3
                                                                                          +hNB = Nt.le.trans(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hN)
                                                                                          +hK = Nt.le.lt(Nat.add(N, 131072n), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(N, Lk.Bd(d), 131072n, hNB), hBK)
                                                                                          +hNU = Gc.ZKU(Nat.add(N, 1536n), N, 1536n, {==}, Nt.le.refl(Nat.add(N, 1536n)), hK)
                                                                                          +hN64 = Gc.ZKU(Nat.add(N, 64n), N, 64n, {==}, Nt.le.refl(Nat.add(N, 64n)), hK)
                                                                                          +gr = G0.GOI(K, k, d, hd, h2, z, I, N, n, hn, hzI, hW15, eof, hE, 18n, lim, Q, G, out, hEd, {==}, {==}, hlim, hQ, 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(Q, hQ, St.fixlit(), {==}), Hb.FT2(Q, hQ, St.fixdst(), {==}), hN64, hNU, hK, Gq.mk(x, d, z, I, N, n, 18n), m, ri, hmk)
                                                                                          +hf1 = Equal.trans(Rr.Rs, Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}), Sc.status(Sc.Sv{r, g}), Rr.RIn{}, Equal.cong(Rr.Rd, Rr.Rs, y => Sc.status(Sc.Sv{y, g}), Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), r, Equal.sym(Rr.Rd, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr)), hf)
                                                                                          +hf2 = Equal.trans(Rr.Rs, Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}), Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}), Rr.RIn{}, Equal.cong(Rr.Gi, Rr.Rs, w => Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), w}), Rr.Gi{inb, size, cin}, g, Equal.sym(Rr.Gi, g, Rr.Gi{inb, size, cin}, hg)), hf1)
                                                                                          +res = G6.JF.r(K, z, out, d, cin, lim, Q, hd, h2, U64.up(64n, 1n), {==}, hz, hcB, hBK, Gt.A4K(d, h9), I, N, n, inb, size, G, hn, hi, hzI, hsz, hN, eof, hB, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), gr, hf2, b, c, hP)
                                                                                          +E = Equal.trans(Sc.Sv, Sc.feed(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, z, lim), Sc.feed(Sc.Sv{r, Rr.Gi{inb, size, cin}}, z, lim), Sc.feed(Sc.Sv{r, g}, z, lim), Equal.cong(Rr.Rd, Sc.Sv, y => Sc.feed(Sc.Sv{y, Rr.Gi{inb, size, cin}}, z, lim), Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), r, Equal.sym(Rr.Rd, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr)), Equal.cong(Rr.Gi, Sc.Sv, w => Sc.feed(Sc.Sv{r, w}, z, lim), Rr.Gi{inb, size, cin}, g, Equal.sym(Rr.Gi, g, Rr.Gi{inb, size, cin}, hg)))
                                                                                          Gq1.JSE(K, Sc.feed(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, z, lim), Sc.feed(Sc.Sv{r, g}, z, lim), E, z, out, d, cin, lim, Q, b, 1n+c, res)
