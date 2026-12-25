# Soundness (S6, xgs 4): gq1.bend with gwp's PT (gen_gw.py; do not edit).
# JS (no base, moves or output bound), JND, JNG, JNI; d < 29.
import Base
import ../reader.bend as Rr
import ../sched.bend as Sc
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hfix.bend as Hx
import ../../deflate/proof/wtop.bend as Wt
import ../../u64/u64.bend as U64
import ./gs4.bend as R4
import ./gs0.bend as G0
import ./gsc.bend as Gc
import ./gd1.bend as Gq
import ./gd9.bend as G9
import ./gds.bend as Gs
import ./gdt.bend as Gt
import ./gwp.bend as Gp
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: the state's invariant for an input window of 2^d words (cin
# bytes), output windows of 2^18 words decoded below lim, history Q;
# reached with base b in c moves (gp1's PT)
def JS(+K: R4.Km, v: Sc.Sv, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +b: U64.U64, +c: Nat) -> Data:
  match v:
    case Sc.Sv{r, g}:
      Sigma<&2, &2, Nat, k => Sigma<&2, &2, Gq.RX, x => Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, I => Sigma<&2, &2, Nat, N => Sigma<&2, &2, U32, n => Sigma<&2, &2, Bool, eof => Sigma<&2, &2, U64.U64, inb => Sigma<&2, &2, U64.U64, size => Sigma<&2, &2, List<&2, U32>, G => Sigma<&2, &2, {r == Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim) : Rr.Rd}, _ => Sigma<&2, &2, {g == Rr.Gi{inb, size, cin} : Rr.Gi}, _ => Sigma<&2, &2, R4.RI(K, Gq.mk(x, d, z, I, N, n, 18n), d, z, I, N, n, eof, 18n, lim, Q, G, out, m), _ => Sigma<&2, &2, {Nat.is_lt(m, k) == True{} : Bool}, _ => Sigma<&2, &2, {U32.to_nat(n) == N : Nat}, _ => Sigma<&2, &2, {U64.to_nat(inb) == I : Nat}, _ => Sigma<&2, &2, {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, _ => Sigma<&2, &2, {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, _ => Sigma<&2, &2, {Bool.or(eof, Nat.is_lt(1056n, N)) == True{} : Bool}, _ => Gp.PT(cin, d, b, c, out, I, N, G, eof)>>>>>>>>>>>>>>>>>>>>>

# a stop the invariant allows is not RDone in a damage mode
def NDS(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, zz: Wn.Wz, +hs: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}) -> {Sc.is_done(st) == False{} : Bool}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      {==}
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      +X = Bool.and(eof, R4.wend(N, zz))
      Arr.C1.Bool.clash.ft({Sc.is_done(Rr.RDone{}) == False{} : Bool}, Equal.trans(Bool, False{}, Bool.and(R4.isok(K), X), True{}, Equal.cong(Bool, Bool, b => Bool.and(b, X), False{}, R4.isok(K), Equal.sym(Bool, R4.isok(K), False{}, hk)), hs))
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}

# go's stop (gs0's GR) is not done in a damage mode
def ND(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, r: Rr.Rd, +g: Rr.Gi, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, h: G0.GR(K, r, d, z, I, N, n, eof, e, lim, Q, G, out)) -> {Sc.done(Sc.Sv{r, g}) == False{} : Bool}:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match h:
        case (+m2, q):
          match q:
            case (ri, +hng):
              match ri:
                case (+he, q2):
                  match q2:
                    case (+hs, +ra):
                      NDS(K, hk, st, eof, N, lim, zz, hs)

# go's stop is never RGo
def NG(-T: Type, +K: R4.Km, r: Rr.Rd, +g: Rr.Gi, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, h: G0.GR(K, r, d, z, I, N, n, eof, e, lim, Q, G, out), +hf: {Sc.status(Sc.Sv{r, g}) == Rr.RGo{} : Rr.Rs}) -> T:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match h:
        case (+m2, q):
          match q:
            case (+ri, +hng):
              Arr.C1.Bool.clash.ft(T, Equal.trans(Bool, False{}, G0.ngo(st), True{}, Equal.cong(Rr.Rs, Bool, s => G0.ngo(s), Rr.RGo{}, st, Equal.sym(Rr.Rs, st, Rr.RGo{}, hf)), hng))

# Exported: J's end: in a damage mode the state is not done
def JND(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, v: Sc.Sv, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +b: U64.U64, +c: Nat, js: JS(K, v, z, out, d, cin, lim, Q, b, c))
    -> {Sc.done(v) == False{} : Bool}:
  match v:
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
                                                                                          +hd29 = h28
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
                                                                                          +nd = ND(K, hk, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, d, z, I, N, n, eof, 18n, lim, Q, G, out, gr)
                                                                                          Equal.trans(Bool, Sc.done(Sc.Sv{r, g}), Sc.done(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}), False{}, Equal.cong(Rr.Rd, Bool, y => Sc.done(Sc.Sv{y, g}), r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr), nd)

# Exported: a state J holds of never asks to yield (go ran to a stop)
def JNG(-T: Type, +K: R4.Km, v: Sc.Sv, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +b: U64.U64, +c: Nat, js: JS(K, v, z, out, d, cin, lim, Q, b, c), +hf: {Sc.status(v) == Rr.RGo{} : Rr.Rs})
    -> T:
  match v:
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
                                                                                          +hd29 = h28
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
                                                                                          +hf2 = Equal.trans(Rr.Rs, Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}), Sc.status(Sc.Sv{r, g}), Rr.RGo{}, Equal.cong(Rr.Rd, Rr.Rs, y => Sc.status(Sc.Sv{y, g}), Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), r, Equal.sym(Rr.Rd, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr)), hf)
                                                                                          NG(T, K, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, d, z, I, N, n, eof, 18n, lim, Q, G, out, gr, hf2)

# Exported: JS moved along an equation of states
def JSE(+K: R4.Km, -a: Sc.Sv, -b: Sc.Sv, +e: {a == b : Sc.Sv}, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +bb: U64.U64, +cc: Nat, h: JS(K, a, z, out, d, cin, lim, Q, bb, cc)) -> JS(K, b, z, out, d, cin, lim, Q, bb, cc):
  %e : JS(K, _, z, out, d, cin, lim, Q, bb, cc)
  h

# PT's eof when the second mode does not hold
def EOFM(eof: Bool, -M: Bool, +hP: {Bool.or(eof, M) == True{} : Bool}, +hM: {M == False{} : Bool}) -> {eof == True{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, M, True{}, Equal.sym(Bool, M, False{}, hM), hP))

# a stop asking for input is not at the input's end
def NIS(-T: Type, +K: R4.Km, -st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: Wn.Wz, +hs: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}, +hf: {st == Rr.RIn{} : Rr.Rs}, +he: {eof == True{} : Bool}) -> T:
  +h1 = Equal.trans(Bool, R4.sok(K, Rr.RIn{}, eof, N, lim, zz), R4.sok(K, st, eof, N, lim, zz), True{}, Equal.cong(Rr.Rs, Bool, s => R4.sok(K, s, eof, N, lim, zz), Rr.RIn{}, st, Equal.sym(Rr.Rs, st, Rr.RIn{}, hf)), hs)
  +h2 = Equal.trans(Bool, R4.sok(K, Rr.RIn{}, True{}, N, lim, zz), R4.sok(K, Rr.RIn{}, eof, N, lim, zz), True{}, Equal.cong(Bool, Bool, e => R4.sok(K, Rr.RIn{}, e, N, lim, zz), True{}, eof, Equal.sym(Bool, eof, True{}, he)), h1)
  Arr.C1.Bool.clash.ft(T, h2)

# go's stop (gs0's GR) asking for input: not at the input's end
def NI(-T: Type, +K: R4.Km, r: Rr.Rd, +g: Rr.Gi, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, h: G0.GR(K, r, d, z, I, N, n, eof, e, lim, Q, G, out), +hf: {Sc.status(Sc.Sv{r, g}) == Rr.RIn{} : Rr.Rs}, +he: {eof == True{} : Bool}) -> T:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match h:
        case (+m2, q):
          match q:
            case (ri, +hng):
              match ri:
                case (+he2, q2):
                  match q2:
                    case (+hs, +ra):
                      NIS(T, K, st, eof, N, lim, zz, hs, hf, he)

# Exported: nor asks for input at the input's end (PT: eof, not the
# second mode)
def JNI(-T: Type, +K: R4.Km, v: Sc.Sv, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +h28: {Nat.is_lt(d, 29n) == True{} : Bool}, +hl: {Rr.out_lim() == lim : U32}, +b: U64.U64, +c: Nat, js: JS(K, v, z, out, d, cin, lim, Q, b, c), +hf: {Sc.status(v) == Rr.RIn{} : Rr.Rs}, +hM: {Gp.M1(cin, d) == False{} : Bool})
    -> T:
  match v:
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
                                                                                          +hd29 = h28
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
                                                                                          +hf2 = Equal.trans(Rr.Rs, Sc.status(Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g}), Sc.status(Sc.Sv{r, g}), Rr.RIn{}, Equal.cong(Rr.Rd, Rr.Rs, y => Sc.status(Sc.Sv{y, g}), Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), r, Equal.sym(Rr.Rd, r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), hr)), hf)
                                                                                          NI(T, K, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, d, z, I, N, n, eof, 18n, lim, Q, G, out, gr, hf2, EOFM(eof, Gp.M1(cin, d), hP, hM))
