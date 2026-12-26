# The decoder's end (PAR-PLAN.md 12, FINI): a chain whose view is the
# input's last (eof, stop 2^32 - 1), done at that stop (lcr2's CRI with
# nothing left: dn), not stk, not RFull, with lwin's CW over the output ob
# and the bytes written Wb: its reader is RDone (RGo would put the bit
# position at 2^32 - 1: PQL; RIn needs eof false; RFull is nfc's; damage is
# not sok in a good run), and run.bend's last puts out the window past em,
# after which the bytes written are ob, reversed (lfi's DNO, lround's PUT).
# No law.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../proof/accs.bend as As2
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lres.bend as Rs
import ./lmove.bend as Lmv
import ./lnfl.bend as Lnf
import ./lhq.bend as Lhq
import ./lwin.bend as Lw
import ./lfi.bend as Lfi

# Arithmetic
# ----------

def PQL.c(+c: Bool, +v: Nat, +e31: Nat, +h31: {e31 == 31n : Nat}, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +bp: U32, +base: U32, +bc: U32, +N: Nat,
    +hBp: {Nat.is_lt(U32.to_nat(bp), 1n+N) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool},
    +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}, +stop: U32, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat},
    +hc: {U32.is_le(stop, (((bp + base) << 3n) - bc : U32)) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +g = U32.to_nat(base)
      +b0 = U32.to_nat(bp)
      +B = Ta.d8(b0)
      +k = U32.to_nat(bc)
      +g8 = Ta.d8(g)
      +s = Nat.add(b0, g)
      +q = (((bp + base) << 3n) - bc : U32)
      +qn = U32.to_nat(q)
      +X = U32.to_nat(((bp + base) << 3n : U32))
      +P = Arr.AR.P2(e31)
      +hbg = Nt.le.lt(s, Nat.add(N, g), Arr.AR.P2(v), Nt.add.le.l(b0, N, g, hBp), hB)
      +ex = Lp.ADV8(v, hv, bp, base, (bp + base : U32), {==}, hbg)
      +hcX = Nt.le.flip(k, X, Nt.le.rwb(k, Nat.add(B, g8), X, Equal.sym(Nat, X, Nat.add(B, g8), ex), Nt.le.trans(k, B, Nat.add(B, g8), Nt.nlt.le(k, B, hsk), Nt.le.addr(B, g8))))
      +eq = Lp.SUBN(bc, ((bp + base) << 3n : U32), hcX)
      +hqX = Nt.le.rwb(qn, Nat.add(k, qn), X, eq, Nt.le.addl(k, qn))
      +eXs = Equal.trans(Nat, X, Nat.add(B, g8), Ta.d8(s), ex, Equal.sym(Nat, Ta.d8(s), Nat.add(B, g8), Ta.d8.add(b0, g)))
      +y = Nat.double(Nat.double(s))
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.double(s), Arr.AR.P2(1n+v)), Nat.is_lt(s, Arr.AR.P2(v)), True{}, Arr.BP.dbl.lt(s, Arr.AR.P2(v)), hbg)
      +hy = Equal.trans(Bool, Nat.is_lt(y, Arr.AR.P2(2n+v)), Nat.is_lt(Nat.double(s), Arr.AR.P2(1n+v)), True{}, Arr.BP.dbl.lt(Nat.double(s), Arr.AR.P2(1n+v)), h1)
      +hv2 = Equal.trans(Bool, Nat.is_lt(2n+v, 1n+e31), Nat.is_lt(2n+v, 32n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(2n+v, 1n+x), e31, 31n, h31), hv)
      +hyP = Nt.lt.le(Arr.AR.P2(2n+v), y, P, hy, Lp.P2LE(2n+v, e31, hv2))
      +hT0 = Equal.trans(Bool, Nat.is_lt(Arr.V.Bit.up(True{}, y), Nat.double(P)), Nat.is_lt(y, P), True{}, Arr.V.Lt.up(y, P, True{}), hyP)
      +hT = Equal.trans(Bool, Nat.is_lt(1n+Ta.d8(s), Nat.double(P)), Nat.is_lt(Arr.V.Bit.up(True{}, y), Nat.double(P)), True{},
        Equal.cong(Nat, Bool, t => Nat.is_lt(t, Nat.double(P)), 1n+Ta.d8(s), Arr.V.Bit.up(True{}, y), Equal.sym(Nat, Arr.V.Bit.up(True{}, y), 1n+Nat.double(y), Arr.V.Bit.up.t(y))), hT0)
      +hS = Lz.ule.nat(stop, q, hc)
      +hS2 = Nt.le.trans(U32.to_nat(stop), qn, X, hS, hqX)
      +hS3 = Nt.le.rwb(U32.to_nat(stop), X, Ta.d8(s), eXs, hS2)
      +h4 = Nt.le.lt(1n+U32.to_nat(stop), 1n+Ta.d8(s), Nat.double(P), hS3, hT)
      +h5 = Equal.trans(Bool, Nat.is_lt(1n+U32.to_nat(stop), 1n+U32.to_nat(stop)), Nat.is_lt(1n+U32.to_nat(stop), Nat.double(P)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(1n+U32.to_nat(stop), x), 1n+U32.to_nat(stop), Nat.double(P), hmx), h4)
      Nt.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+U32.to_nat(stop), 1n+U32.to_nat(stop)), True{}, Equal.sym(Bool, Nat.is_lt(1n+U32.to_nat(stop), 1n+U32.to_nat(stop)), False{}, Pk.lt.irrefl(1n+U32.to_nat(stop))), h5))

# Exported: a bit position (bp + base) 8 - bc with bp <= N, N + base < 2^v,
# 2 + v < 32 and bc <= 8 bp is below the last word stop (stop + 1 == 2^32,
# with 31 as the variable e31 so that the checker never sees 2^32 closed)
def PQL(+v: Nat, +e31: Nat, +h31: {e31 == 31n : Nat}, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +bp: U32, +base: U32, +bc: U32, +N: Nat,
    +hBp: {Nat.is_lt(U32.to_nat(bp), 1n+N) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool},
    +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}, +stop: U32, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat})
    -> {U32.is_le(stop, (((bp + base) << 3n) - bc : U32)) == False{} : Bool}:
  PQL.c(U32.is_le(stop, (((bp + base) << 3n) - bc : U32)), v, e31, h31, hv, bp, base, bc, N, hBp, hB, hsk, stop, hmx, {==})

# ENV's lim + 15 < Bd(e)
def ENV.hl(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q))
    -> {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}:
  match env:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          match b5:
                            case (+a6, +b6):
                              match b6:
                                case (+a7, +b7):
                                  match b7:
                                    case (+a8, +b8):
                                      a8

# A live reader is not done
# -------------------------

# a reader going on, dn at stop 2^32 - 1 or past: absurd
def RGOX(at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool,
    +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32, +stop: U32, +e31: Nat, +h31: {e31 == 31n : Nat}, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat},
    +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool},
    +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop) == True{} : Bool},
    +ra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> {False{} == True{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      +q = (((bp + base) << 3n) - bc : U32)
      +hd = Lhq.DNA(Rr.AMem{seen}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
      +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy))
      +hBp = Lp.AF.RM(K, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, hE, ra)
      +hq = PQL(v, e31, h31, Lp.HY.hv(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), bp, base, bc, N, hBp, Lp.HY.hB(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), hsk, stop, hmx)
      Equal.trans(Bool, False{}, U32.is_le(stop, q), True{}, Equal.sym(Bool, U32.is_le(stop, q), False{}, hq), hd)
    case Rr.ATrl{}:
      Lhq.DNA(Rr.ATrl{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
    case Rr.AHdr{}:
      Lhq.DNA(Rr.AHdr{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
    case Rr.AFirst{}:
      Lhq.DNA(Rr.AFirst{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
    case Rr.AScan{fl, hp}:
      Lhq.DNA(Rr.AScan{fl, hp}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)

# The window put out
# ------------------

# a suffix as long as the list is the list
def SFE(Y: List<&2, U32>, +H: List<&2, U32>, +L: List<&2, U32>, +eY: {L == Lk.lapp(Y, H) : List<&2, U32>}, +hl: {Pk.lenn(H) == Pk.lenn(L) : Nat}) -> {H == L : List<&2, U32>}:
  match Y:
    case Nil{}:
      Equal.sym(List<&2, U32>, L, H, eY)
    case Con{+y, +t}:
      +eL = Equal.trans(Nat, Pk.lenn(L), Pk.lenn(Lk.lapp(Con{y, t}, H)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(H)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), L, Lk.lapp(Con{y, t}, H), eY), Lr.LLEN(Con{y, t}, H))
      +eH = Equal.trans(Nat, Pk.lenn(H), Pk.lenn(L), 1n+Nat.add(Pk.lenn(t), Pk.lenn(H)), hl, eL)
      +h1 = Nt.le.addl(Pk.lenn(t), Pk.lenn(H))
      +h2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(H), Pk.lenn(H)), Nat.is_lt(Pk.lenn(H), 1n+Nat.add(Pk.lenn(t), Pk.lenn(H))), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(Pk.lenn(H), x), Pk.lenn(H), 1n+Nat.add(Pk.lenn(t), Pk.lenn(H)), eH), h1)
      Nt.clash.ft({H == L : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(Pk.lenn(H), Pk.lenn(H)), True{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(H), Pk.lenn(H)), False{}, Pk.lt.irrefl(Pk.lenn(H))), h2))

# Exported: what the end's step gives: its pieces (Od), the bytes written
# after them (newest first) are ob's, reversed
def FN(xs: List<&1, C.Oc>, +Wb: List<&2, U32>, +ob: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, Lp.Od>, l => Sigma<&2, &2, {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, _ =>
  Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), Wt2, Wb), _ => {Wt2 == St.onto(ob, []) : List<&2, U32>}>>>>

def PUTD.o(-o: Array<U32>, +pos: U32, +em: U32, +l: List<&2, Lp.Od>, -oc: List<&1, C.Oc>, +eoc: {oc == Lp.ocd(l) : List<&1, C.Oc>}, +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +e: Nat,
    +os: List<&2, U32>, +pos2: U32, +eo: {o == Arr.AR.toArr(Pk.packr(e, os)) : Array<U32>}, +ep: {pos == pos2 : U32}, +hD: {Lk.lapp(os, G) == St.onto(ob, []) : List<&2, U32>},
    +h: Lr.OUP(0n, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos2 - em : U32)}, Lp.ocd(l)}, ob, Lk.lapp(os, G), Wb))
    -> FN(List.reverse(&1, C.Oc, Con{C.Oc{o, em, (pos - em : U32)}, oc}), Wb, ob):
  match h:
    case (+Wt2, +h1):
      match h1:
        case (+ou, +h2):
          match h2:
            case (+hW, +sw):
              match sw:
                case (+Y, +eY):
                  +hlW = Equal.trans(Nat, Pk.lenn(Wt2), Pk.lenn(Lk.lapp(os, G)), Pk.lenn(St.onto(ob, [])), hW, Equal.cong(List<&2, U32>, Nat, x => Pk.lenn(x), Lk.lapp(os, G), St.onto(ob, []), hD))
                  +ex = Equal.trans(List<&1, C.Oc>, List.reverse(&1, C.Oc, Con{C.Oc{o, em, (pos - em : U32)}, oc}), List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}), List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos2 - em : U32)}, Lp.ocd(l)}),
                    Equal.cong(Array<U32>, List<&1, C.Oc>, x => List.reverse(&1, C.Oc, Con{C.Oc{x, em, (pos - em : U32)}, oc}), o, Arr.AR.toArr(Pk.packr(e, os)), eo),
                    Equal.trans(List<&1, C.Oc>, List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}), List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos2 - em : U32)}, oc}), List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos2 - em : U32)}, Lp.ocd(l)}),
                      Equal.cong(U32, List<&1, C.Oc>, x => List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (x - em : U32)}, oc}), pos, pos2, ep),
                      Equal.cong(List<&1, C.Oc>, List<&1, C.Oc>, x => List.reverse(&1, C.Oc, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos2 - em : U32)}, x}), oc, Lp.ocd(l), eoc)))
                  (Con{Lp.Od{Pk.packr(e, os), em, (pos2 - em : U32)}, l}, (ex,
                    (Wt2, (ou, SFE(Y, Wt2, St.onto(ob, []), eY, hlW)))))

# the window put out after DNO's facts
def PUTD(-o: Array<U32>, +pos: U32, +em: U32, +l: List<&2, Lp.Od>, -oc: List<&1, C.Oc>, +eoc: {oc == Lp.ocd(l) : List<&1, C.Oc>}, +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +e: Nat, +lim: U32,
    +hle: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hce: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hco: Lr.OUP(U32.to_nat(em), oc, ob, G, Wb),
    +os: List<&2, U32>, +pos2: U32, +eo: {o == Arr.AR.toArr(Pk.packr(e, os)) : Array<U32>}, +ep: {pos == pos2 : U32}, +hat: {U32.to_nat(pos2) == Pk.lenn(os) : Nat},
    +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(ob, []) : List<&2, U32>})
    -> FN(List.reverse(&1, C.Oc, Con{C.Oc{o, em, (pos - em : U32)}, oc}), Wb, ob):
  +y = Pk.packr(e, os)
  +hl = Nt.lelt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hO, Nt.lelt(U32.to_nat(lim), Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), Nt.le.addr(U32.to_nat(lim), 15n), hle))
  +hO1 = Nt.lt.le1(Pk.lenn(os), Lk.Bd(e), hl)
  +hb = Rs.OB.mk(e, h2e, y, Pk.packr.perf(e, os), os, hO1, Lmv.BAP(e, os, hO1))
  +ePN = Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pos2), Pk.lenn(os), Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pos2, ep), hat)
  +hE = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), U32.to_nat(em)), Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(em)), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), ePN)), hce)
  PUTD.o(o, pos, em, l, oc, eoc, ob, Wb, G, e, os, pos2, eo, ep, hD,
    Lr.PUT(e, y, os, hb, pos2, em, Lp.ocd(l), G, Lk.lapp(os, G), 0n, ob, Wb, hat, hE, {==}, ([], Equal.sym(List<&2, U32>, Lk.lapp(os, G), St.onto(ob, []), hD)), (%eoc : Lr.OUP(U32.to_nat(em), _, ob, G, Wb); hco)))

# the chain's pieces
def coc(c: C.Ch) -> List<&1, C.Oc>:
  match c:
    case C.Ch{rd, +em, oc}:
      oc

# Exported: what run.bend's last gives: RDone, and the window put out
def GL(l0: Rn.Nx, b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wb: List<&2, U32>, +ob: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, Lp.Od>, l => Sigma<&2, &2, {l0 == Rn.Nx{List.reverse(&1, C.Oc, Lp.ocd(l)), Rn.Pz{C.start(4n), [], b, ll, cf, t16}, Rr.RDone{}} : Rn.Nx}, _ =>
  Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), Wt2, Wb), _ => {Wt2 == St.onto(ob, []) : List<&2, U32>}>>>>

def CLB(+K: R4.Km, +hk: {R4.isok(K) == True{} : Bool}, +eof: Bool, +N: Nat, +lim: U32, -zz: W.Wz, +hs: {Bool.not(R4.isok(K)) == True{} : Bool}) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, Bool.not(R4.isok(K)), True{}, Equal.cong(Bool, Bool, x => Bool.not(x), True{}, R4.isok(K), Equal.sym(Bool, R4.isok(K), True{}, hk)), hs)

# last's result from the window put out
def GLF(-o: Array<U32>, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, -b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wb: List<&2, U32>, +ob: List<&2, U32>,
    +h: FN(List.reverse(&1, C.Oc, Con{C.Oc{o, em, (pos - em : U32)}, oc}), Wb, ob))
    -> GL(Rn.Nx{List.reverse(&1, C.Oc, Con{C.Oc{o, em, (pos - em : U32)}, oc}), Rn.Pz{C.start(4n), [], b, ll, cf, t16}, Rr.RDone{}}, b, ll, cf, t16, Wb, ob):
  match h:
    case (+l, +h1):
      match h1:
        case (+ex, +fo):
          (l, (Equal.cong(List<&1, C.Oc>, Rn.Nx, x => Rn.Nx{x, Rn.Pz{C.start(4n), [], b, ll, cf, t16}, Rr.RDone{}}, List.reverse(&1, C.Oc, Con{C.Oc{o, em, (pos - em : U32)}, oc}), List.reverse(&1, C.Oc, Lp.ocd(l)), ex), fo))

# the window's bytes from DNO
def LDI.d(-at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>,
    +base: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>,
    +hle: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool},
    +ce: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +co: Lr.OUP(U32.to_nat(em), oc, ob, G, Wb), +l: List<&2, Lp.Od>, +hl: {oc == Lp.ocd(l) : List<&1, C.Oc>},
    b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +dn: Lfi.DNO(G, ob, d, z, I, N, n, e, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}))
    -> GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob):
  match dn:
    case (+p2, +d1):
      match d1:
        case (+os, +d2):
          match d2:
            case (+pos2, +d3):
              match d3:
                case (+hzz, +d4):
                  match d4:
                    case (+hat, +d5):
                      match d5:
                        case (+hO, +hD):
                          GLF(o, pos, em, oc, b, ll, cf, t16, Wb, ob,
                            PUTD(o, pos, em, l, oc, hl, ob, Wb, G, e, lim, hle, h2e, ce, co, os, pos2,
                              Equal.cong(W.Wz, Array<U32>, x => As2.fout(x), W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p2, n, Arr.AR.toArr(Pk.packr(e, os)), pos2), hzz),
                              Equal.cong(W.Wz, U32, x => As2.fpos(x), W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p2, n, Arr.AR.toArr(Pk.packr(e, os)), pos2), hzz),
                              hat, hO, hD))

# RDone in a good run: K is KOk
def LDI.k(K: R4.Km, +hk: {R4.isok(K) == True{} : Bool}, at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>,
    +base: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +stop: U32,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +hs: {R4.sok(K, Rr.RDone{}, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}) == True{} : Bool},
    +ra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, Rr.RDone{}, d, z, I, N, n, e, lim, Q, G, ob, m),
    +ce: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +co: Lr.OUP(U32.to_nat(em), oc, ob, G, Wb), +l: List<&2, Lp.Od>, +hl: {oc == Lp.ocd(l) : List<&1, C.Oc>},
    b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat)
    -> GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob):
  match K:
    case R4.KOk{}:
      LDI.d(at, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, d, z, I, N, n, e, lim, ob, Wb, G,
        ENV.hl(z, I, N, n, d, eof, e, lim, Q, Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy)), Lr.CF.h2(P, e, lim, Q, Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy)), ce, co, l, hl, b, ll, cf, t16,
        Lfi.DA(z, ob, d, e, lim, Q, I, N, n, eof, G, Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy)), W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, m, ra, hs))
    case R4.KNo{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), hk)
    case R4.KDm{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), hk)
    case R4.KBad{+n0, +c0, +s0}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), hk)
    case R4.KHc{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), hk)

# the reader's status: RDone (RGo: RGOX; RFull: nf; RIn: eof; damage: isok)
def LDI.s(st: Rr.Rs, +K: R4.Km, +hk: {R4.isok(K) == True{} : Bool}, at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>,
    +base: U32, +stop: U32, +e31: Nat, +h31: {e31 == 31n : Nat}, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat},
    +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +heof: {eof == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +hs: {R4.sok(K, st, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}) == True{} : Bool},
    +ra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, ob, m),
    +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, base), stop) == True{} : Bool},
    +hnf: {Lnf.nf(st) == True{} : Bool}, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool},
    +ce: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +co: Lr.OUP(U32.to_nat(em), oc, ob, G, Wb), +l: List<&2, Lp.Od>, +hl: {oc == Lp.ocd(l) : List<&1, C.Oc>},
    b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat)
    -> GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob):
  match st:
    case Rr.RGo{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), RGOX(at, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, e31, h31, hmx, K, d, z, I, N, n, eof, e, lim, Q, G, ob, m, P, v, hy, hsk, hdn, ra))
    case Rr.RFull{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RFull{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), hnf)
    case Rr.RIn{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RIn{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), Equal.trans(Bool, False{}, Bool.and(Bool.not(eof), R4.wnear(N, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last})), True{},
        Equal.cong(Bool, Bool, x => Bool.and(Bool.not(x), R4.wnear(N, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last})), True{}, eof, Equal.sym(Bool, eof, True{}, heof)), hs))
    case Rr.RDone{}:
      LDI.k(K, hk, at, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, d, z, I, N, n, eof, e, lim, Q, P, v, stop, hy, ob, Wb, G, m, hs, ra, ce, co, l, hl, b, ll, cf, t16)
    case Rr.RBadCrc{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadCrc{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), CLB(K, hk, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, hs))
    case Rr.RBadSize{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadSize{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), CLB(K, hk, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, hs))
    case Rr.RBadData{}:
      Nt.clash.ft(GL(Rn.last(C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RBadData{}}, em, oc}, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), CLB(K, hk, eof, N, lim, W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, hs))

# Exported: run.bend's last at a chain with CI that is done (dn) at the
# input's last view (stop 2^32 - 1, eof) in a good run, not stk, not RFull:
# RDone, and the window past em put out after the bytes written (GL)
def LDI(c: C.Ch, +base: U32, +stop: U32, +e31: Nat, +h31: {e31 == 31n : Nat}, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat}, +K: R4.Km, +hk: {R4.isok(K) == True{} : Bool},
    +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +heof: {eof == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, ob, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool},
    +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}, +l: List<&2, Lp.Od>, +hl: {coc(c) == Lp.ocd(l) : List<&1, C.Oc>},
    b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat)
    -> GL(Rn.last(C.Cb{c, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob):
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n1, +buf, +bc}:
                  match hci:
                    case (+ri, +h2):
                      match ri:
                        case (+heo, +r2):
                          match r2:
                            case (+hs, +ra):
                              match h2:
                                case (+ce, +co):
                                  LDI.s(st, K, hk, at, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, e31, h31, hmx, d, z, I, N, n, eof, heof, e, lim, Q, P, v, hy, ob, Wb, G, m, hs, ra, hdn, hnf, hsk, ce, co, l, hl, b, ll, cf, t16)

def main() -> Unit:
  Unit{}
