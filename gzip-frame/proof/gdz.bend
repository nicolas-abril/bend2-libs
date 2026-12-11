# The drive's first fuel bound (law source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"): a Gzip's output is at most qm(Q, |z|) bytes
# (deflate's wratio RAT per member: at most 2064 bytes per input byte of
# its compressed data, summed over the members). Hand-written.
# MRX: a member's output plus qm(Q, |tl|) is at most qm(Q, |Y|);
# GRAT: by induction on the members (fuel f above |Y|, as gzwd's GZB).
import Base
import ../SPEC.bend as G
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wlim.bend as Wl
import ../../deflate/proof/wratio.bend as Wr2
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/proof/topa.bend as Ta
import ./gsn.bend as Gn
import ./gsj.bend as Gj
import ./gch4.bend as Gh4
import ./gzw9.bend as W9
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# |onto(o, [])| == |o|
def ONL(+o: List<&2, U32>) -> {Pk.lenn(St.onto(o, [])) == Pk.lenn(o) : Nat}:
  Equal.trans(Nat, Pk.lenn(St.onto(o, [])), Nat.add(St.lenb(o), 0n), Pk.lenn(o), Ta.onto.len(o, []), Equal.trans(Nat, Nat.add(St.lenb(o), 0n), St.lenb(o), Pk.lenn(o), Arr.C4.Nat.add_zero(St.lenb(o)), Ta.lenb.lenn(o)))

# Exported: a member's output, plus qm(Q, |tl|), is at most qm(Q, |Y|)
def MRX(+Y: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, mx: Gn.MX<Y, o, tl, Q>) -> {Nat.is_lt(Nat.add(Pk.lenn(o), Wc.qm(Q, Pk.lenn(tl))), 1n+Wc.qm(Q, Pk.lenn(Y))) == True{} : Bool}:
  match mx:
    case Gn.MX{+flg, +m0, +m1, +m2, +m3, +xfl, +osb, +ex, +nm, +cm, +c16, +rest, +hY, +hfb, +hbx, +hbn, +hbc, +hx, +hnm, +hcm, +h16, +n0, +pad, +hpd, +fs, +ps, +hz0, +hps, +hwf, +hne, +hsem, +hob, +htl, +hbm, +hb16, +hf32}:
      +tk = List.take(&2, U32, rest, n0)
      +dr = List.drop(&2, U32, rest, n0)
      +T = Pk.lenn(tk)
      +Ltl = Pk.lenn(tl)
      +Lyy = Pk.lenn(Y)
      +T8 = Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o)))
      +a1 = Wr2.RAT(rest, o, n0, pad, fs, ps, hz0, Q, hQ, hwf, hsem, T, Nt.le.refl(T))
      +a2 = Nt.le.rw(Pk.lenn(o), Pk.lenn(St.onto(o, [])), Wc.qm(Q, T), Equal.sym(Nat, Pk.lenn(St.onto(o, [])), Pk.lenn(o), ONL(o)), a1)
      +b1 = Nt.le.rwb(Ltl, Nat.add(Pk.lenn(T8), Ltl), Pk.lenn(dr), Equal.sym(Nat, Pk.lenn(dr), Nat.add(Pk.lenn(T8), Ltl), Lk.lenx(dr, T8, tl, htl)), Nt.le.addl(Pk.lenn(T8), Ltl))
      +b2 = Nt.le.rwb(Nat.add(T, Ltl), Nat.add(T, Pk.lenn(dr)), Pk.lenn(rest), Wt.TKD(rest, n0), Nt.add.le.r(T, Ltl, Pk.lenn(dr), b1))
      +H = Pk.lenn(Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16))
      +eR = Gn.DRS(Y, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY)
      +b3 = Nt.le.rwb(Pk.lenn(rest), Nat.add(Pk.lenn(List.take(&2, U32, Y, H)), Pk.lenn(List.drop(&2, U32, Y, H))), Lyy, Wt.TKD(Y, H),
        Nt.le.rw(Pk.lenn(rest), Pk.lenn(List.drop(&2, U32, Y, H)), Nat.add(Pk.lenn(List.take(&2, U32, Y, H)), Pk.lenn(List.drop(&2, U32, Y, H))), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), rest, List.drop(&2, U32, Y, H), Equal.sym(List<&2, U32>, List.drop(&2, U32, Y, H), rest, eR)), Nt.le.addl(Pk.lenn(List.take(&2, U32, Y, H)), Pk.lenn(List.drop(&2, U32, Y, H)))))
      +b4 = Nt.le.trans(Nat.add(T, Ltl), Pk.lenn(rest), Lyy, b2, b3)
      +c1 = Wc.QMM(Q, Nat.add(T, Ltl), Lyy, b4)
      +c2 = Nt.le.rw(Nat.add(Wc.qm(Q, T), Wc.qm(Q, Ltl)), Wc.qm(Q, Nat.add(T, Ltl)), Wc.qm(Q, Lyy), Equal.sym(Nat, Wc.qm(Q, Nat.add(T, Ltl)), Nat.add(Wc.qm(Q, T), Wc.qm(Q, Ltl)), Wl.QADD(Q, T, Ltl)), c1)
      Nt.le.trans(Nat.add(Pk.lenn(o), Wc.qm(Q, Ltl)), Nat.add(Wc.qm(Q, T), Wc.qm(Q, Ltl)), Wc.qm(Q, Lyy), Nt.add.le.l(Pk.lenn(o), Wc.qm(Q, T), Wc.qm(Q, Ltl), a2), c2)

# Exported: a Gzip's output is at most qm(Q, |Y|) bytes
def GRAT(+f: Nat, +Y: List<&2, U32>, +o: List<&2, U32>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hf: {Nat.is_lt(Pk.lenn(Y), f) == True{} : Bool}, v: G.Gzip<Y, o>) -> {Nat.is_lt(Pk.lenn(o), 1n+Wc.qm(Q, Pk.lenn(Y))) == True{} : Bool}:
  match f:
    case 0n:
      Nt.lt0.no({Nat.is_lt(Pk.lenn(o), 1n+Wc.qm(Q, Pk.lenn(Y))) == True{} : Bool}, Pk.lenn(Y), hf)
    case 1n+f1:
      match v:
        case G.One{+m}:
          +r = MRX(Y, o, [], Q, hQ, Gn.MXT(Y, o, [], Q, hQ, m))
          Nt.le.rw(Pk.lenn(o), Nat.add(Pk.lenn(o), 0n), Wc.qm(Q, Pk.lenn(Y)), Equal.sym(Nat, Nat.add(Pk.lenn(o), 0n), Pk.lenn(o), Arr.C4.Nat.add_zero(Pk.lenn(o))), r)
        case G.Many{+o1, +rest, +m, +o2, +k, +ho}:
          +r = MRX(Y, o1, rest, Q, hQ, Gn.MXT(Y, o1, rest, Q, hQ, m))
          +ih = GRAT(f1, rest, o2, Q, hQ, Nt.lt.le(Pk.lenn(Y), Pk.lenn(rest), f1, W9.MSZ(Y, o1, rest, m), hf), k)
          +s = Nt.le.trans(Nat.add(Pk.lenn(o1), Pk.lenn(o2)), Nat.add(Pk.lenn(o1), Wc.qm(Q, Pk.lenn(rest))), Wc.qm(Q, Pk.lenn(Y)), Nt.add.le.r(Pk.lenn(o1), Pk.lenn(o2), Wc.qm(Q, Pk.lenn(rest)), ih), r)
          +eo = Equal.trans(Nat, Pk.lenn(o), Pk.lenn(BL.app(o1, o2)), Nat.add(Pk.lenn(o1), Pk.lenn(o2)),
            Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), o, BL.app(o1, o2), Equal.trans(List<&2, U32>, o, List.append(&2, U32, o1, o2), BL.app(o1, o2), ho, Gh4.LA(o1, o2))),
            Lk.lenn.app(o1, o2))
          Nt.le.rw(Pk.lenn(o), Nat.add(Pk.lenn(o1), Pk.lenn(o2)), Wc.qm(Q, Pk.lenn(Y)), eo, s)
