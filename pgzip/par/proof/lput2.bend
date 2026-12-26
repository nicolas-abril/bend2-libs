# The bytes at a region's end (PAR-PLAN.md 10, step 5, part 2): a region's
# bytes are the output's (XSV, from its end's MT or ME: lrs's XA); its
# reader's invariant there (XAX: lacc's AXL / AXF); and BIR: from lput's BI
# at the chain s0 a region is taken over from, BI at the chain it leaves
# (ljr3's snx, whose window and pieces are lhit2's fin's), by lput's FOLD
# along its chunks (lhit2's AR: RC and BYL) and HO at its end; BIO: BI
# is the output a chain's pieces put out (lround's CI.o; fin's chain:
# fco, FCO).
import Base
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wdi.bend as Wi
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gd7.bend as G7
import ../../../gzip-frame/reader.bend as Rr
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr3.bend as Ljr3
import ./lrs.bend as Lrs
import ./lput0.bend as Lp0
import ./lround.bend as Lr
import ./lput.bend as Lput

# A region's bytes are the output's
# ---------------------------------

def MSV(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> Ws.SFX(St.onto(out, []), Lk.lapp(os, G)):
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hTT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      G7.OUTS(out, done, o, o2, hout, os, G, Wi.FSFX(St.onto(o, St.onto(done, [])), Ws.smod(s), Lk.lapp(os, G), Gr.INV.S(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI)))

def ESV(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +p: U32, +done: List<&2, U32>, +D: List<&2, U32>, +tl: List<&2, U32>,
    +me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>) -> Ws.SFX(St.onto(out, []), Lk.lapp(os, G)):
  match me:
    case Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}:
      G7.OUTS(out, done, D, o2, hout, os, G, ([], Equal.sym(List<&2, U32>, Lk.lapp(os, G), St.onto(D, St.onto(done, [])), hD)))

# Exported: the bytes os ++ G at a region's end are the output's
def XSV(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +x: Lg1.Xd, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>,
    +xa: Lrs.XA<K, out, z, I, N, Q, x, G, os, done, D>) -> Ws.SFX(St.onto(out, []), Lk.lapp(os, G)):
  match xa:
    case Lrs.XAL{+t, +pos, +s, +k, +hx, +mt}:
      MSV(K, out, z, I, N, Q, G, os, pos, s, done, D, mt)
    case Lrs.XAE{+t, +pos, +p, +tl, +hx, +me}:
      ESV(K, out, z, I, N, Q, G, os, pos, p, done, D, tl, me)

# Exported: the reader's invariant at a region's end (lacc's AX)
def XAX(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +x: Lg1.Xd, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +total: U32,
    +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +xa: Lrs.XA<K, out, z, I, N, Q, x, G, os, done, D>) -> Lacc.AX<K, out, z, I, N, n, d, Q, lim, e, eof, total, x, os, G, done, D>:
  match xa:
    case Lrs.XAL{+t, +pos, +s, +k, +hx, +mt}:
      Lacc.AXL(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, total, hO, (%h15 : {S.p2(_) == Q : Nat}; hQ), x, t, pos, s, k, hx, mt)
    case Lrs.XAE{+t, +pos, +p, +tl, +hx, +me}:
      Lacc.AXF(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, total, hO, (%h15 : {S.p2(_) == Q : Nat}; hQ), x, t, pos, p, tl, hx, me)

# BI at a region's end
# --------------------

# snx as a record
def SNE(+ta: Arr.D.BT, +bp: U32, +n0: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos0: U32, +D: List<&2, U32>, +tot: U32, +from: U32, +eof0: Bool, +em: U32, +outs: List<&2, La.Om>, +base: U32,
    +x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32)
    -> {La.Sm{Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(Ljr3.xr(x)), n, Hb.rbuf(Ljr3.xr(x)), Hb.rcnt(Ljr3.xr(x)), y, Lacc.xpos(x), Dz, (tot + (Lacc.xpos(x) - C.hist()) : U32), Lacc.xpos(x), eof, C.hist(), Con{La.Om{to, em, (pos0 - em : U32)}, outs}, inb}
        == Ljr3.snx(x, y, Dz, La.Sm{ta, bp, n0, buf, cnt, to, pos0, D, tot, from, eof0, em, outs, base}, eof, z, I, N, n, d, inb) : La.Sm}:
  {==}

# the hand-over at the end
def BIH(+s: La.Sm, -oc: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}, +e1: Nat, +W: List<&2, U32>, +G: List<&2, U32>, +hW: {Pk.lenn(W) == Q : Nat},
    +bi: Lput.BI(s, oc, out, Wb, Lk.lapp(W, G)),
    +x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +os: List<&2, U32>,
    +hb: {Rs.OB(e1, y, os) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +sw: Ws.SFX(os, W), +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)))
    -> Lput.BI(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), oc, out, Wb, Lk.lapp(os, G)):
  match s:
    case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
      %SNE(ta, bp, n0, buf, cnt, to, pos0, D, tot, from, eof0, em, outs, base, x, y, Dz, eof, z, I, N, n, d, inb) : Lput.BI(_, oc, out, Wb, Lk.lapp(os, G))
      Lput.HO(ta, bp, n0, buf, cnt, to, pos0, D, tot, from, eof0, em, outs, base, oc, out, Wb, Lk.lapp(W, G), Q, (%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQw), bi, W, G, {==}, hW, e1, y, os, hb, Lacc.xpos(x), hat, hB, sw, sv,
        Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(Ljr3.xr(x)), n, Hb.rbuf(Ljr3.xr(x)), Hb.rcnt(Ljr3.xr(x)), Dz, (tot + (Lacc.xpos(x) - C.hist()) : U32), Lacc.xpos(x), eof, inb)

# Exported: BI at the chain a region leaves (snx: its window y holds the
# region's os, after it the bytes os ++ G), from BI at the chain s0 it was
# taken from (X0), its chunks (RC, BYL from X0 to W ++ G, |W| = Q), the
# region's window extending W (sw), and the output extending os ++ G
def BIR(+s0: La.Sm, +rs: List<&2, La.Rm>, +s: La.Sm, +c: La.RC<s0, rs, s>, -oc: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}, +e1: Nat,
    +X0: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>, +bi0: Lput.BI(s0, oc, out, Wb, X0), +hW: {Pk.lenn(W) == Q : Nat}, +by: Lp0.BYL(e1, Q, X0, rs, Lk.lapp(W, G)),
    +x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +os: List<&2, U32>,
    +hb: {Rs.OB(e1, y, os) == True{} : Bool}, +hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +sw: Ws.SFX(os, W), +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)))
    -> Lput.BI(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), oc, out, Wb, Lk.lapp(os, G)):
  BIH(s, oc, out, Wb, Q, hw, ehw, hQw, e1, W, G, hW,
    Lput.FOLD(s0, rs, s, c, oc, out, Wb, Q, (%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQw), e1, X0, Lk.lapp(W, G), bi0, by, Ws.sfx.trans(St.onto(out, []), Lk.lapp(os, G), Lk.lapp(W, G), sv, Lp0.SXG(os, W, G, sw))),
    x, y, Dz, eof, z, I, N, n, d, inb, os, hb, hat, hB, sw, sv)

# the next region's bytes before it: os ++ G
def XNX(+Q: Nat, +os: List<&2, U32>, +G: List<&2, U32>) -> {Lk.lapp(Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G)) == Lk.lapp(os, G) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G)), Lk.lapp(Wo.tk(Q, os), Lk.lapp(Wo.dp(Q, os), G)), Lk.lapp(os, G),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, Lk.lapp(Wo.dp(Q, os), G)), Lk.lapp(Wo.tk(Q, os), []), Wo.tk(Q, os), Lk.lapp.nil(Wo.tk(Q, os))), Lh1.TDG(Q, os, G))

# Exported: BI at the next region's X0 (lrun2's rjf: W0 = tk(Q, os) ++ [],
# G0 = dp(Q, os) ++ G)
def BIX(+s: La.Sm, -oc: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +bi: Lput.BI(s, oc, out, Wb, Lk.lapp(os, G)))
    -> Lput.BI(s, oc, out, Wb, Lk.lapp(Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G))):
  %Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G)), Lk.lapp(os, G), XNX(Q, os, G)) : Lput.BI(s, oc, out, Wb, _)
  bi

# The run's end
# -------------

# the chain lhit2's fin leaves, its reader R
def fco(s: La.Sm, out: List<&1, C.Oc>, R: Rr.Rd) -> C.Ch:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      C.Ch{R, C.hist(), Con{C.Oc{Arr.AR.toArr(to), em, (pos - em : U32)}, La.ocs(outs, out)}}

# Exported: fin is fco at inb
def FCO(+s: La.Sm, -out: List<&1, C.Oc>, -R: Rr.Rd, +inb: U32) -> {Lh2.fin(s, out, R, inb) == C.Cb{fco(s, out, R), inb} : C.Cb}:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      {==}

# Exported: BI at a chain is the output its pieces put out (lround's
# CI.o of a chain with that em and pieces, any reader R; at snx, em is
# C.hist() and the pieces lhit2's fin's: fco)
def BIO(+ta: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +D: List<&2, U32>, +tot: U32, +from: U32, +eof: Bool, +em: U32, +outs: List<&2, La.Om>, +base: U32,
    -oc: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +X: List<&2, U32>, -R: Rr.Rd,
    +bi: Lput.BI(La.Sm{ta, bp, n, buf, cnt, to, pos, D, tot, from, eof, em, outs, base}, oc, out, Wb, X)) -> Sigma<&2, &2, List<&2, U32>, G => Lr.CI.o(C.Ch{R, em, La.ocs(outs, oc)}, G, out, Wb)>:
  match bi:
    case (+ey, +b1):
      match b1:
        case (+os2, +b2):
          match b2:
            case (+G2, +b3):
              match b3:
                case (+hb, +b4):
                  match b4:
                    case (+hp, +b5):
                      match b5:
                        case (+he, +b6):
                          match b6:
                            case (+hX, +ou):
                              (G2, ou)
