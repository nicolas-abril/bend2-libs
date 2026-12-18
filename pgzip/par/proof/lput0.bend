# The bytes of a run of chunks (PAR-PLAN.md 10, step 5): PSX, a region's
# window only grows; BYL, the bytes of lac's chunks (Rm), each window
# extending the 32 KiB before it, and BYX, they only grow. lput.bend folds
# lround's PUT along them.
import Base
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lres.bend as Rs
import ./lpk.bend as Lpk

import ./lac.bend as La

# A region's bytes only grow
# --------------------------

# Exported: a region's window os extends the one it started from
def PSX.f(fu: Nat, +os0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +ps: Lg1.PS<os0, done0, D0, ms, os, done, D>, +hf: {Nat.is_lt(Lpk.PSZ(os0, done0, D0, ms, os, done, D, ps), fu) == True{} : Bool}) -> Ws.SFX(os, os0):
  match fu ps:
    case 0n ps:
      Nt.lt0.no(Ws.SFX(os, os0), Lpk.PSZ(os0, done0, D0, ms, os, done, D, ps), hf)
    case 1n+(+u) Lg1.P0{+e1, +e2, +e3, +e4}:
      ([], e2)
    case 1n+(+u) Lg1.PG{+Y, +os1, +Da, +pv, +e2, +e4}:
      Ws.sfx.trans(os, os1, os0, (Y, e2), PSX.f(u, os0, done0, D0, ms, os1, done, Da, pv, hf))
    case 1n+(+u) Lg1.PM{+ms1, +pos, +donea, +o, +pv, +hat, +hob, +e1, +e3, +e4}:
      PSX.f(u, os0, done0, D0, ms1, os, donea, o, pv, hf)

def PSX(+os0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +ps: Lg1.PS<os0, done0, D0, ms, os, done, D>) -> Ws.SFX(os, os0):
  PSX.f(1n+Lpk.PSZ(os0, done0, D0, ms, os, done, D, ps), os0, done0, D0, ms, os, done, D, ps, Nt.lt.self(Lpk.PSZ(os0, done0, D0, ms, os, done, D, ps)))

# rewrites
def SRH(+L: List<&2, U32>, +H: List<&2, U32>, +H2: List<&2, U32>, +e: {H == H2 : List<&2, U32>}, +s: Ws.SFX(L, H)) -> Ws.SFX(L, H2):
  %e : Ws.SFX(L, _)
  s

def NLR(+x: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(x, a) == False{} : Bool}) -> {Nat.is_lt(x, b) == False{} : Bool}:
  %e : {Nat.is_lt(x, _) == False{} : Bool}
  h

# os2 ++ G1 extends W ++ G1 when os2 extends W
def SXG(+os2: List<&2, U32>, +W: List<&2, U32>, +G1: List<&2, U32>, +sw: Ws.SFX(os2, W)) -> Ws.SFX(Lk.lapp(os2, G1), Lk.lapp(W, G1)):
  match sw:
    case (+Y, +eY):
      (Y, Equal.trans(List<&2, U32>, Lk.lapp(os2, G1), Lk.lapp(Lk.lapp(Y, W), G1), Lk.lapp(Y, Lk.lapp(W, G1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G1), os2, Lk.lapp(Y, W), eY), Lk.lapp.assoc(Y, W, G1)))

# A run of chunks
# ---------------

def ry(r: La.Rm) -> Arr.D.BT:
  match r:
    case La.Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      y

def rpos(r: La.Rm) -> U32:
  match r:
    case La.Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      pos

# Exported: the bytes of the chunks rs (latest first) from X0 to X: each
# one's window holds os (BA at depth e), pos = |os|, Q <= |os|, os extends
# the last Q bytes W of the bytes before it, X1 = W ++ G, and after it the
# bytes are os ++ G
def BYL(+e: Nat, +Q: Nat, +X0: List<&2, U32>, +rs: List<&2, La.Rm>, +X: List<&2, U32>) -> Data:
  match rs:
    case Nil{}:
      {X == X0 : List<&2, U32>}
    case Con{+r, +r1}:
      Sigma<&2, &2, List<&2, U32>, X1 => Sigma<&2, &2, BYL(e, Q, X0, r1, X1), _ =>
      Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, List<&2, U32>, W => Sigma<&2, &2, List<&2, U32>, G =>
      Sigma<&2, &2, {Rs.BA(e, ry(r), os) == True{} : Bool}, _ =>
      Sigma<&2, &2, {U32.to_nat(rpos(r)) == Pk.lenn(os) : Nat}, _ =>
      Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, _ =>
      Sigma<&2, &2, {X1 == Lk.lapp(W, G) : List<&2, U32>}, _ =>
      Sigma<&2, &2, {Pk.lenn(W) == Q : Nat}, _ =>
      Sigma<&2, &2, Ws.SFX(os, W), _ =>
      {X == Lk.lapp(os, G) : List<&2, U32>}>>>>>>>>>>>


def BYR(+e: Nat, +Q: Nat, +X0: List<&2, U32>, +rs: List<&2, La.Rm>, +rs2: List<&2, La.Rm>, +X: List<&2, U32>, +h: {rs == rs2 : List<&2, La.Rm>}, +by: BYL(e, Q, X0, rs, X)) -> BYL(e, Q, X0, rs2, X):
  %h : BYL(e, Q, X0, _, X)
  by

# the Sigma's left side rewritten
def SLH(+L: List<&2, U32>, +L2: List<&2, U32>, +H: List<&2, U32>, +e: {L == L2 : List<&2, U32>}, +s: Ws.SFX(L, H)) -> Ws.SFX(L2, H):
  %e : Ws.SFX(_, H)
  s

# Exported: the bytes after the chunks extend the bytes before
def BYX(+e: Nat, +Q: Nat, +X0: List<&2, U32>, rs: List<&2, La.Rm>, +X: List<&2, U32>, +by: BYL(e, Q, X0, rs, X)) -> Ws.SFX(X, X0):
  match rs:
    case Nil{}:
      ([], by)
    case Con{+r, +r1}:
      match by:
        case (+X1, +y1):
          match y1:
            case (+pv, +y2):
              match y2:
                case (+os, +y3):
                  match y3:
                    case (+W, +y4):
                      match y4:
                        case (+G, +y5):
                          match y5:
                            case (+hb, +y6):
                              match y6:
                                case (+hp, +y7):
                                  match y7:
                                    case (+hB, +y8):
                                      match y8:
                                        case (+eW, +y9):
                                          match y9:
                                            case (+hW, +y10):
                                              match y10:
                                                case (+sw, +eX):
                                                  +s1 = SLH(Lk.lapp(os, G), X, X1, Equal.sym(List<&2, U32>, X, Lk.lapp(os, G), eX), SRH(Lk.lapp(os, G), Lk.lapp(W, G), X1, Equal.sym(List<&2, U32>, X1, Lk.lapp(W, G), eW), SXG(os, W, G, sw)))
                                                  Ws.sfx.trans(X, X1, X0, s1, BYX(e, Q, X0, r1, X1, pv))

