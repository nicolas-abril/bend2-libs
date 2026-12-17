# A member's data run to its end, into its trailer (laws source_complete /
# source_rejected; gralha-deflate's PROOF-PLAN.md, "Streaming"). gsa's AM
# stops at the stream's end (KL, the model done: SE) with INV over the
# tail TM(pad, A, z) (gsb: the pad bits, the bytes A after the member's
# data, 8 zero bytes). When A is z from byte B and the input window
# starts at or before B, mres's trailer byte rpos - rcnt / 8 is B - I
# (gse's ENDW8): MTL.
import Base
import ./gsb.bend as Gb
import ./gse.bend as Ge
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wmodel.bend as Wm
import ./gsx.bend as Gx
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/wfill.bend as Wf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# (D + 8) bytes' bits: 8 D + 64
def M8(D: Nat) -> {Nat.mul(Nat.add(D, 8n), 8n) == Nat.add(Ta.d8(D), 64n) : Nat}:
  match D:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => Nat.add(8n, x), Nat.mul(Nat.add(p, 8n), 8n), Nat.add(Ta.d8(p), 64n), M8(p))

# TM's 8 zero bytes are 64 bits
def Z64(+z: List<&2, U32>) -> {S.blen(S.bbits(Rd.seg(8n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))) == 64n : Nat}:
  +sg = Rd.seg(8n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n))
  Equal.trans(Nat, S.blen(S.bbits(sg)), Ta.d8(Pk.lenn(sg)), 64n, Ta.blen.bb(sg),
    Equal.cong(Nat, Nat, k => Ta.d8(k), Pk.lenn(sg), 8n, Equal.trans(Nat, Pk.lenn(sg), St.lenb(sg), 8n, Equal.sym(Nat, St.lenb(sg), Pk.lenn(sg), Ta.lenb.lenn(sg)), Dc.seg.len(8n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))))

# TM's length: the pad, then |A| + 8 bytes
def TL(+pad: List<&2, Bool>, +A: List<&2, U32>, +z: List<&2, U32>) -> {S.blen(Gb.TM(pad, A, z)) == Nat.add(S.blen(pad), Nat.mul(Nat.add(Pk.lenn(A), 8n), 8n)) : Nat}:
  +Ab = S.bbits(A)
  +Tz = S.bbits(Rd.seg(8n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))
  +e1 = Equal.trans(Nat, S.blen(S.app(Ab, Tz)), Nat.add(S.blen(Ab), S.blen(Tz)), Nat.add(Ta.d8(Pk.lenn(A)), 64n), Ta.blen.app(Ab, Tz),
    Equal.trans(Nat, Nat.add(S.blen(Ab), S.blen(Tz)), Nat.add(Ta.d8(Pk.lenn(A)), S.blen(Tz)), Nat.add(Ta.d8(Pk.lenn(A)), 64n), Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(Tz)), S.blen(Ab), Ta.d8(Pk.lenn(A)), Ta.blen.bb(A)), Equal.cong(Nat, Nat, x => Nat.add(Ta.d8(Pk.lenn(A)), x), S.blen(Tz), 64n, Z64(z))))
  +e2 = Equal.trans(Nat, S.blen(S.app(Ab, Tz)), Nat.add(Ta.d8(Pk.lenn(A)), 64n), Nat.mul(Nat.add(Pk.lenn(A), 8n), 8n), e1, Equal.sym(Nat, Nat.mul(Nat.add(Pk.lenn(A), 8n), 8n), Nat.add(Ta.d8(Pk.lenn(A)), 64n), M8(Pk.lenn(A))))
  Equal.trans(Nat, S.blen(Gb.TM(pad, A, z)), Nat.add(S.blen(pad), S.blen(S.app(Ab, Tz))), Nat.add(S.blen(pad), Nat.mul(Nat.add(Pk.lenn(A), 8n), 8n)), Ta.blen.app(pad, S.app(Ab, Tz)), Equal.cong(Nat, Nat, x => Nat.add(S.blen(pad), x), S.blen(S.app(Ab, Tz)), Nat.mul(Nat.add(Pk.lenn(A), 8n), 8n), e2))

# B + (|A| + 8) == |z| + 8 for A = z from B
def EB(+z: List<&2, U32>, +B: Nat, +A: List<&2, U32>, +hA: {List.drop(&2, U32, z, B) == A : List<&2, U32>}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}) -> {Nat.add(B, Nat.add(Pk.lenn(A), 8n)) == Nat.add(Pk.lenn(z), 8n) : Nat}:
  +eL = Equal.trans(Nat, Pk.lenn(A), Pk.lenn(List.drop(&2, U32, z, B)), Nat.sub(Pk.lenn(z), B), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), A, List.drop(&2, U32, z, B), Equal.sym(List<&2, U32>, List.drop(&2, U32, z, B), A, hA)), Wp.dlen(z, B))
  +eS = Equal.trans(Nat, Nat.add(B, Pk.lenn(A)), Nat.add(B, Nat.sub(Pk.lenn(z), B)), Pk.lenn(z), Equal.cong(Nat, Nat, x => Nat.add(B, x), Pk.lenn(A), Nat.sub(Pk.lenn(z), B), eL), DM.add_sub(B, Pk.lenn(z), hBz))
  Equal.trans(Nat, Nat.add(B, Nat.add(Pk.lenn(A), 8n)), Nat.add(Nat.add(B, Pk.lenn(A)), 8n), Nat.add(Pk.lenn(z), 8n), Equal.sym(Nat, Nat.add(Nat.add(B, Pk.lenn(A)), 8n), Nat.add(B, Nat.add(Pk.lenn(A), 8n)), Arr.C4.Nat.add_assoc(B, Pk.lenn(A), 8n)),
    Equal.cong(Nat, Nat, x => Nat.add(x, 8n), Nat.add(B, Pk.lenn(A)), Pk.lenn(z), eS))

# Exported: the run ended (SE) with the tail A = z from B, the window
# from I <= B: mres's trailer byte is B - I
def MTL(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, +A: List<&2, U32>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>,
    +inv: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, G, os, pos, Ws.SE{r, o, ps}),
    +B: Nat, +hA: {List.drop(&2, U32, z, B) == A : List<&2, U32>}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, A, z)), 128n) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool})
    -> {U32.to_nat((Hb.rpos(r) - (Hb.rcnt(r) >> 3n) : U32)) == Nat.sub(B, I) : Nat}:
  Ge.ENDW8(z, I, r, Ws.INV.R(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, os, G, pos, Ws.SE{r, o, ps}, inv), Gb.TM(pad, A, z),
    Ws.INV.V(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, os, G, pos, Ws.SE{r, o, ps}, inv),
    B, Nat.add(Pk.lenn(A), 8n), S.blen(pad), hpd, EB(z, B, A, hA, hBz), TL(pad, A, z), hT, hIB)

# INV's last field: the model's output over the history is F
def INV.S(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +h: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {Wm.msem(Ws.smod(s), Lk.lapp(os, G)) == F : List<&2, U32>}:
  match h:
    case (+g, +q):
      match g:
        case (+a0, +g0):
          match g0:
            case (+a1, +g1):
              match g1:
                case (+a2, +g2):
                  match g2:
                    case (+a3, +g3):
                      match g3:
                        case (+a4, +g4):
                          match g4:
                            case (+a5, +g5):
                              g5

# Exported: at the member's end (SE) the output so far D over the history
# H0 is the member's output om (F == onto(om, H0))
def MO(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>,
    +inv: Ws.INV(mfl, 8n, z, I, N, eof, T, Q, F, G, os, pos, Ws.SE{r, o, ps}), +D: List<&2, U32>, +H0: List<&2, U32>, +om: List<&2, U32>, +hF: {F == St.onto(om, H0) : List<&2, U32>}, +hD: {Lk.lapp(os, G) == St.onto(D, H0) : List<&2, U32>})
    -> {D == om : List<&2, U32>}:
  +eS = INV.S(mfl, 8n, z, I, N, eof, T, Q, F, G, os, pos, Ws.SE{r, o, ps}, inv)
  +e = Equal.trans(List<&2, U32>, St.onto(D, H0), Lk.lapp(os, G), St.onto(om, H0), Equal.sym(List<&2, U32>, Lk.lapp(os, G), St.onto(D, H0), hD), Equal.trans(List<&2, U32>, Lk.lapp(os, G), F, St.onto(om, H0), eS, hF))
  Gx.ONTC(D, om, H0, e)
