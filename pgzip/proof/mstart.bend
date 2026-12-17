# Lemma C's member boundary (PAR-PLAN.md 3, C): the first region of a
# member starts like every other one. A member's DEFLATE stream decodes the
# same after any history (law 21's reason: its derivation starts from the
# empty one, and law 4 puts any history in front), so the chain keeps its
# window W of K = 32768 bytes across the boundary: no reset and no padding.
# MSTART: at the stream's first byte b of the input window, start_at's
# snapshot with W as the output window has the restart invariant that ACCS
# (accept), SEGS (redo) and REST take, for a model of the member's blocks,
# with the output W ++ out; and the reader's tail T is the last byte's pad
# bits, the bytes after the stream, then 16 zero bytes.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/cs1.bend as C1
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/proof/cs13.bend as C13
import ./aseg.bend as As
import ./chk.bend as CC
import ./lst.bend as Ls
import ./mem.bend as Mm
import ./pext.bend as Pe
import ./pinv.bend as Pv
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/whuf.bend as Wh

def TKL(+z: List<&2, U32>, +m: Nat, +h: {Nat.is_lt(Pk.lenn(z), m) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, z, m)) == m : Nat}:
  match z m:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+p):
      Arr.C1.Bool.clash.tf({Pk.lenn(List.take(&2, U32, [], 1n+p)) == 1n+p : Nat}, h)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      Equal.cong(Nat, Nat, q => 1n+q, Pk.lenn(List.take(&2, U32, t, p)), p, TKL(t, p, h))

# the reader's bits after the stream: the last byte's pad, the bytes left,
# 16 zero bytes
def tailT(+z: List<&2, U32>, +mb: List<&2, U32>, +n: Nat, +pad: List<&2, Bool>) -> List<&2, Bool>:
  S.app(S.app(pad, S.bbits(List.drop(&2, U32, mb, n))), As.Z16(z))

# Exported: the restart invariant at a member's start, and where its
# stream ends (n bytes, pad bits unused in the last one, then tail)
def MS(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +Q: Nat, +W: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +b: U32, +pos: U32) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Bool>, pad => Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, List<&2, Bool>>, ps =>
  Sigma<&2, &2, {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, _ =>
  Sigma<&2, &2, {tail == List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n) : List<&2, U32>}, _ =>
  Sigma<&2, &2, {Nat.is_lt(S.blen(tailT(z, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n, pad)), 128n) == False{} : Bool}, _ =>
  Ws.INV(0, 16n, z, I, N, eof, tailT(z, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n, pad), Q, St.onto(List.append(&2, U32, W, out), []), [], St.onto(W, []), pos, Ws.SH{As.r0(b, U32.to_nat(b), 0, U32.to_nat((8 - 0 : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), 0n, fs, ps, False{}})>>>>>>>

def MS.go(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hNu: {Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +W: List<&2, U32>, +K: Nat, +hWl: {List.length(&2, U32, W) == K : Nat}, +out: List<&2, U32>, +tail: List<&2, U32>, +b: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +pos: U32, +hpos: {U32.to_nat(pos) == K : Nat}, +n: Nat, +pad: List<&2, Bool>, +hp: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +ht: {tail == List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n) : List<&2, U32>},
    +r: C11.BsTy(0n, Q, W, Sp.bits_of(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), List.append(&2, U32, W, out), pad)) -> MS(z, I, N, eof, Q, W, out, tail, b, pos):
  match r:
    case (+fs, +r1):
      match r1:
        case (+ps, +r2):
          match r2:
            case (+hb0, +r3):
              match r3:
                case (+hps, +r4):
                  match r4:
                    case (+hw, +r5):
                      match r5:
                        case (+hne, +hs):
                          +E = St.encp(fs, ps, 0n)
                          +D2 = S.bbits(List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))
                          +hB = Nt.lelt(1n+U32.to_nat(b), N, Arr.C4.Nat.up(32n, 1n), hbn, hNu)
                          +hle = Nt.LTLE(Nat.add(I, U32.to_nat(b)), Nat.add(I, N), Pk.lenn(z), Ws.LTL(I, U32.to_nat(b), N, hbn), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI))
                          +hge = Arr.BP.lt.succ.flip(Nat.add(I, U32.to_nat(b)), Pk.lenn(z), Nt.lt.succ(Nat.add(I, U32.to_nat(b)), Pk.lenn(z), hle))
                          +hQb = Equal.trans(Nat, S.blen(S.bbits(List.take(&2, U32, z, Nat.add(I, U32.to_nat(b))))), Ta.d8(Pk.lenn(List.take(&2, U32, z, Nat.add(I, U32.to_nat(b))))), Ta.d8(Nat.add(I, U32.to_nat(b))), Ta.blen.bb(List.take(&2, U32, z, Nat.add(I, U32.to_nat(b)))), Equal.cong(Nat, Nat, q => Ta.d8(q), Pk.lenn(List.take(&2, U32, z, Nat.add(I, U32.to_nat(b)))), Nat.add(I, U32.to_nat(b)), TKL(z, Nat.add(I, U32.to_nat(b)), hge)))
                          +hbs = Equal.trans(List<&2, Bool>, S.bbits(List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b)))), S.app(S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), D2), S.app(E, S.app(pad, D2)), C13.bb.td(List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n),
                            Equal.trans(List<&2, Bool>, S.app(S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), D2), S.app(S.app(E, pad), D2), S.app(E, S.app(pad, D2)),
                              Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, D2), S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), S.app(E, pad), Equal.trans(List<&2, Bool>, S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), Sp.bits_of(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), S.app(E, pad), Equal.sym(List<&2, Bool>, Sp.bits_of(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), C1.bo.eq(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))), hb0)),
                              RB.app.assoc(E, pad, D2)))
                          +hT = Wf.RWL(S.blen(tailT(z, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n, pad)), Nat.add(S.blen(S.app(pad, D2)), S.blen(As.Z16(z))), 128n, False{}, Ta.blen.app(S.app(pad, D2), As.Z16(z)), Lk.ge.addl(S.blen(S.app(pad, D2)), S.blen(As.Z16(z)), 128n, {==}))
                          +inv = As.ASTART(0, z, I, N, eof, hzI, b, U32.to_nat(b), {==}, hB, hbn, 0, 0n, {==}, U32.to_nat((8 - 0 : U32)), CC.CN8(0, {==}), S.bbits(List.take(&2, U32, z, Nat.add(I, U32.to_nat(b)))), hQb, [], {==}, S.bbits(List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b)))), C13.bb.td(z, Nat.add(I, U32.to_nat(b))),
                            Q, W, List.append(&2, U32, W, out), S.app(pad, D2), fs, ps, hbs, hps, hw, hne, hs, St.onto(W, []), [], Equal.sym(List<&2, U32>, Lk.lapp(St.onto(W, []), []), St.onto(W, []), Lk.lapp.nil(St.onto(W, []))), pos, Equal.trans(Nat, U32.to_nat(pos), K, Pk.lenn(St.onto(W, [])), hpos, Equal.sym(Nat, Pk.lenn(St.onto(W, [])), K, Pv.OL(W, K, hWl))), {==}, Wh.MW0(Wm.MH{0n, fs, ps}, St.onto(W, []), [], Q, hQ, {==}, Equal.trans(Bool, Dc.wfg(fs, Lk.lapp(St.onto(W, []), []), Q), Dc.wfg(fs, St.onto(W, []), Q), True{}, Equal.cong(List<&2, U32>, Bool, h => Dc.wfg(fs, h, Q), Lk.lapp(St.onto(W, []), []), St.onto(W, []), Lk.lapp.nil(St.onto(W, []))), hw)))
                          (n, (pad, (fs, (ps, (hp, (ht, (hT, inv)))))))

# Exported: a member's first region
def MSTART(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hNu: {Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +W: List<&2, U32>, +K: Nat, +hWl: {List.length(&2, U32, W) == K : Nat}, +out: List<&2, U32>, +tail: List<&2, U32>, +b: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +pos: U32, +hpos: {U32.to_nat(pos) == K : Nat}, +v: Sp.Inflate<List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), out, tail>) -> MS(z, I, N, eof, Q, W, out, tail, b, pos):
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +bits = Sp.bits_of(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))
      +kd = Mm.cast.blocks(W, List.append(&2, U32, W, []), bits, List.append(&2, U32, W, out), pad, Ls.app.nil(W), Pe.blocks.ext0(W, [], bits, out, pad, bl))
      +hal = Equal.trans(Nat, Dc.r8(S.blen(bits)), Dc.r8(S.blen(S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), bits, S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)), C1.bo.eq(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))),
        Equal.trans(Nat, Dc.r8(S.blen(S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)))), Dc.r8(Ta.d8(Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)))), 0n, Equal.cong(Nat, Nat, q => Dc.r8(q), S.blen(S.bbits(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))), Ta.d8(Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))), Ta.blen.bb(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n))), C13.r8.d8(Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, U32.to_nat(b))), n)))))
      MS.go(z, I, N, eof, Q, hQ, hzI, hNu, W, K, hWl, out, tail, b, hbn, pos, hpos, n, pad, hp, ht, C11.blocks.ct(1n+C11.bsz(W, bits, List.append(&2, U32, W, out), pad, kd), 0n, Q, hQ, W, bits, List.append(&2, U32, W, out), pad, hal, kd, Nt.lt.self(C11.bsz(W, bits, List.append(&2, U32, W, out), pad, kd))))
