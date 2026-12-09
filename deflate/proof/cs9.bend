# SPEC.bend against the proof's model, stored and fixed blocks (PROOF-PLAN.md,
# "SPEC.bend and the model"): a `Block` derivation is a model block b with
# padding p: the block's bits from offset o are encbp of b and p, p is as
# long as the model's pad (the stream is whole bytes), b is well formed
# after the history (the output so far, reversed), and its bytes extend it.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./hfix.bend as Hf
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs4.bend as C4
import ./cs5.bend as C5
import ./cs6.bend as C6
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# the block b (BFINAL fin, at bit offset o) and its padding p
def BTy(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>) -> Data:
  Sigma<&2, &2, St.Blk, b => Sigma<&2, &2, List<&2, Bool>, p => Sigma<&2, &2, {Con{fin, bits} == S.app(St.encbp(fin, o, b, p), rest) : List<&2, Bool>}, _ => Sigma<&2, &2, {St.pok(b, o, p) == True{} : Bool}, _ => Sigma<&2, &2, {Dc.okb(b, St.onto(out, []), P) == True{} : Bool}, _ => {St.bsem(b, St.onto(out, [])) == St.onto(out2, []) : List<&2, U32>}>>>>>

# Bits and numbers
# ----------------

def asc4(+Pd: List<&2, Bool>, +A: List<&2, Bool>, +B: List<&2, Bool>, +C: List<&2, Bool>, +R: List<&2, Bool>) -> {S.app(Pd, S.app(A, S.app(B, S.app(C, R)))) == S.app(S.app(Pd, S.app(A, S.app(B, C))), R) : List<&2, Bool>}:
  Equal.sym(List<&2, Bool>, S.app(S.app(Pd, S.app(A, S.app(B, C))), R), S.app(Pd, S.app(A, S.app(B, S.app(C, R)))),
    Equal.trans(List<&2, Bool>, S.app(S.app(Pd, S.app(A, S.app(B, C))), R), S.app(Pd, S.app(S.app(A, S.app(B, C)), R)), S.app(Pd, S.app(A, S.app(B, S.app(C, R)))), RB.app.assoc(Pd, S.app(A, S.app(B, C)), R),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(Pd, z), S.app(S.app(A, S.app(B, C)), R), S.app(A, S.app(B, S.app(C, R))),
        Equal.trans(List<&2, Bool>, S.app(S.app(A, S.app(B, C)), R), S.app(A, S.app(S.app(B, C), R)), S.app(A, S.app(B, S.app(C, R))), RB.app.assoc(A, S.app(B, C), R),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(A, z), S.app(S.app(B, C), R), S.app(B, S.app(C, R)), RB.app.assoc(B, C, R))))))

# a field's value read back through val
def bits.val(+n: Nat, +bits: List<&2, Bool>, +v: U32, +rest: List<&2, Bool>, +h32: {Nat.is_lt(n, 32n) == True{} : Bool}, +f: Sp.Bits<n, bits, v, rest>) -> {S.val(S.bitsn(n, v)) == U32.to_nat(v) : Nat}:
  match f:
    case Sp.Bits{+ex, +hn, +hb, +hv}:
      +eL = Equal.trans(Nat, S.blen(ex), List.length(&2, Bool, ex), n, Equal.sym(Nat, List.length(&2, Bool, ex), S.blen(ex), C1.len.eq(ex)), hn)
      +hl = Nt.lt.rw(S.blen(ex), n, 32n, eL, h32)
      Equal.trans(Nat, S.val(S.bitsn(n, v)), S.val(ex), U32.to_nat(v), Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.bitsn(n, v), ex, C1.ex.eq(n, ex, v, hn, hv, h32)),
        Equal.trans(Nat, S.val(ex), U32.to_nat(Sp.lsb(ex)), U32.to_nat(v), Equal.sym(Nat, U32.to_nat(Sp.lsb(ex)), S.val(ex), C1.lsb.nat(ex, hl)), Equal.cong(U32, Nat, u => U32.to_nat(u), Sp.lsb(ex), v, hv)))

# r8 is mod 8
def md8(+x: Nat, +q: Nat) -> {Nat.mod.go(Nat.divmod.go(x, 7n, q, 0n)) == Dc.r8(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+y):
      md8(y, 1n+q)

def r8.mod(+x: Nat) -> {Nat.mod(x, 8n) == Dc.r8(x) : Nat}:
  md8(x, 0n)

# a stored block's padding is the model's pad: the stream is whole bytes
# (o + 3 + |pad| + |b2|) and so is what follows the padding (b2)
def al.pad(+o: Nat, +pl: Nat, +bl: Nat, +h: {Dc.r8(Nat.add(o, 3n+Nat.add(pl, bl))) == 0n : Nat}, +hb: {Dc.r8(bl) == 0n : Nat}, +hpl: {Nat.is_lt(pl, 8n) == True{} : Bool}) -> {St.pad(Nat.add(o, 3n)) == pl : Nat}:
  +X = Nat.add(Nat.add(o, 3n), pl)
  +e1 = Equal.trans(Nat, Nat.add(o, 3n+Nat.add(pl, bl)), Nat.add(Nat.add(o, 3n), Nat.add(pl, bl)), Nat.add(bl, X),
    Equal.sym(Nat, Nat.add(Nat.add(o, 3n), Nat.add(pl, bl)), Nat.add(o, Nat.add(3n, Nat.add(pl, bl))), Arr.C4.Nat.add_assoc(o, 3n, Nat.add(pl, bl))),
    Equal.trans(Nat, Nat.add(Nat.add(o, 3n), Nat.add(pl, bl)), Nat.add(X, bl), Nat.add(bl, X), Equal.sym(Nat, Nat.add(X, bl), Nat.add(Nat.add(o, 3n), Nat.add(pl, bl)), Arr.C4.Nat.add_assoc(Nat.add(o, 3n), pl, bl)),
      Nt.add.comm(X, bl)))
  +h1 = Equal.trans(Nat, Dc.r8(X), Dc.r8(Nat.add(Dc.r8(bl), X)), 0n, Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(z, X)), 0n, Dc.r8(bl), Equal.sym(Nat, Dc.r8(bl), 0n, hb)),
    Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(bl), X)), Dc.r8(Nat.add(bl, X)), 0n, Equal.sym(Nat, Dc.r8(Nat.add(bl, X)), Dc.r8(Nat.add(Dc.r8(bl), X)), Dc.r8.add(bl, X)),
      Equal.trans(Nat, Dc.r8(Nat.add(bl, X)), Dc.r8(Nat.add(o, 3n+Nat.add(pl, bl))), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), Nat.add(bl, X), Nat.add(o, 3n+Nat.add(pl, bl)), Equal.sym(Nat, Nat.add(o, 3n+Nat.add(pl, bl)), Nat.add(bl, X), e1)), h)))
  +h2 = Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(Nat.add(o, 3n)), pl)), Dc.r8(X), 0n, Equal.sym(Nat, Dc.r8(X), Dc.r8(Nat.add(Dc.r8(Nat.add(o, 3n)), pl)), Dc.r8.add(Nat.add(o, 3n), pl)), h1)
  Equal.trans(Nat, St.pad(Nat.add(o, 3n)), St.pad(Dc.r8(Nat.add(o, 3n))), pl, Dc.pad.r8(Nat.add(o, 3n)), Dc.pr(Dc.r8(Nat.add(o, 3n)), pl, Dc.r8.lt(Nat.add(o, 3n)), hpl, h2))

# Stored blocks
# -------------

def bok.of(+ys: List<&2, U32>, +h: {Sp.is_bytes(ys) == True{} : Bool}) -> {Dc.bok(ys) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      +hy = Arr.BP.and.l(U32.is_lt(y, 256), Sp.is_bytes(t), h)
      +e = Equal.trans(Bool, U32.is_eq(U32.and(y, 255), y), U32.is_eq(y, y), True{}, Equal.cong(U32, Bool, u => U32.is_eq(u, y), U32.and(y, 255), y, Nt.M255(y, hy)), Nt.ueqr(y))
      Arr.BP.and.mk(U32.is_eq(U32.and(y, 255), y), Dc.bok(t), e, bok.of(t, Arr.BP.and.r(U32.is_lt(y, 256), Sp.is_bytes(t), h)))

def lenb.len(+ys: List<&2, U32>) -> {St.lenb(ys) == List.length(&2, U32, ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, St.lenb(t), List.length(&2, U32, t), lenb.len(t))

def encbp.bs(+fin: Bool, +o: Nat, +ys: List<&2, U32>, +pad: List<&2, Bool>) -> {S.app([fin, False{}, False{}], S.app(pad, S.app(S.bitsn(16n, U32.from_nat(St.lenb(ys))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(ys)), 65535)), S.bbits(ys))))) == St.encbp(fin, o, St.BS{ys}, pad) : List<&2, Bool>}:
  {==}

def stored.bt(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +hal: {Dc.r8(Nat.add(o, S.blen(Con{fin, bits}))) == 0n : Nat},
    +b1: List<&2, Bool>, +t: Sp.Bits<2n, bits, 0, b1>, +pad: List<&2, Bool>, +b2: List<&2, Bool>, +hp: {b1 == List.append(&2, Bool, pad, b2) : List<&2, Bool>}, +hpl: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +ha: {Nat.mod(List.length(&2, Bool, b2), 8n) == 0n : Nat},
    +len: U32, +b3: List<&2, Bool>, +l: Sp.Bits<16n, b2, len, b3>, +nlen: U32, +b4: List<&2, Bool>, +nl: Sp.Bits<16n, b3, nlen, b4>, +hn: {nlen == U32.xor(len, 65535) : U32},
    +ys: List<&2, U32>, +hyb: {Sp.is_bytes(ys) == True{} : Bool}, +hyl: {List.length(&2, U32, ys) == U32.to_nat(len) : Nat}, +hy: {b4 == List.append(&2, Bool, Sp.bits_of(ys), rest) : List<&2, Bool>}, +ho: {out2 == List.append(&2, U32, out, ys) : List<&2, U32>}) -> BTy(fin, o, P, out, bits, out2, rest):
  +n = St.lenb(ys)
  +eN = Equal.trans(Nat, n, List.length(&2, U32, ys), U32.to_nat(len), lenb.len(ys), hyl)
  +eF = Nt.hfl(len, n, Equal.sym(Nat, n, U32.to_nat(len), eN))
  +A = S.bitsn(16n, U32.from_nat(n))
  +B = S.bitsn(16n, U32.xor(U32.from_nat(n), 65535))
  +C = S.bbits(ys)
  +e4 = Equal.trans(List<&2, Bool>, b4, S.app(Sp.bits_of(ys), rest), S.app(C, rest), Equal.trans(List<&2, Bool>, b4, List.append(&2, Bool, Sp.bits_of(ys), rest), S.app(Sp.bits_of(ys), rest), hy, C1.app.eq(Sp.bits_of(ys), rest)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, rest), Sp.bits_of(ys), C, C1.bo.eq(ys)))
  +e3 = Equal.trans(List<&2, Bool>, b3, S.app(S.bitsn(16n, nlen), b4), S.app(B, S.app(C, rest)), C1.B.eq(16n, b3, nlen, b4, {==}, nl),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(16n, nlen), b4), S.app(B, b4), S.app(B, S.app(C, rest)),
      Equal.cong(U32, List<&2, Bool>, u => S.app(S.bitsn(16n, u), b4), nlen, U32.xor(U32.from_nat(n), 65535), Equal.trans(U32, nlen, U32.xor(len, 65535), U32.xor(U32.from_nat(n), 65535), hn, Equal.cong(U32, U32, u => U32.xor(u, 65535), len, U32.from_nat(n), Equal.sym(U32, U32.from_nat(n), len, eF)))),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(B, z), b4, S.app(C, rest), e4)))
  +e2 = Equal.trans(List<&2, Bool>, b2, S.app(S.bitsn(16n, len), b3), S.app(A, S.app(B, S.app(C, rest))), C1.B.eq(16n, b2, len, b3, {==}, l),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(16n, len), b3), S.app(A, b3), S.app(A, S.app(B, S.app(C, rest))),
      Equal.cong(U32, List<&2, Bool>, u => S.app(S.bitsn(16n, u), b3), len, U32.from_nat(n), Equal.sym(U32, U32.from_nat(n), len, eF)),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(A, z), b3, S.app(B, S.app(C, rest)), e3)))
  +e1 = Equal.trans(List<&2, Bool>, b1, S.app(pad, b2), S.app(pad, S.app(A, S.app(B, S.app(C, rest)))), Equal.trans(List<&2, Bool>, b1, List.append(&2, Bool, pad, b2), S.app(pad, b2), hp, C1.app.eq(pad, b2)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(pad, z), b2, S.app(A, S.app(B, S.app(C, rest))), e2))
  +Y = S.app(S.app(pad, S.app(A, S.app(B, C))), rest)
  +e0 = Equal.trans(List<&2, Bool>, bits, S.app(S.bitsn(2n, 0), b1), Con{False{}, Con{False{}, Y}}, C1.B.eq(2n, bits, 0, b1, {==}, t),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{False{}, Con{False{}, z}}, b1, Y, Equal.trans(List<&2, Bool>, b1, S.app(pad, S.app(A, S.app(B, S.app(C, rest)))), Y, e1, asc4(pad, A, B, C, rest))))
  +bp = Equal.trans(List<&2, Bool>, Con{fin, bits}, Con{fin, Con{False{}, Con{False{}, Y}}}, S.app(St.encbp(fin, o, St.BS{ys}, pad), rest), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{fin, z}, bits, Con{False{}, Con{False{}, Y}}, e0),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, rest), S.app([fin, False{}, False{}], S.app(pad, S.app(A, S.app(B, C)))), St.encbp(fin, o, St.BS{ys}, pad), encbp.bs(fin, o, ys, pad)))
  +PL = S.blen(pad)
  +BL = S.blen(b2)
  +eb1 = Equal.trans(Nat, S.blen(b1), S.blen(S.app(pad, b2)), Nat.add(PL, BL), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), b1, S.app(pad, b2), Equal.trans(List<&2, Bool>, b1, List.append(&2, Bool, pad, b2), S.app(pad, b2), hp, C1.app.eq(pad, b2))), Ta.blen.app(pad, b2))
  +ebt = Equal.trans(Nat, S.blen(bits), S.blen(S.app(S.bitsn(2n, 0), b1)), 2n+Nat.add(PL, BL), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), bits, S.app(S.bitsn(2n, 0), b1), C1.B.eq(2n, bits, 0, b1, {==}, t)),
    Equal.cong(Nat, Nat, z => 2n+z, S.blen(b1), Nat.add(PL, BL), eb1))
  +hal2 = Equal.trans(Nat, Dc.r8(Nat.add(o, 3n+Nat.add(PL, BL))), Dc.r8(Nat.add(o, S.blen(Con{fin, bits}))), 0n, Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(o, 1n+z)), 2n+Nat.add(PL, BL), S.blen(bits), Equal.sym(Nat, S.blen(bits), 2n+Nat.add(PL, BL), ebt)), hal)
  +hbl = Equal.trans(Nat, Dc.r8(BL), Nat.mod(List.length(&2, Bool, b2), 8n), 0n, Equal.trans(Nat, Dc.r8(BL), Dc.r8(List.length(&2, Bool, b2)), Nat.mod(List.length(&2, Bool, b2), 8n), Equal.cong(Nat, Nat, z => Dc.r8(z), BL, List.length(&2, Bool, b2), Equal.sym(Nat, List.length(&2, Bool, b2), BL, C1.len.eq(b2))), Equal.sym(Nat, Nat.mod(List.length(&2, Bool, b2), 8n), Dc.r8(List.length(&2, Bool, b2)), r8.mod(List.length(&2, Bool, b2)))), ha)
  +hpl2 = Nt.lt.rw(PL, List.length(&2, Bool, pad), 8n, Equal.sym(Nat, List.length(&2, Bool, pad), PL, C1.len.eq(pad)), hpl)
  +epd = al.pad(o, PL, BL, hal2, hbl, hpl2)
  +pk = Equal.trans(Bool, Nat.is_eq(PL, St.pad(Nat.add(o, 3n))), Nat.is_eq(PL, PL), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(PL, z), St.pad(Nat.add(o, 3n)), PL, epd), Pk.eq.refl(PL))
  +ev = Equal.trans(Nat, S.val(A), S.val(S.bitsn(16n, len)), n, Equal.cong(U32, Nat, u => S.val(S.bitsn(16n, u)), U32.from_nat(n), len, eF),
    Equal.trans(Nat, S.val(S.bitsn(16n, len)), U32.to_nat(len), n, bits.val(16n, b2, len, b3, {==}, l), Equal.sym(Nat, n, U32.to_nat(len), eN)))
  +ok0 = Arr.BP.and.mk(Dc.bok(ys), Nat.is_eq(S.val(A), n), bok.of(ys, hyb), Equal.trans(Bool, Nat.is_eq(S.val(A), n), Nat.is_eq(n, n), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, n), S.val(A), n, ev), Pk.eq.refl(n)))
  +sm = Equal.sym(List<&2, U32>, St.onto(out2, []), St.onto(ys, St.onto(out, [])), Equal.trans(List<&2, U32>, St.onto(out2, []), St.onto(List.append(&2, U32, out, ys), []), St.onto(ys, St.onto(out, [])), Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(z, []), out2, List.append(&2, U32, out, ys), ho), C5.onto.app(out, ys, [])))
  +ok = Arr.BP.and.mk(Dc.okc(St.BS{ys}, St.onto(out, []), P), True{}, ok0, {==})
  (St.BS{ys}, (pad, (bp, (pk, (ok, sm)))))

# Fixed blocks
# ------------

def fixed.go(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +t: Sp.Bits<2n, bits, 1, b1>, +r: C6.CT(St.fixlit(), St.fixdst(), out, b1, out2, rest)) -> BTy(fin, o, P, out, bits, out2, rest):
  match r:
    case (+ts, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hs, +hz):
                  +E = St.encts(St.fixlit(), St.fixdst(), ts)
                  +e0 = Equal.trans(List<&2, Bool>, bits, S.app(S.bitsn(2n, 1), b1), Con{True{}, Con{False{}, S.app(E, rest)}}, C1.B.eq(2n, bits, 1, b1, {==}, t),
                    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{True{}, Con{False{}, z}}, b1, S.app(E, rest), hb))
                  +bp = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{fin, z}, bits, Con{True{}, Con{False{}, S.app(E, rest)}}, e0)
                  (St.BF{ts}, ([], (bp, ({==}, (Arr.BP.and.mk(Dc.okc(St.BF{ts}, St.onto(out, []), P), St.tsx(ts), hw, hz), Equal.sym(List<&2, U32>, St.onto(out2, []), St.tsem(ts, St.onto(out, [])), hs))))))

def fixed.bt(+fin: Bool, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +b1: List<&2, Bool>, +t: Sp.Bits<2n, bits, 1, b1>, +k: Sp.Codes<Sp.FIXED_LL(), Sp.FIXED_DL(), out, b1, out2, rest>) -> BTy(fin, o, P, out, bits, out2, rest):
  +hv1 = Equal.trans(Bool, S.hvalid(Hl.mt(Sp.FIXED_LL()), P), S.hvalid(St.fixlit(), P), True{}, Equal.cong(List<&2, Nat>, Bool, l => S.hvalid(l, P), Hl.mt(Sp.FIXED_LL()), St.fixlit(), C4.fix.ll()), Hf.FL.valid(P, eP))
  +hv2 = C2.cok(Sp.FIXED_DL(), P, eP, {==}, {==})
  +F = C6.csz(Sp.FIXED_LL(), Sp.FIXED_DL(), out, b1, out2, rest, k)
  fixed.go(fin, o, P, out, bits, out2, rest, b1, t, C6.codes.ct(1n+F, Sp.FIXED_LL(), Sp.FIXED_DL(), St.fixlit(), St.fixdst(), C4.fix.ll(), C4.fix.dv(), P, eP, hv1, {==}, hv2, {==}, out, b1, out2, rest, k, Nt.lt.self(F)))
