# SPEC.bend against the proof's model, streams (PROOF-PLAN.md, "SPEC.bend
# and the model"): a `Blocks` derivation from bit offset o is a model stream
# fs with paddings ps: its bits are encp of them, each stored padding is as
# long as the model's pad, fs is well formed after the history (the output
# so far, reversed), nonempty, and its bytes extend the history. And what a
# `Blocks` derivation writes is bytes, if what came before it is.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./cs1.bend as C1
import ./cs6.bend as C6
import ./cs9.bend as C9
import ./cs10.bend as C10
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# One block
# ---------

def block.bt(+fin: Bool, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +hal: {Dc.r8(Nat.add(o, S.blen(Con{fin, bits}))) == 0n : Nat}, +blk: Sp.Block<out, bits, out2, rest>) -> C9.BTy(fin, o, P, out, bits, out2, rest):
  match blk:
    case Sp.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      C9.stored.bt(fin, o, P, out, bits, out2, rest, hal, b1, t, pad, b2, hp, hpl, ha, len, b3, l, nlen, b4, nl, hn, ys, hyb, hyl, hy, ho)
    case Sp.Fixed{+b1, +t, +k}:
      C9.fixed.bt(fin, o, P, eP, out, bits, out2, rest, b1, t, k)
    case Sp.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      C10.dyn.bt(fin, o, P, eP, out, bits, out2, rest, b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, k)

# a block's bits are as long with its padding as with enc's zeros
def encbp.len(+fin: Bool, +o: Nat, +b: St.Blk, +p: List<&2, Bool>, +hp: {St.pok(b, o, p) == True{} : Bool}) -> {S.blen(St.encbp(fin, o, b, p)) == S.blen(St.encb(fin, o, b)) : Nat}:
  match b:
    case St.BS{+bs}:
      +n = St.lenb(bs)
      +R = S.app(S.bitsn(16n, U32.from_nat(n)), S.app(S.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), S.bbits(bs)))
      +Z = S.zeros(St.pad(Nat.add(o, 3n)))
      +ep = Equal.trans(Nat, S.blen(p), St.pad(Nat.add(o, 3n)), S.blen(Z), Pk.eq.true(S.blen(p), St.pad(Nat.add(o, 3n)), hp), Equal.sym(Nat, S.blen(Z), St.pad(Nat.add(o, 3n)), RB.zeros.len(St.pad(Nat.add(o, 3n)))))
      Equal.cong(Nat, Nat, z => 3n+z, S.blen(S.app(p, R)), S.blen(S.app(Z, R)),
        Equal.trans(Nat, S.blen(S.app(p, R)), Nat.add(S.blen(p), S.blen(R)), S.blen(S.app(Z, R)), RB.app.len(p, R),
          Equal.trans(Nat, Nat.add(S.blen(p), S.blen(R)), Nat.add(S.blen(Z), S.blen(R)), S.blen(S.app(Z, R)), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(R)), S.blen(p), S.blen(Z), ep), Equal.sym(Nat, S.blen(S.app(Z, R)), Nat.add(S.blen(Z), S.blen(R)), RB.app.len(Z, R)))))
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# Blocks
# ------

def BsTy(+o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, List<&2, Bool>>, ps => Sigma<&2, &2, {bits == S.app(St.encp(fs, ps, o), rest) : List<&2, Bool>}, _ => Sigma<&2, &2, {St.padsok(fs, ps, o) == True{} : Bool}, _ => Sigma<&2, &2, {Dc.wfg(fs, St.onto(out, []), P) == True{} : Bool}, _ => Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ => {St.sem(fs, St.onto(out, [])) == St.onto(out2, []) : List<&2, U32>}>>>>>>

def bsz(-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, kd: Sp.Blocks<out, bits, out2, rest>) -> Nat:
  match kd:
    case Sp.Last{+b1, +f, +blk}:
      0n
    case Sp.More{+b1, +f, +mid, +b2, +blk, +k}:
      1n+bsz(mid, b2, out2, rest, k)

def last.bs(+o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +eb: {bits == Con{True{}, b1} : List<&2, Bool>}, +r: C9.BTy(True{}, o, P, out, b1, out2, rest)) -> BsTy(o, P, out, bits, out2, rest):
  match r:
    case (+b, r1):
      match r1:
        case (+p, r2):
          match r2:
            case (+hb, r3):
              match r3:
                case (+hpk, r4):
                  match r4:
                    case (+hok, +hsm):
                      +E = St.encbp(True{}, o, b, p)
                      +bp = Equal.trans(List<&2, Bool>, bits, Con{True{}, b1}, S.app(S.app(E, []), rest), eb,
                        Equal.trans(List<&2, Bool>, Con{True{}, b1}, S.app(E, rest), S.app(S.app(E, []), rest), hb,
                          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, rest), E, S.app(E, []), Equal.sym(List<&2, Bool>, S.app(E, []), E, RB.app.nil(E)))))
                      +pk = Arr.BP.and.mk(St.pok(b, o, p), True{}, hpk, {==})
                      +wk = Arr.BP.and.mk(Dc.okb(b, St.onto(out, []), P), Bool.and(Dc.beq(True{}, Dc.isnilF([])), Dc.wfg([], St.bsem(b, St.onto(out, [])), P)), hok, {==})
                      ([St.Fb{True{}, b}], ([p], (bp, (pk, (wk, ({==}, hsm))))))

def more.bs(+o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +eb: {bits == Con{False{}, b1} : List<&2, Bool>}, +mid: List<&2, U32>, +b2: List<&2, Bool>,
    +b: St.Blk, +p: List<&2, Bool>, +hb: {Con{False{}, b1} == S.app(St.encbp(False{}, o, b, p), b2) : List<&2, Bool>}, +hpk: {St.pok(b, o, p) == True{} : Bool}, +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool}, +hsm: {St.bsem(b, St.onto(out, [])) == St.onto(mid, []) : List<&2, U32>},
    +r: BsTy(Nat.add(o, S.blen(St.encb(False{}, o, b))), P, mid, b2, out2, rest)) -> BsTy(o, P, out, bits, out2, rest):
  match r:
    case (+fs, r1):
      match r1:
        case (+ps, r2):
          match r2:
            case (+hb2, r3):
              match r3:
                case (+hpo, r4):
                  match r4:
                    case (+hw, r5):
                      match r5:
                        case (+hne, +hs):
                          +o2 = Nat.add(o, S.blen(St.encb(False{}, o, b)))
                          +E = St.encbp(False{}, o, b, p)
                          +F = St.encp(fs, ps, o2)
                          +H = St.onto(out, [])
                          +bp = Equal.trans(List<&2, Bool>, bits, Con{False{}, b1}, S.app(S.app(E, F), rest), eb,
                            Equal.trans(List<&2, Bool>, Con{False{}, b1}, S.app(E, b2), S.app(S.app(E, F), rest), hb,
                              Equal.trans(List<&2, Bool>, S.app(E, b2), S.app(E, S.app(F, rest)), S.app(S.app(E, F), rest), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(E, z), b2, S.app(F, rest), hb2),
                                Equal.sym(List<&2, Bool>, S.app(S.app(E, F), rest), S.app(E, S.app(F, rest)), RB.app.assoc(E, F, rest)))))
                          +pk = Arr.BP.and.mk(St.pok(b, o, p), St.padsok(fs, ps, o2), hpk, hpo)
                          +hw2 = Equal.trans(Bool, Dc.wfg(fs, St.bsem(b, H), P), Dc.wfg(fs, St.onto(mid, []), P), True{}, Equal.cong(List<&2, U32>, Bool, h => Dc.wfg(fs, h, P), St.bsem(b, H), St.onto(mid, []), hsm), hw)
                          +hbq = Equal.cong(Bool, Bool, x => Bool.not(x), Dc.isnilF(fs), False{}, hne)
                          +wk = Arr.BP.and.mk(Dc.okb(b, H, P), Bool.and(Dc.beq(False{}, Dc.isnilF(fs)), Dc.wfg(fs, St.bsem(b, H), P)), hok, Arr.BP.and.mk(Dc.beq(False{}, Dc.isnilF(fs)), Dc.wfg(fs, St.bsem(b, H), P), hbq, hw2))
                          +sm = Equal.trans(List<&2, U32>, St.sem(fs, St.bsem(b, H)), St.sem(fs, St.onto(mid, [])), St.onto(out2, []), Equal.cong(List<&2, U32>, List<&2, U32>, h => St.sem(fs, h), St.bsem(b, H), St.onto(mid, []), hsm), hs)
                          (Con{St.Fb{False{}, b}, fs}, (Con{p, ps}, (bp, (pk, (wk, ({==}, sm))))))

# BTy's parts
def bt.b(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: C9.BTy(fin, o, P, out, bits, out2, rest)) -> St.Blk:
  match r:
    case (+b, +r1):
      b

def bt.p(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: C9.BTy(fin, o, P, out, bits, out2, rest)) -> List<&2, Bool>:
  match r:
    case (+b, r1):
      match r1:
        case (+p, +r2):
          p

def bt.hb(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: C9.BTy(fin, o, P, out, bits, out2, rest)) -> {Con{fin, bits} == S.app(St.encbp(fin, o, bt.b(fin, o, P, out, bits, out2, rest, r), bt.p(fin, o, P, out, bits, out2, rest, r)), rest) : List<&2, Bool>}:
  match r:
    case (+b, r1):
      match r1:
        case (+p, r2):
          match r2:
            case (+hb, +r3):
              hb

def bt.pk(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: C9.BTy(fin, o, P, out, bits, out2, rest)) -> {St.pok(bt.b(fin, o, P, out, bits, out2, rest, r), o, bt.p(fin, o, P, out, bits, out2, rest, r)) == True{} : Bool}:
  match r:
    case (+b, r1):
      match r1:
        case (+p, r2):
          match r2:
            case (+hb, r3):
              match r3:
                case (+hpk, +r4):
                  hpk

def bt.ok(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: C9.BTy(fin, o, P, out, bits, out2, rest)) -> {Dc.okb(bt.b(fin, o, P, out, bits, out2, rest, r), St.onto(out, []), P) == True{} : Bool}:
  match r:
    case (+b, r1):
      match r1:
        case (+p, r2):
          match r2:
            case (+hb, r3):
              match r3:
                case (+hpk, r4):
                  match r4:
                    case (+hok, +hsm):
                      hok

def bt.sm(+fin: Bool, +o: Nat, +P: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: C9.BTy(fin, o, P, out, bits, out2, rest)) -> {St.bsem(bt.b(fin, o, P, out, bits, out2, rest, r), St.onto(out, [])) == St.onto(out2, []) : List<&2, U32>}:
  match r:
    case (+b, r1):
      match r1:
        case (+p, r2):
          match r2:
            case (+hb, r3):
              match r3:
                case (+hpk, r4):
                  match r4:
                    case (+hok, +hsm):
                      hsm

def b1.eq(+v: U32, +bits: List<&2, Bool>, +b1: List<&2, Bool>, +f: Sp.Bits<1n, bits, v, b1>) -> {bits == Con{U32.is_eq(U32.and(v, 1), 1), b1} : List<&2, Bool>}:
  C1.B.eq(1n, bits, v, b1, {==}, f)

# A whole Blocks derivation from bit offset o, the stream whole bytes from o
def blocks.ct(fu: Nat, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +hal: {Dc.r8(Nat.add(o, S.blen(bits))) == 0n : Nat}, +kd: Sp.Blocks<out, bits, out2, rest>, +hf: {Nat.is_lt(bsz(out, bits, out2, rest, kd), fu) == True{} : Bool}) -> BsTy(o, P, out, bits, out2, rest):
  match fu kd:
    case 0n kd:
      Nt.nolt0(BsTy(o, P, out, bits, out2, rest), bsz(out, bits, out2, rest, kd), hf)
    case 1n+(+u) Sp.Last{+b1, +f, +blk}:
      +eb = b1.eq(1, bits, b1, f)
      +hal1 = Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(Con{True{}, b1}))), Dc.r8(Nat.add(o, S.blen(bits))), 0n, Equal.cong(List<&2, Bool>, Nat, z => Dc.r8(Nat.add(o, S.blen(z))), Con{True{}, b1}, bits, Equal.sym(List<&2, Bool>, bits, Con{True{}, b1}, eb)), hal)
      last.bs(o, P, out, bits, out2, rest, b1, eb, block.bt(True{}, o, P, eP, out, b1, out2, rest, hal1, blk))
    case 1n+(+u) Sp.More{+b1, +f, +mid, +b2, +blk, +k}:
      +eb = b1.eq(0, bits, b1, f)
      +hal1 = Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(Con{False{}, b1}))), Dc.r8(Nat.add(o, S.blen(bits))), 0n, Equal.cong(List<&2, Bool>, Nat, z => Dc.r8(Nat.add(o, S.blen(z))), Con{False{}, b1}, bits, Equal.sym(List<&2, Bool>, bits, Con{False{}, b1}, eb)), hal)
      +r = block.bt(False{}, o, P, eP, out, b1, mid, b2, hal1, blk)
      +b = bt.b(False{}, o, P, out, b1, mid, b2, r)
      +p = bt.p(False{}, o, P, out, b1, mid, b2, r)
      +hb = bt.hb(False{}, o, P, out, b1, mid, b2, r)
      +hpk = bt.pk(False{}, o, P, out, b1, mid, b2, r)
      +EB = S.blen(St.encb(False{}, o, b))
      +E = St.encbp(False{}, o, b, p)
      +eL = Equal.trans(Nat, S.blen(bits), S.blen(Con{False{}, b1}), Nat.add(EB, S.blen(b2)), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), bits, Con{False{}, b1}, eb),
        Equal.trans(Nat, S.blen(Con{False{}, b1}), S.blen(S.app(E, b2)), Nat.add(EB, S.blen(b2)), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), Con{False{}, b1}, S.app(E, b2), hb),
          Equal.trans(Nat, S.blen(S.app(E, b2)), Nat.add(S.blen(E), S.blen(b2)), Nat.add(EB, S.blen(b2)), RB.app.len(E, b2),
            Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(b2)), S.blen(E), EB, encbp.len(False{}, o, b, p, hpk)))))
      +hal2 = Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(o, EB), S.blen(b2))), Dc.r8(Nat.add(o, S.blen(bits))), 0n,
        Equal.cong(Nat, Nat, z => Dc.r8(z), Nat.add(Nat.add(o, EB), S.blen(b2)), Nat.add(o, S.blen(bits)),
          Equal.trans(Nat, Nat.add(Nat.add(o, EB), S.blen(b2)), Nat.add(o, Nat.add(EB, S.blen(b2))), Nat.add(o, S.blen(bits)), Arr.C4.Nat.add_assoc(o, EB, S.blen(b2)),
            Equal.cong(Nat, Nat, z => Nat.add(o, z), Nat.add(EB, S.blen(b2)), S.blen(bits), Equal.sym(Nat, S.blen(bits), Nat.add(EB, S.blen(b2)), eL)))), hal)
      more.bs(o, P, out, bits, out2, rest, b1, eb, mid, b2, b, p, hb, hpk, bt.ok(False{}, o, P, out, b1, mid, b2, r), bt.sm(False{}, o, P, out, b1, mid, b2, r),
        blocks.ct(u, Nat.add(o, EB), P, eP, mid, b2, out2, rest, hal2, k, hf))
