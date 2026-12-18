# Soundness S5, the last step: a model stream read back as SPEC.bend's
# derivation, with any stored-block padding. cr7's infl takes enc (stored
# paddings written as zeros); a stream a decoder accepts may hold any bits
# there (SPEC.bend's Stored: pad is any bits), so the decoder's model is
# encp with the paddings ps (padsok: each stored block's as long as pad).
# INFP: the first n bytes of z hold a well-formed non-empty model stream
# with paddings ps, then fewer than 8 bits Pd: SPEC's Inflate of z to the
# stream's bytes, the tail the bytes after the first n.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./cs1.bend as C1
import ./cs5.bend as C5
import ./cs9.bend as C9
import ./cs13.bend as C13
import ./cr1.bend as R1
import ./cr2.bend as R2
import ./cr5.bend as R5
import ./cr7.bend as R7
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Stored blocks
# -------------

# cr5's sto.mk with the padding p (any bits, as long as pad) in place of
# zeros
def stop.mk(+o: Nat, +bs: List<&2, U32>, +p: List<&2, Bool>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hbok: {Dc.bok(bs) == True{} : Bool}, +hL: {Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)) == True{} : Bool}, +hs: {St.onto(out2, []) == St.onto(bs, St.onto(out, [])) : List<&2, U32>},
    +hpz: {S.blen(p) == St.pad(Nat.add(o, 3n)) : Nat},
    +hal: {Dc.r8(Nat.add(o, 3n+S.blen(S.app(S.app(p, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))), rest)))) == 0n : Nat})
    -> Sp.Block<out, Con{False{}, Con{False{}, S.app(S.app(p, S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))), rest)}}, out2, rest>:
  +n = St.lenb(bs)
  +X = Nat.add(o, 3n)
  +A = S.bitsn(16n, U32.from_nat(n))
  +B = S.bitsn(16n, U32.xor(U32.from_nat(n), 65535))
  +C = S.bbits(bs)
  +b1 = S.app(S.app(p, S.app(A, S.app(B, C))), rest)
  +b2 = S.app(A, S.app(B, S.app(C, rest)))
  +ea = Equal.sym(List<&2, Bool>, S.app(p, b2), b1, C9.asc4(p, A, B, C, rest))
  +hp = Equal.trans(List<&2, Bool>, b1, S.app(p, b2), List.append(&2, Bool, p, b2), ea, Equal.sym(List<&2, Bool>, List.append(&2, Bool, p, b2), S.app(p, b2), C1.app.eq(p, b2)))
  +hpl = Nt.lt.rw(List.length(&2, Bool, p), St.pad(X), 8n, Equal.trans(Nat, List.length(&2, Bool, p), S.blen(p), St.pad(X), C1.len.eq(p), hpz), R5.pad.lt(X))
  +BL = S.blen(b2)
  +eb1 = Equal.trans(Nat, S.blen(b1), S.blen(S.app(p, b2)), Nat.add(St.pad(X), BL), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), b1, S.app(p, b2), ea),
    Equal.trans(Nat, S.blen(S.app(p, b2)), Nat.add(S.blen(p), BL), Nat.add(St.pad(X), BL), RB.app.len(p, b2), Equal.cong(Nat, Nat, z => Nat.add(z, BL), S.blen(p), St.pad(X), hpz)))
  +e3 = Equal.trans(Nat, Nat.add(X, Nat.add(St.pad(X), BL)), Nat.add(X, S.blen(b1)), Nat.add(o, 3n+S.blen(b1)), Equal.cong(Nat, Nat, z => Nat.add(X, z), Nat.add(St.pad(X), BL), S.blen(b1), Equal.sym(Nat, S.blen(b1), Nat.add(St.pad(X), BL), eb1)), Arr.C4.Nat.add_assoc(o, 3n, S.blen(b1)))
  +hbl = R5.al.b2(X, BL, Equal.trans(Nat, Dc.r8(Nat.add(X, Nat.add(St.pad(X), BL))), Dc.r8(Nat.add(o, 3n+S.blen(b1))), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), Nat.add(X, Nat.add(St.pad(X), BL)), Nat.add(o, 3n+S.blen(b1)), e3), hal))
  +ha = Equal.trans(Nat, Nat.mod(List.length(&2, Bool, b2), 8n), Dc.r8(List.length(&2, Bool, b2)), 0n, C9.r8.mod(List.length(&2, Bool, b2)),
    Equal.trans(Nat, Dc.r8(List.length(&2, Bool, b2)), Dc.r8(BL), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), List.length(&2, Bool, b2), BL, C1.len.eq(b2)), hbl))
  +h16 = R5.len16(n, hL)
  +tn = R5.tn.fn(n, Arr.C4.Nat.up(32n, 1n), {==}, Arr.BP.lt.trans(n, Arr.C4.Nat.up(16n, 1n), Arr.C4.Nat.up(32n, 1n), h16, R5.u16.lt.u32()))
  +hz = L0l.sh16(U32.from_nat(n), Nt.lt.rw(U32.to_nat(U32.from_nat(n)), n, Arr.C4.Nat.up(16n, 1n), tn, h16))
  +hyl = Equal.trans(Nat, List.length(&2, U32, bs), n, U32.to_nat(U32.from_nat(n)), Equal.sym(Nat, n, List.length(&2, U32, bs), C9.lenb.len(bs)), Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, tn))
  +hy = Equal.sym(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(bs), rest), S.app(C, rest), Equal.trans(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(bs), rest), S.app(Sp.bits_of(bs), rest), S.app(C, rest), C1.app.eq(Sp.bits_of(bs), rest), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, rest), Sp.bits_of(bs), C, C1.bo.eq(bs))))
  +ho = R2.onto.inj(out2, List.append(&2, U32, out, bs), Equal.trans(List<&2, U32>, St.onto(out2, []), St.onto(bs, St.onto(out, [])), St.onto(List.append(&2, U32, out, bs), []), hs, Equal.sym(List<&2, U32>, St.onto(List.append(&2, U32, out, bs), []), St.onto(bs, St.onto(out, [])), C5.onto.app(out, bs, []))))
  Sp.Stored{b1, R1.bits.mk(2n, 0, Con{False{}, Con{False{}, b1}}, b1, {==}, {==}, {==}), p, b2, hp, hpl, ha,
    U32.from_nat(n), S.app(B, S.app(C, rest)), R5.bits16(U32.from_nat(n), b2, S.app(B, S.app(C, rest)), hz, {==}),
    U32.xor(U32.from_nat(n), 65535), S.app(C, rest), R5.bits16(U32.xor(U32.from_nat(n), 65535), S.app(B, S.app(C, rest)), S.app(C, rest), L0.xz(U32.from_nat(n), hz), {==}), {==},
    bs, R5.isb.bok(bs, hbok), hyl, hy, ho}

# Blocks
# ------

# cr7's blk.mk over encbp: a stored block with its padding p
def blk.mkp(+fin: Bool, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +b: St.Blk, +p: List<&2, Bool>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool}, +hs: {St.onto(out2, []) == St.bsem(b, St.onto(out, [])) : List<&2, U32>},
    +hpk: {St.pok(b, o, p) == True{} : Bool},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(St.encbp(fin, o, b, p), rest)))) == 0n : Nat})
    -> Sp.Block<out, RB.tl(S.app(St.encbp(fin, o, b, p), rest)), out2, rest>:
  match b:
    case St.BS{+bs}:
      +h = St.onto(out, [])
      +hc = Arr.BP.and.l(Dc.okc(St.BS{bs}, h, P), True{}, hok)
      +L = Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs))
      stop.mk(o, bs, p, out, out2, rest, Arr.BP.and.l(Dc.bok(bs), L, hc), Arr.BP.and.r(Dc.bok(bs), L, hc), hs, Pk.eq.true(S.blen(p), St.pad(Nat.add(o, 3n)), hpk), hal)
    case St.BF{+ts}:
      R7.blk.mk(fin, o, P, eP, St.BF{ts}, out, out2, rest, hok, hs, hal)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      R7.blk.mk(fin, o, P, eP, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, out, out2, rest, hok, hs, hal)

# a block's bits begin with its BFINAL bit
def hd.encbp(+fin: Bool, +o: Nat, +b: St.Blk, +p: List<&2, Bool>, +R: List<&2, Bool>) -> {S.app(St.encbp(fin, o, b, p), R) == Con{fin, RB.tl(S.app(St.encbp(fin, o, b, p), R))} : List<&2, Bool>}:
  match b:
    case St.BS{+bs}:
      {==}
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# with a padding as long as pad, a block is as long as enc writes it
def len.bp(+fin: Bool, +o: Nat, +b: St.Blk, +p: List<&2, Bool>, +hpk: {St.pok(b, o, p) == True{} : Bool}) -> {S.blen(St.encbp(fin, o, b, p)) == S.blen(St.encb(fin, o, b)) : Nat}:
  match b:
    case St.BS{+bs}:
      +n = St.lenb(bs)
      +Y = S.app(S.bitsn(16n, U32.from_nat(n)), S.app(S.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), S.bbits(bs)))
      +Z = S.zeros(St.pad(Nat.add(o, 3n)))
      +hpz = Pk.eq.true(S.blen(p), St.pad(Nat.add(o, 3n)), hpk)
      +e = Equal.trans(Nat, S.blen(S.app(p, Y)), Nat.add(S.blen(p), S.blen(Y)), S.blen(S.app(Z, Y)), RB.app.len(p, Y),
        Equal.trans(Nat, Nat.add(S.blen(p), S.blen(Y)), Nat.add(S.blen(Z), S.blen(Y)), S.blen(S.app(Z, Y)),
          Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(Y)), S.blen(p), S.blen(Z), Equal.trans(Nat, S.blen(p), St.pad(Nat.add(o, 3n)), S.blen(Z), hpz, Equal.sym(Nat, S.blen(Z), St.pad(Nat.add(o, 3n)), RB.zeros.len(St.pad(Nat.add(o, 3n)))))),
          Equal.sym(Nat, S.blen(S.app(Z, Y)), Nat.add(S.blen(Z), S.blen(Y)), RB.app.len(Z, Y))))
      Equal.cong(Nat, Nat, x => 3n+x, S.blen(S.app(p, Y)), S.blen(S.app(Z, Y)), e)
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# the last block
def blks.lastp(+o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +b: St.Blk, +p: List<&2, Bool>, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>,
    +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool}, +hs: {St.onto(out2, []) == St.bsem(b, St.onto(out, [])) : List<&2, U32>},
    +hpk: {St.pok(b, o, p) == True{} : Bool},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(S.app(St.encbp(True{}, o, b, p), []), Pd)))) == 0n : Nat})
    -> Sp.Blocks<out, S.app(S.app(St.encbp(True{}, o, b, p), []), Pd), out2, Pd>:
  +E = St.encbp(True{}, o, b, p)
  +eA = RB.app.assoc(E, [], Pd)
  +hb = Equal.trans(List<&2, Bool>, S.app(S.app(E, []), Pd), S.app(E, Pd), Con{True{}, RB.tl(S.app(E, Pd))}, eA, hd.encbp(True{}, o, b, p, Pd))
  +hal1 = Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(S.app(E, Pd)))), Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, []), Pd)))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(Nat.add(o, S.blen(l))), S.app(E, Pd), S.app(S.app(E, []), Pd), Equal.sym(List<&2, Bool>, S.app(S.app(E, []), Pd), S.app(E, Pd), eA)), hal)
  Sp.Last{RB.tl(S.app(E, Pd)), R1.bits.mk(1n, 1, S.app(S.app(E, []), Pd), RB.tl(S.app(E, Pd)), {==}, {==}, hb), blk.mkp(True{}, o, P, eP, b, p, out, out2, Pd, hok, hs, hpk, hal1)}

# a block with more after it: its part, given the rest's (the rest from
# enc's offset, as encp's)
def blks.morep(+o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +b: St.Blk, +p: List<&2, Bool>, +rr: List<&2, St.Fb>, +qs: List<&2, List<&2, Bool>>, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>,
    +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool},
    +hpk: {St.pok(b, o, p) == True{} : Bool},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(S.app(St.encbp(False{}, o, b, p), St.encp(rr, qs, Nat.add(o, S.blen(St.encb(False{}, o, b))))), Pd)))) == 0n : Nat},
    +k: Sp.Blocks<St.onto(St.bsem(b, St.onto(out, [])), []), S.app(St.encp(rr, qs, Nat.add(o, S.blen(St.encb(False{}, o, b)))), Pd), out2, Pd>)
    -> Sp.Blocks<out, S.app(S.app(St.encbp(False{}, o, b, p), St.encp(rr, qs, Nat.add(o, S.blen(St.encb(False{}, o, b))))), Pd), out2, Pd>:
  +E = St.encbp(False{}, o, b, p)
  +o2 = Nat.add(o, S.blen(St.encb(False{}, o, b)))
  +R = S.app(St.encp(rr, qs, o2), Pd)
  +eA = RB.app.assoc(E, St.encp(rr, qs, o2), Pd)
  +hb = Equal.trans(List<&2, Bool>, S.app(S.app(E, St.encp(rr, qs, o2)), Pd), S.app(E, R), Con{False{}, RB.tl(S.app(E, R))}, eA, hd.encbp(False{}, o, b, p, R))
  +hal1 = Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(S.app(E, R)))), Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, St.encp(rr, qs, o2)), Pd)))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(Nat.add(o, S.blen(l))), S.app(E, R), S.app(S.app(E, St.encp(rr, qs, o2)), Pd), Equal.sym(List<&2, Bool>, S.app(S.app(E, St.encp(rr, qs, o2)), Pd), S.app(E, R), eA)), hal)
  +B = St.bsem(b, St.onto(out, []))
  +mid = St.onto(B, [])
  Sp.More{RB.tl(S.app(E, R)), R1.bits.mk(1n, 0, S.app(S.app(E, St.encp(rr, qs, o2)), Pd), RB.tl(S.app(E, R)), {==}, {==}, hb), mid, R,
    blk.mkp(False{}, o, P, eP, b, p, out, mid, R, hok, R2.onto.inv(B), hpk, hal1), k}

# the rest's alignment, at enc's offset
def more.halp(+o: Nat, +E: List<&2, Bool>, +F: List<&2, Bool>, +X: List<&2, Bool>, +Pd: List<&2, Bool>, +hEF: {S.blen(E) == S.blen(F) : Nat}, +hal: {Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, X), Pd)))) == 0n : Nat}) -> {Dc.r8(Nat.add(Nat.add(o, S.blen(F)), S.blen(S.app(X, Pd)))) == 0n : Nat}:
  Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(o, S.blen(F)), S.blen(S.app(X, Pd)))), Dc.r8(Nat.add(Nat.add(o, S.blen(E)), S.blen(S.app(X, Pd)))), 0n,
    Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(Nat.add(o, z), S.blen(S.app(X, Pd)))), S.blen(F), S.blen(E), Equal.sym(Nat, S.blen(E), S.blen(F), hEF)),
    R7.more.hal(o, E, X, Pd, hal))

# a BFINAL block that is not last, a last block without BFINAL: not well formed
def clash.p1(+o: Nat, +P: Nat, +b: St.Blk, +f2: St.Fb, +r2: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>, +hw: {Dc.wfg(Con{St.Fb{True{}, b}, Con{f2, r2}}, St.onto(out, []), P) == True{} : Bool}) -> Sp.Blocks<out, S.app(St.encp(Con{St.Fb{True{}, b}, Con{f2, r2}}, ps, o), Pd), out2, Pd>:
  +h = St.onto(out, [])
  +T = Bool.and(Dc.isnilF(Con{f2, r2}), Dc.wfg(Con{f2, r2}, St.bsem(b, h), P))
  Arr.C1.Bool.clash.ft(Sp.Blocks<out, S.app(St.encp(Con{St.Fb{True{}, b}, Con{f2, r2}}, ps, o), Pd), out2, Pd>, Arr.BP.and.l(False{}, Dc.wfg(Con{f2, r2}, St.bsem(b, h), P), Arr.BP.and.r(Dc.okb(b, h, P), T, hw)))

def clash.p2(+o: Nat, +P: Nat, +b: St.Blk, +ps: List<&2, List<&2, Bool>>, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>, +hw: {Dc.wfg(Con{St.Fb{False{}, b}, []}, St.onto(out, []), P) == True{} : Bool}) -> Sp.Blocks<out, S.app(St.encp(Con{St.Fb{False{}, b}, []}, ps, o), Pd), out2, Pd>:
  +h = St.onto(out, [])
  Arr.C1.Bool.clash.ft(Sp.Blocks<out, S.app(St.encp(Con{St.Fb{False{}, b}, []}, ps, o), Pd), out2, Pd>, Arr.BP.and.l(False{}, True{}, Arr.BP.and.r(Dc.okb(b, h, P), Bool.and(False{}, True{}), hw)))

# cr7's blks.mk over encp
def blks.mkp(+fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>,
    +hw: {Dc.wfg(fs, St.onto(out, []), P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hs: {St.onto(out2, []) == St.sem(fs, St.onto(out, [])) : List<&2, U32>},
    +hpk: {St.padsok(fs, ps, o) == True{} : Bool},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(St.encp(fs, ps, o), Pd)))) == 0n : Nat})
    -> Sp.Blocks<out, S.app(St.encp(fs, ps, o), Pd), out2, Pd>:
  match fs:
    case Nil{}:
      Arr.C1.Bool.clash.tf(Sp.Blocks<out, S.app(St.encp([], ps, o), Pd), out2, Pd>, hne)
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match fin:
            case True{}:
              match r:
                case Nil{}:
                  +p = St.hdP(ps)
                  blks.lastp(o, P, eP, b, p, out, out2, Pd, Arr.BP.and.l(Dc.okb(b, St.onto(out, []), P), Bool.and(True{}, True{}), hw), hs,
                    Arr.BP.and.l(St.pok(b, o, p), St.padsok([], St.tlP(ps), Nat.add(o, S.blen(St.encb(True{}, o, b)))), hpk), hal)
                case Con{+f2, +r2}:
                  clash.p1(o, P, b, f2, r2, ps, out, out2, Pd, hw)
            case False{}:
              match r:
                case Nil{}:
                  clash.p2(o, P, b, ps, out, out2, Pd, hw)
                case Con{+f2, +r2}:
                  +p = St.hdP(ps)
                  +qs = St.tlP(ps)
                  +h = St.onto(out, [])
                  +B = St.bsem(b, h)
                  +E = St.encbp(False{}, o, b, p)
                  +F = St.encb(False{}, o, b)
                  +o2 = Nat.add(o, S.blen(F))
                  +T = Bool.and(True{}, Dc.wfg(Con{f2, r2}, B, P))
                  +hwr = Arr.BP.and.r(True{}, Dc.wfg(Con{f2, r2}, B, P), Arr.BP.and.r(Dc.okb(b, h, P), T, hw))
                  +hpb = Arr.BP.and.l(St.pok(b, o, p), St.padsok(Con{f2, r2}, qs, o2), hpk)
                  +hpr = Arr.BP.and.r(St.pok(b, o, p), St.padsok(Con{f2, r2}, qs, o2), hpk)
                  blks.morep(o, P, eP, b, p, Con{f2, r2}, qs, out, out2, Pd, Arr.BP.and.l(Dc.okb(b, h, P), T, hw), hpb, hal,
                    blks.mkp(Con{f2, r2}, qs, o2, P, eP, St.onto(B, []), out2, Pd, R7.more.hw(Con{f2, r2}, B, P, hwr), {==}, R7.more.hs(Con{f2, r2}, B, out2, hs), hpr,
                      more.halp(o, E, F, St.encp(Con{f2, r2}, qs, o2), Pd, len.bp(False{}, o, b, p, hpb), hal)))

# Streams
# -------

# Exported: the first n bytes of z hold a well-formed non-empty model
# stream with paddings ps, then Pd (fewer than 8 bits): z inflates to the
# stream's bytes, followed by the bytes after the first n
def INFP(+z: List<&2, U32>, +n: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +Pd: List<&2, Bool>, +out: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hz: {S.bbits(List.take(&2, U32, z, n)) == S.app(St.encp(fs, ps, 0n), Pd) : List<&2, Bool>}, +hpk: {St.padsok(fs, ps, 0n) == True{} : Bool},
    +hw: {Dc.wfg(fs, [], P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hs: {St.sem(fs, []) == St.onto(out, []) : List<&2, U32>}, +hb: {Sp.is_bytes(List.take(&2, U32, z, n)) == True{} : Bool}, +hp: {Nat.is_lt(S.blen(Pd), 8n) == True{} : Bool})
    -> Sp.Inflate<z, out, List.drop(&2, U32, z, n)>:
  +y = List.take(&2, U32, z, n)
  +Y = S.app(St.encp(fs, ps, 0n), Pd)
  +hal = Equal.trans(Nat, Dc.r8(S.blen(Y)), Dc.r8(S.blen(S.bbits(y))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), Y, S.bbits(y), Equal.sym(List<&2, Bool>, S.bbits(y), Y, hz)),
    Equal.trans(Nat, Dc.r8(S.blen(S.bbits(y))), Dc.r8(Ta.d8(Pk.lenn(y))), 0n, Equal.cong(Nat, Nat, q => Dc.r8(q), S.blen(S.bbits(y)), Ta.d8(Pk.lenn(y)), Ta.blen.bb(y)), C13.r8.d8(Pk.lenn(y))))
  +eB = Equal.trans(List<&2, Bool>, Y, S.bbits(y), Sp.bits_of(y), Equal.sym(List<&2, Bool>, S.bbits(y), Y, hz), Equal.sym(List<&2, Bool>, Sp.bits_of(y), S.bbits(y), C1.bo.eq(y)))
  +bl = R7.blocks.tr([], Y, Sp.bits_of(y), out, Pd, eB, blks.mkp(fs, ps, 0n, P, eP, [], out, Pd, hw, hne, Equal.sym(List<&2, U32>, St.sem(fs, []), St.onto(out, []), hs), hpk, hal))
  +hp2 = Nt.lt.rw(List.length(&2, Bool, Pd), S.blen(Pd), 8n, C1.len.eq(Pd), hp)
  Sp.Inflate{n, hb, Pd, bl, hp2, {==}}
