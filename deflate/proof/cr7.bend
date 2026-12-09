# The model against SPEC.bend, streams (PROOF-PLAN.md, "SPEC.bend and the
# model", law conforms): a well-formed model stream (wfg, not empty) that
# enc writes, followed by fewer than 8 bits Pd and making whole bytes z, is
# a SPEC `Inflate` of z (all of it) to the stream's bytes. The converse of
# cs11 and cs13.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./hdyn.bend as Hy
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./cs1.bend as C1
import ./cs10.bend as C10
import ./cs13.bend as C13
import ./cr1.bend as R1
import ./cr2.bend as R2
import ./cr5.bend as R5
import ./cr6.bend as R6
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Blocks
# ------

def blk.tr(+out: List<&2, U32>, +bits1: List<&2, Bool>, +bits2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +e: {bits1 == bits2 : List<&2, Bool>}, +r: Sp.Block<out, bits1, out2, rest>) -> Sp.Block<out, bits2, out2, rest>:
  %e : Sp.Block<out, _, out2, rest>
  r

# a well-formed block after the history out (reversed), its bits from
# offset o followed by rest, the stream whole bytes from o on
def blk.mk(+fin: Bool, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +b: St.Blk, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool}, +hs: {St.onto(out2, []) == St.bsem(b, St.onto(out, [])) : List<&2, U32>},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(St.encb(fin, o, b), rest)))) == 0n : Nat})
    -> Sp.Block<out, RB.tl(S.app(St.encb(fin, o, b), rest)), out2, rest>:
  match b:
    case St.BS{+bs}:
      +h = St.onto(out, [])
      +hc = Arr.BP.and.l(Dc.okc(St.BS{bs}, h, P), True{}, hok)
      +L = Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs))
      R5.sto.mk(o, bs, out, out2, rest, Arr.BP.and.l(Dc.bok(bs), L, hc), Arr.BP.and.r(Dc.bok(bs), L, hc), hs, hal)
    case St.BF{+ts}:
      +h = St.onto(out, [])
      R5.fix.mk(P, eP, ts, out, out2, rest, Arr.BP.and.l(Dc.okc(St.BF{ts}, h, P), St.tsx(ts), hok), Arr.BP.and.r(Dc.okc(St.BF{ts}, h, P), St.tsx(ts), hok), hs)
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      +h = St.onto(out, [])
      +D = Hy.dbw(nl, nd, nc, cl, rle, lit, dst, P)
      +W = Hb.tsw(ts, lit, dst, h)
      +X = Bool.and(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)))
      +h1 = Arr.BP.and.l(Bool.and(D, W), X, hok)
      +h2 = Arr.BP.and.r(Bool.and(D, W), X, hok)
      +h3 = Arr.BP.and.r(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), h2)
      +A1 = S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n)))
      +A2 = S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n)))
      +A3 = S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n)))
      +A4 = St.enccl(nc, 0n, cl)
      +A5 = St.encr(cl, rle)
      +A6 = St.encts(lit, dst, ts)
      +e = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, Con{True{}, l}}, S.app(A1, S.app(A2, S.app(A3, S.app(A4, S.app(A5, S.app(A6, rest)))))), S.app(S.app(A1, S.app(A2, S.app(A3, S.app(A4, S.app(A5, A6))))), rest), C10.asc6(A1, A2, A3, A4, A5, A6, rest))
      blk.tr(out, Con{False{}, Con{True{}, S.app(A1, S.app(A2, S.app(A3, S.app(A4, S.app(A5, S.app(A6, rest))))))}}, Con{False{}, Con{True{}, S.app(S.app(A1, S.app(A2, S.app(A3, S.app(A4, S.app(A5, A6))))), rest)}}, out2, rest, e,
        R6.dyn.of(P, eP, nl, nd, nc, cl, rle, lit, dst, ts, out, out2, rest, Arr.BP.and.l(D, W, h1), Arr.BP.and.r(D, W, h1), Arr.BP.and.l(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), h2), Arr.BP.and.l(St.r16(rle), St.tsx(ts), h3), Arr.BP.and.r(St.r16(rle), St.tsx(ts), h3), hs))

# a block's bits begin with its BFINAL bit
def hd.encb(+fin: Bool, +o: Nat, +b: St.Blk, +R: List<&2, Bool>) -> {S.app(St.encb(fin, o, b), R) == Con{fin, RB.tl(S.app(St.encb(fin, o, b), R))} : List<&2, Bool>}:
  match b:
    case St.BS{+bs}:
      {==}
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# the next block's offset keeps the stream whole bytes
def al.next(+o: Nat, +E: List<&2, Bool>, +R: List<&2, Bool>, +h: {Dc.r8(Nat.add(o, S.blen(S.app(E, R)))) == 0n : Nat}) -> {Dc.r8(Nat.add(Nat.add(o, S.blen(E)), S.blen(R))) == 0n : Nat}:
  Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(o, S.blen(E)), S.blen(R))), Dc.r8(Nat.add(o, S.blen(S.app(E, R)))), 0n,
    Equal.cong(Nat, Nat, z => Dc.r8(z), Nat.add(Nat.add(o, S.blen(E)), S.blen(R)), Nat.add(o, S.blen(S.app(E, R))),
      Equal.trans(Nat, Nat.add(Nat.add(o, S.blen(E)), S.blen(R)), Nat.add(o, Nat.add(S.blen(E), S.blen(R))), Nat.add(o, S.blen(S.app(E, R))), Arr.C4.Nat.add_assoc(o, S.blen(E), S.blen(R)),
        Equal.cong(Nat, Nat, z => Nat.add(o, z), Nat.add(S.blen(E), S.blen(R)), S.blen(S.app(E, R)), Equal.sym(Nat, S.blen(S.app(E, R)), Nat.add(S.blen(E), S.blen(R)), RB.app.len(E, R))))), h)

# Blocks
# ------

# the last block
def blks.last(+o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +b: St.Blk, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>,
    +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool}, +hs: {St.onto(out2, []) == St.bsem(b, St.onto(out, [])) : List<&2, U32>},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(S.app(St.encb(True{}, o, b), []), Pd)))) == 0n : Nat})
    -> Sp.Blocks<out, S.app(S.app(St.encb(True{}, o, b), []), Pd), out2, Pd>:
  +E = St.encb(True{}, o, b)
  +eA = RB.app.assoc(E, [], Pd)
  +hb = Equal.trans(List<&2, Bool>, S.app(S.app(E, []), Pd), S.app(E, Pd), Con{True{}, RB.tl(S.app(E, Pd))}, eA, hd.encb(True{}, o, b, Pd))
  +hal1 = Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(S.app(E, Pd)))), Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, []), Pd)))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(Nat.add(o, S.blen(l))), S.app(E, Pd), S.app(S.app(E, []), Pd), Equal.sym(List<&2, Bool>, S.app(S.app(E, []), Pd), S.app(E, Pd), eA)), hal)
  Sp.Last{RB.tl(S.app(E, Pd)), R1.bits.mk(1n, 1, S.app(S.app(E, []), Pd), RB.tl(S.app(E, Pd)), {==}, {==}, hb), blk.mk(True{}, o, P, eP, b, out, out2, Pd, hok, hs, hal1)}

# a block with more after it: its part, given the rest's
def blks.more(+o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +b: St.Blk, +rr: List<&2, St.Fb>, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>,
    +hok: {Dc.okb(b, St.onto(out, []), P) == True{} : Bool},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(S.app(St.encb(False{}, o, b), St.enc(rr, Nat.add(o, S.blen(St.encb(False{}, o, b))))), Pd)))) == 0n : Nat},
    +k: Sp.Blocks<St.onto(St.bsem(b, St.onto(out, [])), []), S.app(St.enc(rr, Nat.add(o, S.blen(St.encb(False{}, o, b)))), Pd), out2, Pd>)
    -> Sp.Blocks<out, S.app(S.app(St.encb(False{}, o, b), St.enc(rr, Nat.add(o, S.blen(St.encb(False{}, o, b))))), Pd), out2, Pd>:
  +E = St.encb(False{}, o, b)
  +o2 = Nat.add(o, S.blen(E))
  +R = S.app(St.enc(rr, o2), Pd)
  +eA = RB.app.assoc(E, St.enc(rr, o2), Pd)
  +hb = Equal.trans(List<&2, Bool>, S.app(S.app(E, St.enc(rr, o2)), Pd), S.app(E, R), Con{False{}, RB.tl(S.app(E, R))}, eA, hd.encb(False{}, o, b, R))
  +hal1 = Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(S.app(E, R)))), Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, St.enc(rr, o2)), Pd)))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(Nat.add(o, S.blen(l))), S.app(E, R), S.app(S.app(E, St.enc(rr, o2)), Pd), Equal.sym(List<&2, Bool>, S.app(S.app(E, St.enc(rr, o2)), Pd), S.app(E, R), eA)), hal)
  +B = St.bsem(b, St.onto(out, []))
  +mid = St.onto(B, [])
  Sp.More{RB.tl(S.app(E, R)), R1.bits.mk(1n, 0, S.app(S.app(E, St.enc(rr, o2)), Pd), RB.tl(S.app(E, R)), {==}, {==}, hb), mid, R,
    blk.mk(False{}, o, P, eP, b, out, mid, R, hok, R2.onto.inv(B), hal1), k}

# the rest's hypotheses, from the whole's
def more.hal(+o: Nat, +E: List<&2, Bool>, +X: List<&2, Bool>, +Pd: List<&2, Bool>, +hal: {Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, X), Pd)))) == 0n : Nat}) -> {Dc.r8(Nat.add(Nat.add(o, S.blen(E)), S.blen(S.app(X, Pd)))) == 0n : Nat}:
  +eA = RB.app.assoc(E, X, Pd)
  al.next(o, E, S.app(X, Pd), Equal.trans(Nat, Dc.r8(Nat.add(o, S.blen(S.app(E, S.app(X, Pd))))), Dc.r8(Nat.add(o, S.blen(S.app(S.app(E, X), Pd)))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(Nat.add(o, S.blen(l))), S.app(E, S.app(X, Pd)), S.app(S.app(E, X), Pd), Equal.sym(List<&2, Bool>, S.app(S.app(E, X), Pd), S.app(E, S.app(X, Pd)), eA)), hal))

def more.hw(+rr: List<&2, St.Fb>, +B: List<&2, U32>, +P: Nat, +h: {Dc.wfg(rr, B, P) == True{} : Bool}) -> {Dc.wfg(rr, St.onto(St.onto(B, []), []), P) == True{} : Bool}:
  Equal.trans(Bool, Dc.wfg(rr, St.onto(St.onto(B, []), []), P), Dc.wfg(rr, B, P), True{}, Equal.cong(List<&2, U32>, Bool, l => Dc.wfg(rr, l, P), St.onto(St.onto(B, []), []), B, R2.onto.inv(B)), h)

def more.hs(+rr: List<&2, St.Fb>, +B: List<&2, U32>, +out2: List<&2, U32>, +h: {St.onto(out2, []) == St.sem(rr, B) : List<&2, U32>}) -> {St.onto(out2, []) == St.sem(rr, St.onto(St.onto(B, []), [])) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(out2, []), St.sem(rr, B), St.sem(rr, St.onto(St.onto(B, []), [])), h, Equal.cong(List<&2, U32>, List<&2, U32>, l => St.sem(rr, l), B, St.onto(St.onto(B, []), []), Equal.sym(List<&2, U32>, St.onto(St.onto(B, []), []), B, R2.onto.inv(B))))

# a BFINAL block that is not last, a last block without BFINAL: not well formed
def clash.c1(+o: Nat, +P: Nat, +b: St.Blk, +f2: St.Fb, +r2: List<&2, St.Fb>, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>, +hw: {Dc.wfg(Con{St.Fb{True{}, b}, Con{f2, r2}}, St.onto(out, []), P) == True{} : Bool}) -> Sp.Blocks<out, S.app(St.enc(Con{St.Fb{True{}, b}, Con{f2, r2}}, o), Pd), out2, Pd>:
  +h = St.onto(out, [])
  +T = Bool.and(Dc.isnilF(Con{f2, r2}), Dc.wfg(Con{f2, r2}, St.bsem(b, h), P))
  Arr.C1.Bool.clash.ft(Sp.Blocks<out, S.app(St.enc(Con{St.Fb{True{}, b}, Con{f2, r2}}, o), Pd), out2, Pd>, Arr.BP.and.l(False{}, Dc.wfg(Con{f2, r2}, St.bsem(b, h), P), Arr.BP.and.r(Dc.okb(b, h, P), T, hw)))

def clash.c2(+o: Nat, +P: Nat, +b: St.Blk, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>, +hw: {Dc.wfg(Con{St.Fb{False{}, b}, []}, St.onto(out, []), P) == True{} : Bool}) -> Sp.Blocks<out, S.app(St.enc(Con{St.Fb{False{}, b}, []}, o), Pd), out2, Pd>:
  +h = St.onto(out, [])
  Arr.C1.Bool.clash.ft(Sp.Blocks<out, S.app(St.enc(Con{St.Fb{False{}, b}, []}, o), Pd), out2, Pd>, Arr.BP.and.l(False{}, True{}, Arr.BP.and.r(Dc.okb(b, h, P), Bool.and(False{}, True{}), hw)))

def blks.mk(+fs: List<&2, St.Fb>, +o: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +out: List<&2, U32>, +out2: List<&2, U32>, +Pd: List<&2, Bool>,
    +hw: {Dc.wfg(fs, St.onto(out, []), P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hs: {St.onto(out2, []) == St.sem(fs, St.onto(out, [])) : List<&2, U32>},
    +hal: {Dc.r8(Nat.add(o, S.blen(S.app(St.enc(fs, o), Pd)))) == 0n : Nat})
    -> Sp.Blocks<out, S.app(St.enc(fs, o), Pd), out2, Pd>:
  match fs:
    case Nil{}:
      Arr.C1.Bool.clash.tf(Sp.Blocks<out, S.app(St.enc([], o), Pd), out2, Pd>, hne)
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          match fin:
            case True{}:
              match r:
                case Nil{}:
                  blks.last(o, P, eP, b, out, out2, Pd, Arr.BP.and.l(Dc.okb(b, St.onto(out, []), P), Bool.and(True{}, True{}), hw), hs, hal)
                case Con{+f2, +r2}:
                  clash.c1(o, P, b, f2, r2, out, out2, Pd, hw)
            case False{}:
              match r:
                case Nil{}:
                  clash.c2(o, P, b, out, out2, Pd, hw)
                case Con{+f2, +r2}:
                  +h = St.onto(out, [])
                  +B = St.bsem(b, h)
                  +E = St.encb(False{}, o, b)
                  +T = Bool.and(True{}, Dc.wfg(Con{f2, r2}, B, P))
                  +hwr = Arr.BP.and.r(True{}, Dc.wfg(Con{f2, r2}, B, P), Arr.BP.and.r(Dc.okb(b, h, P), T, hw))
                  blks.more(o, P, eP, b, Con{f2, r2}, out, out2, Pd, Arr.BP.and.l(Dc.okb(b, h, P), T, hw), hal,
                    blks.mk(Con{f2, r2}, Nat.add(o, S.blen(E)), P, eP, St.onto(B, []), out2, Pd, more.hw(Con{f2, r2}, B, P, hwr), {==}, more.hs(Con{f2, r2}, B, out2, hs), more.hal(o, E, St.enc(Con{f2, r2}, Nat.add(o, S.blen(E))), Pd, hal)))

# Streams
# -------

def tk.all(+z: List<&2, U32>) -> {List.take(&2, U32, z, List.length(&2, U32, z)) == z : List<&2, U32>}:
  match z:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, t, List.length(&2, U32, t)), t, tk.all(t))

def dp.all(+z: List<&2, U32>) -> {List.drop(&2, U32, z, List.length(&2, U32, z)) == [] : List<&2, U32>}:
  match z:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      dp.all(t)

def blocks.tr(+out: List<&2, U32>, +bits1: List<&2, Bool>, +bits2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +e: {bits1 == bits2 : List<&2, Bool>}, +r: Sp.Blocks<out, bits1, out2, rest>) -> Sp.Blocks<out, bits2, out2, rest>:
  %e : Sp.Blocks<out, _, out2, rest>
  r

# the bytes z hold a well-formed non-empty stream and then Pd
def infl(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>, +out: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat},
    +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, +hw: {Dc.wfg(fs, [], P) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hs: {St.sem(fs, []) == St.onto(out, []) : List<&2, U32>}, +hb: {Sp.is_bytes(z) == True{} : Bool}, +hp: {Nat.is_lt(S.blen(Pd), 8n) == True{} : Bool})
    -> Sp.Inflate<z, out, []>:
  +n = List.length(&2, U32, z)
  +ET = tk.all(z)
  +Y = S.app(St.enc(fs, 0n), Pd)
  +hal = Equal.trans(Nat, Dc.r8(S.blen(Y)), Dc.r8(S.blen(S.bbits(z))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), Y, S.bbits(z), Equal.sym(List<&2, Bool>, S.bbits(z), Y, hz)),
    Equal.trans(Nat, Dc.r8(S.blen(S.bbits(z))), Dc.r8(Ta.d8(Pk.lenn(z))), 0n, Equal.cong(Nat, Nat, q => Dc.r8(q), S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)), C13.r8.d8(Pk.lenn(z))))
  +eB = Equal.trans(List<&2, Bool>, Y, S.bbits(z), Sp.bits_of(List.take(&2, U32, z, n)), Equal.sym(List<&2, Bool>, S.bbits(z), Y, hz),
    Equal.trans(List<&2, Bool>, S.bbits(z), Sp.bits_of(z), Sp.bits_of(List.take(&2, U32, z, n)), Equal.sym(List<&2, Bool>, Sp.bits_of(z), S.bbits(z), C1.bo.eq(z)),
      Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bits_of(l), z, List.take(&2, U32, z, n), Equal.sym(List<&2, U32>, List.take(&2, U32, z, n), z, ET))))
  +bl = blocks.tr([], Y, Sp.bits_of(List.take(&2, U32, z, n)), out, Pd, eB, blks.mk(fs, 0n, P, eP, [], out, Pd, hw, hne, Equal.sym(List<&2, U32>, St.sem(fs, []), St.onto(out, []), hs), hal))
  +hb2 = Equal.trans(Bool, Sp.is_bytes(List.take(&2, U32, z, n)), Sp.is_bytes(z), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.take(&2, U32, z, n), z, ET), hb)
  +hp2 = Nt.lt.rw(List.length(&2, Bool, Pd), S.blen(Pd), 8n, C1.len.eq(Pd), hp)
  Sp.Inflate{n, hb2, Pd, bl, hp2, Equal.sym(List<&2, U32>, List.drop(&2, U32, z, n), [], dp.all(z))}
