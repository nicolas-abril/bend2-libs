# Step 5 of PROOF-PLAN.md's "Streaming", the law window_complete: TOPW
# reads inputs_ok's two modes (wtop.bend's facts on the first window's
# size k) for wtop2's CORE; WC takes the stream's derivation apart as
# cs14's complete_large (cs11's blocks.ct, cs12's blocks.ib) and gives
# the constants: Q = 2^15, lim = out_lim() (wlim.bend), the fixed tables
# (hblock's FTR, FT1, FT2).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../SPEC.bend as Sp
import ./decoder.bend as Dc
import ./hblock.bend as Hb
import ./hfix.bend as Hx
import ./outbuf.bend as Ob
import ./wdv.bend as Wv
import ./wlim.bend as Wl
import ./wtop.bend as Wt
import ./wtop2.bend as Wt2
import ./wfill.bend as Wf
import ./wu64.bend as Wu
import ../../u64/u64.bend as U64
import ./topa.bend as Ta
import ./cs1.bend as C1
import ./cs11.bend as C11
import ./cs12.bend as C12
import ./cs13.bend as C13
import ./cs14.bend as C14
import ../wdrive.bend as Wd
import ../deflate.bend as D
import ../window.bend as W
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# the two modes: the whole input in the first window, or windows of
# cin = Bd(d) bytes
def TOPW(+fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +ss: List<&2, U32>, +d: Nat, +cin: U32, a: Bool, +ha: {Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))))) == a : Bool}, +h: {Bool.or(a, Bool.and(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))))) == True{} : Bool},
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hz0: {Sp.bits_of(List.take(&2, U32, z, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>},
    +hps: {St.padsok(fs, ps, 0n) == True{} : Bool},
    +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat},
    +hw: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool},
    +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hs: {St.sem(fs, St.onto([], [])) == St.onto(out, []) : List<&2, U32>},
    +hob: {Sp.is_bytes(out) == True{} : Bool},
    +hp: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool},
    +ht: {tail == List.drop(&2, U32, z, n0) : List<&2, U32>},
    +WB: Nat, +hW: {U64.up(64n, 1n) == WB : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), WB) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), WB) == True{} : Bool},
    +big: {Wd.all_ge(ss, 32768) == True{} : Bool},
    +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)) == True{} : Bool}, +hlim3: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)) == True{} : Bool}, +hlimQ: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool},
    +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool},
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> {Wd.ok(out, Nat.sub(Pk.lenn(z), Pk.lenn(tail)), Wd.drive(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32)))), Array.new(U32, d, 0), 0), 0, U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32)), 18n), U64.zero(), U64.eq(U64.from_u32(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32))), U64.from_nat(List.length(&2, U32, z))), ss, U64.zero(), []}, z, U64.from_nat(List.length(&2, U32, z)), cin, lim)) == True{} : Bool}:
  match a:
    case True{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), Pk.lenn(z), Wu.FROMNAT(List.length(&2, U32, z), WB, hW, Wf.RWL(List.length(&2, U32, z), Pk.lenn(z), WB, True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +c1 = Arr.BP.and.l(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d)))), ha)
      +r1 = Arr.BP.and.r(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d)))), ha)
      +hd29 = Arr.BP.and.l(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))), r1)
      +h3 = Arr.BP.and.r(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))), r1)
      +h2 = Wt.LT29b(d, hd29)
      Wt2.CORE(fuel, z, out, tail, ss, d, cin, U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32)), zn, hzn, False{}, n0, pad, fs, ps, hz0, hps, Q, hQ, Q4, hQ4, hw, hne, hs, hob, hp, ht, WB, hW, hz, ho, big, hd29, Wt.A17W(zn, cin, Pk.lenn(z), hzn, c1, d, h2, h3), Wt.KZ(z, zn, cin, hzn), Wt.WEOF(zn, cin, Pk.lenn(z), hzn, c1), lim, hlim, hlim3, hlimQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, P, hp20, hf)
    case False{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), Pk.lenn(z), Wu.FROMNAT(List.length(&2, U32, z), WB, hW, Wf.RWL(List.length(&2, U32, z), Pk.lenn(z), WB, True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +b1 = Arr.BP.and.l(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), h)
      +r1 = Arr.BP.and.r(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), h)
      +b2 = Arr.BP.and.l(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), r1)
      +b3 = Arr.BP.and.r(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), r1)
      +hd29 = Nt.lt.succ(d, 28n, b2)
      +h2 = Wt.LT29b(d, hd29)
      +hC = Wt.BCN(cin, d, h2, b3)
      +h1045 = Wt.BDG(d, b1)
      +hk17 = Wt.K17W(zn, cin, Pk.lenn(z), hzn, Lk.Bd(d), hC, h1045)
      Wt2.CORE(fuel, z, out, tail, ss, d, cin, U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32)), zn, hzn, True{}, n0, pad, fs, ps, hz0, hps, Q, hQ, Q4, hQ4, hw, hne, hs, hob, hp, ht, WB, hW, hz, ho, big, hd29, hk17, Wt.KZ(z, zn, cin, hzn), (Lk.Bd(d), (hC, (h1045, (Lk.lt.self(Lk.Bd(d)), hk17)))), lim, hlim, hlim3, hlimQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, P, hp20, hf)

def WG(+fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +ss: List<&2, U32>, +d: Nat, +cin: U32, +inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool},
    +n0: Nat, +pad: List<&2, Bool>, +hp: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +ht: {tail == List.drop(&2, U32, z, n0) : List<&2, U32>},
    +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +big: {Wd.all_ge(ss, 32768) == True{} : Bool},
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}, +hob: {Sp.is_bytes(out) == True{} : Bool},
    r: C11.BsTy(0n, S.p2(15n), [], Sp.bits_of(List.take(&2, U32, z, n0)), out, pad)) -> {Wd.ok(out, Nat.sub(Pk.lenn(z), Pk.lenn(tail)), Wd.run(fuel, z, ss, d, cin)) == True{} : Bool}:
  match r:
    case (+fs, r1):
      match r1:
        case (+ps, r2):
          match r2:
            case (+hz0, r3):
              match r3:
                case (+hps, r4):
                  match r4:
                    case (+hw, r5):
                      match r5:
                        case (+hne, +hs):
                          TOPW(fuel, z, out, tail, ss, d, cin, Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))))), {==}, inp, n0, pad, fs, ps, hz0, hps, S.p2(15n), {==}, S.p2(13n), Equal.trans(Nat, Ob.dd(S.p2(13n)), S.p2(2n+13n), S.p2(15n), Wt.P2S(13n), Equal.cong(Nat, Nat, k => S.p2(k), 2n+13n, 15n, {==})), hw, hne, hs, hob, hp, ht, U64.up(64n, 1n), {==}, hz, ho, big, Wd.out_lim(), Wl.LIM(), Wl.LIM3(), Wl.LIMQ(S.p2(15n), {==}), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), P, hp20, hf)

# Exported: the law (PROOF.bend's window_complete)
def WC(+z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +v: Sp.Inflate<z, out, tail>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +big: {Wd.all_ge(ss, 32768) == True{} : Bool}, +d: Nat, +cin: U32, +inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool}, +P: Nat, +hp: {Arr.AR.P2(20n) == P : Nat}, +fuel: Nat, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}) -> {Wd.ok(out, Nat.sub(Pk.lenn(z), Pk.lenn(tail)), Wd.run(fuel, z, ss, d, cin)) == True{} : Bool}:
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hpd, +ht}:
      +T = List.take(&2, U32, z, n)
      +bits = Sp.bits_of(T)
      +hal = Equal.trans(Nat, Dc.r8(S.blen(bits)), Dc.r8(S.blen(S.bbits(T))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), bits, S.bbits(T), C1.bo.eq(T)),
        Equal.trans(Nat, Dc.r8(S.blen(S.bbits(T))), Dc.r8(Ta.d8(Pk.lenn(T))), 0n, Equal.cong(Nat, Nat, w => Dc.r8(w), S.blen(S.bbits(T)), Ta.d8(Pk.lenn(T)), Ta.blen.bb(T)), C13.r8.d8(Pk.lenn(T))))
      +r = C11.blocks.ct(1n+C11.bsz([], bits, out, pad, bl), 0n, S.p2(15n), {==}, [], bits, out, pad, hal, bl, Nt.lt.self(C11.bsz([], bits, out, pad, bl)))
      +hob = C12.blocks.ib(1n+C11.bsz([], bits, out, pad, bl), [], bits, out, pad, bl, Nt.lt.self(C11.bsz([], bits, out, pad, bl)), {==})
      WG(fuel, z, out, tail, ss, d, cin, inp, n, pad, hpd, ht, hz, ho, big, P, hp, hf, hob, r)
