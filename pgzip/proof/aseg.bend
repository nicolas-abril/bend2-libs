# Lemma A (PAR-PLAN.md 3, A): a segment from a block boundary of the input,
# after any history, against SPEC.bend. The start (seg.bend's start_at: the
# reader at bit j of the key byte, the output window holding the history's
# last bytes) has the window invariant (deflate/proof/wstep's INV) for the
# model of the SPEC derivation of the blocks from the key (cs11's
# blocks.ct, which takes any history and bit offset), so proof/seg.bend's
# SEG runs it to a stop with the invariant.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wmem.bend as Mw
import ../../deflate/proof/enhist.bend as Eh
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wview.bend as Wvw
import ../../deflate/proof/wend.bend as Wn
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wvb.bend as Wv
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/dts.bend as Ds
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../byte-words/words.bend as Words
import ../seg.bend as SG
import ./seg.bend as Sg
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

def EQT(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(a, a), True{}, Equal.cong(Nat, Bool, y => Nat.is_eq(a, y), b, a, Equal.sym(Nat, a, b, e)), Pk.eq.refl(a))

def ADD1(+n: Nat) -> {Nat.add(n, 1n) == 1n+n : Nat}:
  Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, Arr.C4.Nat.add_succ(n, 0n), Equal.cong(Nat, Nat, y => 1n+y, Nat.add(n, 0n), n, Arr.C4.Nat.add_zero(n)))

# The start
# ---------

# the reader at bit jn of byte Bn of the input window (b = Bn as a U32,
# j = jn, Cn = 8 - jn bits of the byte x left in the buffer)
def r0(+b: U32, +Bn: Nat, +j: U32, +Cn: Nat, +x: U32) -> Hb.RS:
  Hb.RS{(b + 1 : U32), U32.shrn(x, U32.to_nat(j)), (8 - j : U32), 1n+Bn, Cn}

def RI0(+b: U32, +Bn: Nat, +hb: {U32.to_nat(b) == Bn : Nat}, +hB: {Nat.is_lt(1n+Bn, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +j: U32, +jn: Nat, +hj: {U32.to_nat(j) == jn : Nat}, +Cn: Nat, +hC: {Nat.add(Cn, jn) == 8n : Nat},
    +x: U32, +hx: {U32.shrn(x, 8n) == 0 : U32}) -> {Hb.rinv(r0(b, Bn, j, Cn, x)) == True{} : Bool}:
  +e1a = Equal.trans(Nat, Nat.add(U32.to_nat(b), U32.to_nat(1)), Nat.add(Bn, 1n), 1n+Bn, Equal.cong(Nat, Nat, y => Nat.add(y, 1n), U32.to_nat(b), Bn, hb), ADD1(Bn))
  +e1 = Equal.trans(Nat, U32.to_nat((b + 1 : U32)), Nat.add(U32.to_nat(b), U32.to_nat(1)), 1n+Bn,
    Arr.BP.U.add(b, 1, Wf.RWL(Nat.add(U32.to_nat(b), U32.to_nat(1)), 1n+Bn, Arr.C4.Nat.up(32n, 1n), True{}, e1a, hB)), e1a)
  +hj8 = Nt.le.rwb(jn, Nat.add(Cn, jn), 8n, hC, Nt.le.addl(Cn, jn))
  +hC8 = Nt.le.rwb(Cn, Nat.add(Cn, jn), 8n, hC, Nt.le.addr(Cn, jn))
  +nj = Wf.RWR(8n, U32.to_nat(j), jn, False{}, hj, Arr.BP.lt.succ.flip(jn, 8n, hj8))
  +eS = Equal.trans(Nat, Nat.sub(8n, jn), Nat.sub(Nat.add(Cn, jn), jn), Cn, Equal.cong(Nat, Nat, y => Nat.sub(y, jn), 8n, Nat.add(Cn, jn), Equal.sym(Nat, Nat.add(Cn, jn), 8n, hC)), Wn.SUBADD(jn, Cn))
  +e2 = Equal.trans(Nat, U32.to_nat((8 - j : U32)), Nat.sub(8n, U32.to_nat(j)), Cn, Arr.BP.U.sub(8, j, nj),
    Equal.trans(Nat, Nat.sub(8n, U32.to_nat(j)), Nat.sub(8n, jn), Cn, Equal.cong(Nat, Nat, y => Nat.sub(8n, y), U32.to_nat(j), jn, hj), eS))
  +eA = Equal.trans(Nat, Nat.add(Cn, U32.to_nat(j)), Nat.add(Cn, jn), 8n, Equal.cong(Nat, Nat, y => Nat.add(Cn, y), U32.to_nat(j), jn, hj), hC)
  +e3 = Equal.trans(U32, U32.shrn(U32.shrn(x, U32.to_nat(j)), Cn), U32.shrn(x, Nat.add(Cn, U32.to_nat(j))), 0, RB.shrn.add(x, U32.to_nat(j), Cn),
    Equal.trans(U32, U32.shrn(x, Nat.add(Cn, U32.to_nat(j))), U32.shrn(x, 8n), 0, Equal.cong(Nat, U32, y => U32.shrn(x, y), Nat.add(Cn, U32.to_nat(j)), 8n, eA), hx))
  +h4 = Nt.lelt(Cn, 8n, 33n, hC8, {==})
  Arr.BP.and.mk(Nat.is_eq(U32.to_nat((b + 1 : U32)), 1n+Bn), Bool.and(Nat.is_eq(U32.to_nat((8 - j : U32)), Cn), Bool.and(U32.is_eq(U32.shrn(U32.shrn(x, U32.to_nat(j)), Cn), 0), Nat.is_lt(Cn, 33n))), EQT(U32.to_nat((b + 1 : U32)), 1n+Bn, e1),
    Arr.BP.and.mk(Nat.is_eq(U32.to_nat((8 - j : U32)), Cn), Bool.and(U32.is_eq(U32.shrn(U32.shrn(x, U32.to_nat(j)), Cn), 0), Nat.is_lt(Cn, 33n)), EQT(U32.to_nat((8 - j : U32)), Cn, e2),
      Arr.BP.and.mk(U32.is_eq(U32.shrn(U32.shrn(x, U32.to_nat(j)), Cn), 0), Nat.is_lt(Cn, 33n),
        Equal.trans(Bool, U32.is_eq(U32.shrn(U32.shrn(x, U32.to_nat(j)), Cn), 0), U32.is_eq(0, 0), True{}, Equal.cong(U32, Bool, y => U32.is_eq(y, 0), U32.shrn(U32.shrn(x, U32.to_nat(j)), Cn), 0, e3), {==}), h4)))

# The input's view from the start reader: the bits from the key on (z's
# bits are Q, the bytes before the key byte, then Jb, its first jn bits,
# then bits), then 16 zero bytes
def VW0(+z: List<&2, U32>, +I: Nat, +Bn: Nat, +hlt: {Nat.is_lt(Nat.add(I, Bn), Pk.lenn(z)) == True{} : Bool},
    +j: U32, +jn: Nat, +hj: {U32.to_nat(j) == jn : Nat}, +Cn: Nat, +hC: {Nat.add(Cn, jn) == 8n : Nat},
    +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Nat.add(I, Bn)) : Nat}, +Jb: List<&2, Bool>, +hJ: {S.blen(Jb) == jn : Nat}, +bits: List<&2, Bool>,
    +hz: {S.bbits(z) == S.app(Q, S.app(Jb, bits)) : List<&2, Bool>}) ->
    {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, 1n+Bn), Cn, U32.shrn(Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, Bn)), U32.to_nat(j))) == S.app(bits, S.bbits(Rd.seg(16n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))) : List<&2, Bool>}:
  +rs = Lk.rev_onto(z, [])
  +Pn = Nat.add(I, Bn)
  +L = Pk.lenn(z)
  +E = Nat.add(L, 16n)
  +x = Pk.Sp(rs, Pn)
  +Z = S.bbits(Rd.seg(16n, rs, Nat.add(Pk.lenn(rs), 0n)))
  +Y = S.app(Jb, bits)
  +R = S.bbits(Rd.seg(Nat.sub(E, 1n+Pn), rs, 1n+Pn))
  +X1 = S.bitsn(jn, x)
  +X2 = S.bitsn(Cn, U32.shrn(x, jn))
  +hPE = Nt.lt.le(L, Pn, E, hlt, Nt.le.addr(L, 16n))
  +eL = Equal.cong(Nat, Nat, m => Nat.sub(Nat.add(m, 16n), Pn), Pk.lenn(rs), L, Lk.ro.len0(z))
  +vs = Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(E, Pn), rs, Pn)), S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(rs), 16n), Pn), rs, Pn)), S.app(Y, Z),
    Equal.cong(Nat, List<&2, Bool>, m => S.bbits(Rd.seg(m, rs, Pn)), Nat.sub(E, Pn), Nat.sub(Nat.add(Pk.lenn(rs), 16n), Pn), Equal.sym(Nat, Nat.sub(Nat.add(Pk.lenn(rs), 16n), Pn), Nat.sub(E, Pn), eL)),
    Ds.VS(0n, z, Pn, Q, hQ, Y, hz))
  +e8 = Equal.cong(Nat, List<&2, Bool>, m => S.bbits(Rd.seg(m, rs, Pn)), Nat.sub(E, Pn), 1n+Nat.sub(E, 1n+Pn), Rd.sub.s(E, Pn, hPE))
  +ea = Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, x), R), S.bbits(Rd.seg(Nat.sub(E, Pn), rs, Pn)), S.app(Y, Z), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(E, Pn), rs, Pn)), S.app(S.bitsn(8n, x), R), e8), vs)
  +hJC = Equal.trans(Nat, Nat.add(jn, Cn), Nat.add(Cn, jn), 8n, Arr.C4.Nat.add_comm(jn, Cn), hC)
  +es = Equal.trans(List<&2, Bool>, S.bitsn(8n, x), S.bitsn(Nat.add(jn, Cn), x), S.app(X1, X2), Equal.cong(Nat, List<&2, Bool>, m => S.bitsn(m, x), 8n, Nat.add(jn, Cn), Equal.sym(Nat, Nat.add(jn, Cn), 8n, hJC)), RB.split(jn, Cn, x))
  +eb = Equal.trans(List<&2, Bool>, S.app(X1, S.app(X2, R)), S.app(S.app(X1, X2), R), S.app(Jb, S.app(bits, Z)),
    Equal.sym(List<&2, Bool>, S.app(S.app(X1, X2), R), S.app(X1, S.app(X2, R)), RB.app.assoc(X1, X2, R)),
    Equal.trans(List<&2, Bool>, S.app(S.app(X1, X2), R), S.app(S.bitsn(8n, x), R), S.app(Jb, S.app(bits, Z)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, R), S.app(X1, X2), S.bitsn(8n, x), Equal.sym(List<&2, Bool>, S.bitsn(8n, x), S.app(X1, X2), es)),
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, x), R), S.app(Y, Z), S.app(Jb, S.app(bits, Z)), ea, RB.app.assoc(Jb, bits, Z))))
  +ec = RB.cancel.r(X1, S.app(X2, R), Jb, S.app(bits, Z), Equal.trans(Nat, S.blen(X1), jn, S.blen(Jb), RB.bits.len(jn, x), Equal.sym(Nat, S.blen(Jb), jn, hJ)), eb)
  +eP = Arr.C4.Nat.add_succ(I, Bn)
  +ev = Equal.cong(Nat, List<&2, Bool>, p => S.app(S.bitsn(Cn, U32.shrn(x, U32.to_nat(j))), S.bbits(Rd.seg(Nat.sub(E, p), rs, p))), Nat.add(I, 1n+Bn), 1n+Pn, eP)
  +ej = Equal.cong(Nat, List<&2, Bool>, k => S.app(S.bitsn(Cn, U32.shrn(x, k)), R), U32.to_nat(j), jn, hj)
  Equal.trans(List<&2, Bool>, Rd.VW(rs, E, Nat.add(I, 1n+Bn), Cn, U32.shrn(x, U32.to_nat(j))), S.app(S.bitsn(Cn, U32.shrn(x, U32.to_nat(j))), R), S.app(bits, Z), ev,
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(Cn, U32.shrn(x, U32.to_nat(j))), R), S.app(X2, R), S.app(bits, Z), ej, ec))

def C13r8(+m: Nat) -> {Dc.r8(Ta.d8(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      C13r8(q)

# 16 zero bytes past the input: 128 bits
def ZL(+rs: List<&2, U32>, +P: Nat) -> {S.blen(S.bbits(Rd.seg(16n, rs, P))) == 128n : Nat}:
  Ta.blen.bb(Rd.seg(16n, rs, P))

# the model's end and the tail are a whole number of bytes: from jn + |bits|
# (z's bits are Q, a whole number of bytes, then Jb, jn bits, then bits)
def AL0(+z: List<&2, U32>, +Pn: Nat, +jn: Nat, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(Pn) : Nat}, +Jb: List<&2, Bool>, +hJ: {S.blen(Jb) == jn : Nat}, +bits: List<&2, Bool>,
    +hz: {S.bbits(z) == S.app(Q, S.app(Jb, bits)) : List<&2, Bool>}) -> {Dc.r8(Nat.add(jn, S.blen(bits))) == 0n : Nat}:
  +X = Nat.add(jn, S.blen(bits))
  +eB = Equal.trans(Nat, Ta.d8(Pk.lenn(z)), S.blen(S.bbits(z)), Nat.add(Ta.d8(Pn), X), Equal.sym(Nat, S.blen(S.bbits(z)), Ta.d8(Pk.lenn(z)), Ta.blen.bb(z)),
    Equal.trans(Nat, S.blen(S.bbits(z)), S.blen(S.app(Q, S.app(Jb, bits))), Nat.add(Ta.d8(Pn), X), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(z), S.app(Q, S.app(Jb, bits)), hz),
      Equal.trans(Nat, S.blen(S.app(Q, S.app(Jb, bits))), Nat.add(S.blen(Q), S.blen(S.app(Jb, bits))), Nat.add(Ta.d8(Pn), X), Ta.blen.app(Q, S.app(Jb, bits)),
        Equal.trans(Nat, Nat.add(S.blen(Q), S.blen(S.app(Jb, bits))), Nat.add(Ta.d8(Pn), S.blen(S.app(Jb, bits))), Nat.add(Ta.d8(Pn), X), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(S.app(Jb, bits))), S.blen(Q), Ta.d8(Pn), hQ),
          Equal.cong(Nat, Nat, y => Nat.add(Ta.d8(Pn), y), S.blen(S.app(Jb, bits)), X,
            Equal.trans(Nat, S.blen(S.app(Jb, bits)), Nat.add(S.blen(Jb), S.blen(bits)), X, Ta.blen.app(Jb, bits), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(bits)), S.blen(Jb), jn, hJ)))))))
  Equal.trans(Nat, Dc.r8(X), Dc.r8(Nat.add(Dc.r8(Ta.d8(Pn)), X)), 0n, Equal.cong(Nat, Nat, y => Dc.r8(Nat.add(y, X)), 0n, Dc.r8(Ta.d8(Pn)), Equal.sym(Nat, Dc.r8(Ta.d8(Pn)), 0n, C13r8(Pn))),
    Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(Ta.d8(Pn)), X)), Dc.r8(Nat.add(Ta.d8(Pn), X)), 0n, Equal.sym(Nat, Dc.r8(Nat.add(Ta.d8(Pn), X)), Dc.r8(Nat.add(Dc.r8(Ta.d8(Pn)), X)), Dc.r8.add(Ta.d8(Pn), X)),
      Equal.trans(Nat, Dc.r8(Nat.add(Ta.d8(Pn), X)), Dc.r8(Ta.d8(Pk.lenn(z))), 0n, Equal.cong(Nat, Nat, y => Dc.r8(y), Nat.add(Ta.d8(Pn), X), Ta.d8(Pk.lenn(z)), Equal.sym(Nat, Ta.d8(Pk.lenn(z)), Nat.add(Ta.d8(Pn), X), eB)), C13r8(Pk.lenn(z)))))

# the start snapshot: before a block header at the key, the model the
# blocks fs (paddings ps) from bit offset jn, not after a final block
def sh0(+z: List<&2, U32>, +I: Nat, +N: Nat, +b: U32, +Bn: Nat, +j: U32, +jn: Nat, +Cn: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> Ws.Sp:
  Ws.SH{r0(b, Bn, j, Cn, Pk.Sp(Wp.win(z, I, N), Bn)), jn, fs, ps, False{}}

# 16 zero bytes' bits past z
def Z16(+z: List<&2, U32>) -> List<&2, Bool>:
  S.bbits(Rd.seg(16n, Lk.rev_onto(z, []), Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 0n)))

# Exported: the start has the invariant, for a model (fs, ps) of the
# blocks from the key: bits == encp ++ rest, the paddings ok, well formed
# after the history H (H most recent first is the window os, then the
# dropped G), not empty, writing out2 after H. T: rest, then 16 zero
# bytes; F: out2, most recent first.
def ASTART(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +b: U32, +Bn: Nat, +hb: {U32.to_nat(b) == Bn : Nat}, +hB: {Nat.is_lt(1n+Bn, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hBN: {Nat.is_lt(Bn, N) == True{} : Bool},
    +j: U32, +jn: Nat, +hj: {U32.to_nat(j) == jn : Nat}, +Cn: Nat, +hC: {Nat.add(Cn, jn) == 8n : Nat},
    +Qb: List<&2, Bool>, +hQb: {S.blen(Qb) == Ta.d8(Nat.add(I, Bn)) : Nat}, +Jb: List<&2, Bool>, +hJ: {S.blen(Jb) == jn : Nat}, +bits: List<&2, Bool>,
    +hz: {S.bbits(z) == S.app(Qb, S.app(Jb, bits)) : List<&2, Bool>},
    +Q: Nat, +H: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hbs: {bits == S.app(St.encp(fs, ps, jn), rest) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, jn) == True{} : Bool},
    +hw: {Dc.wfg(fs, St.onto(H, []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hs: {St.sem(fs, St.onto(H, [])) == St.onto(out2, []) : List<&2, U32>},
    +os: List<&2, U32>, +G: List<&2, U32>, +eH: {St.onto(H, []) == Lk.lapp(os, G) : List<&2, U32>}, +pos: U32, +hpos: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +hm: {Mw.mwm(Wm.MH{jn, fs, ps}, os, mfl, Q) == True{} : Bool})
    -> Ws.INV(mfl, 16n, z, I, N, eof, S.app(rest, Z16(z)), Q, St.onto(out2, []), G, os, pos, sh0(z, I, N, b, Bn, j, jn, Cn, fs, ps)):
  +rs = Lk.rev_onto(z, [])
  +Pn = Nat.add(I, Bn)
  +x = Pk.Sp(Wp.win(z, I, N), Bn)
  +r = r0(b, Bn, j, Cn, x)
  +Z = Z16(z)
  +E = St.encp(fs, ps, jn)
  +ri = RI0(b, Bn, hb, hB, j, jn, hj, Cn, hC, x, Rd.Sp.hi(Wp.win(z, I, N), Bn))
  +hP = Equal.trans(Bool, Bool.and(Bool.not(eof), Nat.is_lt(N, 1n+Bn)), Bool.and(Bool.not(eof), False{}), False{},
    Equal.cong(Bool, Bool, c => Bool.and(Bool.not(eof), c), Nat.is_lt(N, 1n+Bn), False{}, Arr.BP.lt.succ.flip(1n+Bn, N, hBN)), RB.and.f(Bool.not(eof)))
  +hlt = Nt.LTLE(Pn, Nat.add(I, N), Pk.lenn(z), Ws.LTL(I, Bn, N, hBN), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI))
  +ex = Wvw.SPW(z, I, N, Bn, hBN)
  +v0 = VW0(z, I, Bn, hlt, j, jn, hj, Cn, hC, Qb, hQb, Jb, hJ, bits, hz)
  +hV = Equal.trans(List<&2, Bool>, Rd.VW(rs, Nat.add(Pk.lenn(z), 16n), Nat.add(I, 1n+Bn), Cn, U32.shrn(x, U32.to_nat(j))), Rd.VW(rs, Nat.add(Pk.lenn(z), 16n), Nat.add(I, 1n+Bn), Cn, U32.shrn(Pk.Sp(rs, Pn), U32.to_nat(j))), S.app(E, S.app(rest, Z)),
    Equal.cong(U32, List<&2, Bool>, y => Rd.VW(rs, Nat.add(Pk.lenn(z), 16n), Nat.add(I, 1n+Bn), Cn, U32.shrn(y, U32.to_nat(j))), x, Pk.Sp(rs, Pn), ex),
    Equal.trans(List<&2, Bool>, Rd.VW(rs, Nat.add(Pk.lenn(z), 16n), Nat.add(I, 1n+Bn), Cn, U32.shrn(Pk.Sp(rs, Pn), U32.to_nat(j))), S.app(bits, Z), S.app(E, S.app(rest, Z)), v0,
      Equal.trans(List<&2, Bool>, S.app(bits, Z), S.app(S.app(E, rest), Z), S.app(E, S.app(rest, Z)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Z), bits, S.app(E, rest), hbs), RB.app.assoc(E, rest, Z))))
  +hW = Equal.trans(Bool, Dc.wfg(fs, Lk.lapp(os, G), Q), Dc.wfg(fs, St.onto(H, []), Q), True{}, Equal.cong(List<&2, U32>, Bool, h => Dc.wfg(fs, h, Q), Lk.lapp(os, G), St.onto(H, []), Equal.sym(List<&2, U32>, St.onto(H, []), Lk.lapp(os, G), eH)), hw)
  +hS = Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(os, G)), St.sem(fs, St.onto(H, [])), St.onto(out2, []), Equal.cong(List<&2, U32>, List<&2, U32>, h => St.sem(fs, h), Lk.lapp(os, G), St.onto(H, []), Equal.sym(List<&2, U32>, St.onto(H, []), Lk.lapp(os, G), eH)), hs)
  +a0 = AL0(z, Pn, jn, Qb, hQb, Jb, hJ, bits, hz)
  +eLb = Equal.trans(Nat, S.blen(bits), S.blen(S.app(E, rest)), Nat.add(S.blen(E), S.blen(rest)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), bits, S.app(E, rest), hbs), Ta.blen.app(E, rest))
  +M = Nat.add(jn, S.blen(E))
  +eT = Equal.trans(Nat, S.blen(S.app(rest, Z)), Nat.add(S.blen(rest), S.blen(Z)), Nat.add(S.blen(rest), 128n), Ta.blen.app(rest, Z), Equal.cong(Nat, Nat, y => Nat.add(S.blen(rest), y), S.blen(Z), 128n, ZL(rs, Nat.add(Pk.lenn(rs), 0n))))
  +eM = Equal.trans(Nat, Nat.add(M, S.blen(S.app(rest, Z))), Nat.add(M, Nat.add(S.blen(rest), 128n)), Nat.add(Nat.add(jn, S.blen(bits)), 128n), Equal.cong(Nat, Nat, y => Nat.add(M, y), S.blen(S.app(rest, Z)), Nat.add(S.blen(rest), 128n), eT),
    Equal.trans(Nat, Nat.add(M, Nat.add(S.blen(rest), 128n)), Nat.add(Nat.add(M, S.blen(rest)), 128n), Nat.add(Nat.add(jn, S.blen(bits)), 128n), Equal.sym(Nat, Nat.add(Nat.add(M, S.blen(rest)), 128n), Nat.add(M, Nat.add(S.blen(rest), 128n)), Arr.C4.Nat.add_assoc(M, S.blen(rest), 128n)),
      Equal.cong(Nat, Nat, y => Nat.add(y, 128n), Nat.add(M, S.blen(rest)), Nat.add(jn, S.blen(bits)),
        Equal.trans(Nat, Nat.add(M, S.blen(rest)), Nat.add(jn, Nat.add(S.blen(E), S.blen(rest))), Nat.add(jn, S.blen(bits)), Arr.C4.Nat.add_assoc(jn, S.blen(E), S.blen(rest)),
          Equal.cong(Nat, Nat, y => Nat.add(jn, y), Nat.add(S.blen(E), S.blen(rest)), S.blen(bits), Equal.sym(Nat, S.blen(bits), Nat.add(S.blen(E), S.blen(rest)), eLb))))))
  +X = Nat.add(jn, S.blen(bits))
  +hal = Equal.trans(Nat, Dc.r8(Nat.add(M, S.blen(S.app(rest, Z)))), Dc.r8(Nat.add(X, 128n)), 0n, Equal.cong(Nat, Nat, y => Dc.r8(y), Nat.add(M, S.blen(S.app(rest, Z))), Nat.add(X, 128n), eM),
    Equal.trans(Nat, Dc.r8(Nat.add(X, 128n)), Dc.r8(Nat.add(Nat.mul(16n, 8n), X)), 0n, Equal.cong(Nat, Nat, y => Dc.r8(y), Nat.add(X, 128n), Nat.add(128n, X), Arr.C4.Nat.add_comm(X, 128n)),
      Equal.trans(Nat, Dc.r8(Nat.add(Nat.mul(16n, 8n), X)), Dc.r8(X), 0n, Dc.r8.m8(16n, X), a0)))
  +hPX = Equal.cong(Bool, Bool, c => Dc.beq(False{}, c), Dc.isnilF(fs), False{}, hne)
  (((ri, (hP, (hV, (hpos, (hg, (Eh.and.tt(Dc.wfg(fs, Lk.lapp(os, G), Q), Mw.mwm(Wm.MH{jn, fs, ps}, os, mfl, Q), hW, hm), hS)))))), (hps, (hal, hPX))))

def LTT(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Nt.lelt(a, b, c, Nt.lt.le1(a, b, h1), h2)

# The code's start (seg.bend's start_at) is the start snapshot's state
def STA(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +e: Nat, +os: List<&2, U32>, +pos: U32,
    +b: U32, +Bn: Nat, +hb: {U32.to_nat(b) == Bn : Nat}, +hBN: {Nat.is_lt(Bn, N) == True{} : Bool}, +j: U32, +jn: Nat, +Cn: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) ->
    {SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos) == Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, sh0(z, I, N, b, Bn, j, jn, Cn, fs, ps), Ws.KL{}) : W.Wz}:
  +wn = Wp.win(z, I, N)
  +hBd = LTT(Bn, N, Lk.Bd(d), hBN, hNd)
  +hL = Nt.lelt(Pk.lenn(wn), N, Lk.Bd(d), Equal.trans(Bool, Nat.is_lt(Pk.lenn(wn), 1n+N), Nat.is_lt(Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, I), N)), 1n+N), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+N), Pk.lenn(wn), Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, I), N)), Lk.ro.len0(List.take(&2, U32, List.drop(&2, U32, z, I), N))), Wt.TKL(List.drop(&2, U32, z, I), N)), hNd)
  +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(Pk.packr(d, wn)), b), (Arr.AR.toArr(Pk.packr(d, wn)), Pk.M.byte(d, Pk.packr(d, wn), Bn)), (Arr.AR.toArr(Pk.packr(d, wn)), Pk.Sp(wn, Bn)), Lk.bt(d, hd, Pk.packr(d, wn), Pk.packr.perf(d, wn), b, Bn, hb, hBd),
    Equal.cong(U32, Array<U32> & U32, y => (Arr.AR.toArr(Pk.packr(d, wn)), y), Pk.M.byte(d, Pk.packr(d, wn), Bn), Pk.Sp(wn, Bn), Pk.Read(d, wn, Bn, Pk.q4.lt(Bn, Arr.AR.P2(d), hBd), hL)))
  Equal.cong(Array<U32> & U32, W.Wz, r => SG.st_go(r, b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Words.byte_at(Arr.AR.toArr(Pk.packr(d, wn)), b), (Arr.AR.toArr(Pk.packr(d, wn)), Pk.Sp(wn, Bn)), eb)

def ENB(eof: Bool, +N: Nat, +B: Nat, +h: {Nat.is_lt(Wr.ew(16n, eof, N), B) == True{} : Bool}) -> {Nat.is_lt(N, B) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.lelt(N, Nat.add(N, 16n), B, Nt.le.addr(N, 16n), h)
    case False{}:
      h

# Exported: lemma A with the model given. From the key (bit jn of byte Bn
# of the input window z[I, I + N)), after the history H (the output window
# os, most recent first, then G), the code's segment (seg, with wdrive's
# fuel) keeps the invariant for the rest of the blocks and stops: at the
# stream's end, at a boundary at or past stop, full, or short of input.
def AM(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(16n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32,
    +b: U32, +Bn: Nat, +hb: {U32.to_nat(b) == Bn : Nat}, +hBN: {Nat.is_lt(Bn, N) == True{} : Bool},
    +j: U32, +jn: Nat, +hj: {U32.to_nat(j) == jn : Nat}, +Cn: Nat, +hC: {Nat.add(Cn, jn) == 8n : Nat},
    +Qb: List<&2, Bool>, +hQb: {S.blen(Qb) == Ta.d8(Nat.add(I, Bn)) : Nat}, +Jb: List<&2, Bool>, +hJ: {S.blen(Jb) == jn : Nat}, +bits: List<&2, Bool>,
    +hz: {S.bbits(z) == S.app(Qb, S.app(Jb, bits)) : List<&2, Bool>},
    +H: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hbs: {bits == S.app(St.encp(fs, ps, jn), rest) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, jn) == True{} : Bool},
    +hw: {Dc.wfg(fs, St.onto(H, []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hs: {St.sem(fs, St.onto(H, [])) == St.onto(out2, []) : List<&2, U32>},
    +os: List<&2, U32>, +G: List<&2, U32>, +eH: {St.onto(H, []) == Lk.lapp(os, G) : List<&2, U32>}, +pos: U32, +hpos: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +hm: {Mw.mwm(Wm.MH{jn, fs, ps}, os, mfl, Q) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}) -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(mfl, 16n, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, mfl), z, I, N, n, d, eof, e, Q, S.app(rest, Z16(z)), St.onto(out2, []), G, lim, stop, os, y)>:
  +hNd = ENB(eof, N, Lk.Bd(d), hEd)
  +h32 = LTT(N, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hNd, Lk.Bd.lt(d, h2))
  +hB = Nt.lelt(1n+Bn, N, Arr.C4.Nat.up(32n, 1n), hBN, h32)
  +inv = ASTART(mfl, z, I, N, eof, hzI, b, Bn, hb, hB, hBN, j, jn, hj, Cn, hC, Qb, hQb, Jb, hJ, bits, hz, Q, H, out2, rest, fs, ps, hbs, hps, hw, hne, hs, os, G, eH, pos, hpos, hg, hm)
  +s0 = sh0(z, I, N, b, Bn, j, jn, Cn, fs, ps)
  +hf = Wv.VB(16n, {==}, z, I, N, eof, n, hn, lim, Ws.srd(s0), Ws.INV.R(mfl, 16n, z, I, N, eof, S.app(rest, Z16(z)), Q, St.onto(out2, []), os, G, pos, s0, inv))
  +hT = Wf.RWL(S.blen(S.app(rest, Z16(z))), Nat.add(S.blen(rest), S.blen(Z16(z))), 128n, False{}, Ta.blen.app(rest, Z16(z)), Lk.ge.addl(S.blen(rest), S.blen(Z16(z)), 128n, {==}))
  +rn = Sg.SEG(mfl, Wd.wfuel(n, lim), 16n, {==}, z, I, N, n, d, eof, e, lim, Q, S.app(rest, Z16(z)), St.onto(out2, []), G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, s0, inv, hO, hf)
  Sg.RQT(mfl, 16n, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, mfl), SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, sh0(z, I, N, b, Bn, j, jn, Cn, fs, ps), Ws.KL{}), lim, eof, stop, mfl),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, mfl), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, sh0(z, I, N, b, Bn, j, jn, Cn, fs, ps), Ws.KL{}), STA(z, I, N, n, d, hd, hNd, e, os, pos, b, Bn, hb, hBN, j, jn, Cn, fs, ps)),
    z, I, N, n, d, eof, e, Q, S.app(rest, Z16(z)), St.onto(out2, []), G, lim, stop, os, os, ([], {==}), rn)

# lemma A with the model of the SPEC blocks (cs11's blocks.ct) given
def ASPEC.go(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(16n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32,
    +b: U32, +Bn: Nat, +hb: {U32.to_nat(b) == Bn : Nat}, +hBN: {Nat.is_lt(Bn, N) == True{} : Bool},
    +j: U32, +jn: Nat, +hj: {U32.to_nat(j) == jn : Nat}, +Cn: Nat, +hC: {Nat.add(Cn, jn) == 8n : Nat},
    +Qb: List<&2, Bool>, +hQb: {S.blen(Qb) == Ta.d8(Nat.add(I, Bn)) : Nat}, +Jb: List<&2, Bool>, +hJ: {S.blen(Jb) == jn : Nat}, +bits: List<&2, Bool>,
    +hz: {S.bbits(z) == S.app(Qb, S.app(Jb, bits)) : List<&2, Bool>},
    +H: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +kd: Sp.Blocks<H, bits, out2, rest>,
    +os: List<&2, U32>, +G: List<&2, U32>, +eH: {St.onto(H, []) == Lk.lapp(os, G) : List<&2, U32>}, +pos: U32, +hpos: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +r: C11.BsTy(jn, Q, H, bits, out2, rest)) -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(0, 16n, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, 0), z, I, N, n, d, eof, e, Q, S.app(rest, Z16(z)), St.onto(out2, []), G, lim, stop, os, y)>:
  match r:
    case (+fs, +r1):
      match r1:
        case (+ps, +r2):
          match r2:
            case (+hbs, +r3):
              match r3:
                case (+hps, +r4):
                  match r4:
                    case (+hw, +r5):
                      match r5:
                        case (+hne, +hs):
                          AM(0, z, I, N, n, d, eof, e, lim, Q, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, b, Bn, hb, hBN, j, jn, hj, Cn, hC, Qb, hQb, Jb, hJ, bits, hz, H, out2, rest, fs, ps, hbs, hps, hw, hne, hs, os, G, eH, pos, hpos, hg, Wh.MW0(Wm.MH{jn, fs, ps}, os, G, Q, hQ, hg, Equal.trans(Bool, Dc.wfg(fs, Lk.lapp(os, G), Q), Dc.wfg(fs, St.onto(H, []), Q), True{}, Equal.cong(List<&2, U32>, Bool, h => Dc.wfg(fs, h, Q), Lk.lapp(os, G), St.onto(H, []), Equal.sym(List<&2, U32>, St.onto(H, []), Lk.lapp(os, G), eH)), hw)), hO)


# Exported: lemma A (PAR-PLAN.md 3). z's input window z[I, I + N) holds a
# block boundary at bit jn of its byte Bn; from there SPEC.bend's blocks
# (S.Blocks, any history H, whose last bytes the output window os holds)
# decode to out2, then rest. The code's segment from that key (seg.bend's
# start_at and seg, with wdrive's fuel) keeps wstep's invariant for them:
# the blocks left write out2 (F) from the output so far, the reader is on
# their bits, then rest and 16 zero bytes (T); and it stops: at the end,
# at a block boundary at or past stop, full (lim), or at the view's end.
def ASPEC(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(16n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32,
    +b: U32, +Bn: Nat, +hb: {U32.to_nat(b) == Bn : Nat}, +hBN: {Nat.is_lt(Bn, N) == True{} : Bool},
    +j: U32, +jn: Nat, +hj: {U32.to_nat(j) == jn : Nat}, +Cn: Nat, +hC: {Nat.add(Cn, jn) == 8n : Nat},
    +Qb: List<&2, Bool>, +hQb: {S.blen(Qb) == Ta.d8(Nat.add(I, Bn)) : Nat}, +Jb: List<&2, Bool>, +hJ: {S.blen(Jb) == jn : Nat}, +bits: List<&2, Bool>,
    +hz: {S.bbits(z) == S.app(Qb, S.app(Jb, bits)) : List<&2, Bool>},
    +H: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +kd: Sp.Blocks<H, bits, out2, rest>,
    +os: List<&2, U32>, +G: List<&2, U32>, +eH: {St.onto(H, []) == Lk.lapp(os, G) : List<&2, U32>}, +pos: U32, +hpos: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}) -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(0, 16n, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, 0), z, I, N, n, d, eof, e, Q, S.app(rest, Z16(z)), St.onto(out2, []), G, lim, stop, os, y)>:
  +hal = AL0(z, Nat.add(I, Bn), jn, Qb, hQb, Jb, hJ, bits, hz)
  ASPEC.go(z, I, N, n, d, eof, e, lim, Q, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, b, Bn, hb, hBN, j, jn, hj, Cn, hC, Qb, hQb, Jb, hJ, bits, hz, H, out2, rest, kd, os, G, eH, pos, hpos, hg, hO, C11.blocks.ct(1n+C11.bsz(H, bits, out2, rest, kd), jn, Q, hQ, H, bits, out2, rest, hal, kd, Lk.lt.self(C11.bsz(H, bits, out2, rest, kd))))
