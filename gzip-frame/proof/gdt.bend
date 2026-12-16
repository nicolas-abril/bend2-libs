# The law source_complete (gralha-deflate's PROOF-PLAN.md, "Streaming";
# deflate's wtop/wtop3 are the model). Hand-written. The first input
# window's size k = clamp(|z|, cin - 16) in drive.bend's inputs_ok's two
# modes: the whole input in the first window (k = |z|, eof at once, gd1's
# MW False) or windows of cin = Bd(d) >= 4096 bytes (MW True: full unless
# they reach z's end); TOPG gives gds's CORE these facts and the constants
# (Q = 2^15, lim = out_lim(), the fixed tables); SC is the law.
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hfix.bend as Hx
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wlim.bend as Wl
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/proof/wu64.bend as Wu
import ../../deflate/proof/outbuf.bend as Ob
import ../../u64/u64.bend as U64
import ./gd1.bend as Gq
import ./gds.bend as Gs
import ./gs4.bend as R4
import ./gzwd.bend as Gw
import ./gdz.bend as Gz
import ../../deflate/SPEC.bend as Sp
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# The first input window over U64 sizes: k = clamp(n, cin - 16), n = |z|
# -----------------------------------------------------------------------

def KN(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}) -> {U32.to_nat(U64.clamp(zn, (cin - 16 : U32))) == Nat.min(L, U32.to_nat((cin - 16 : U32))) : Nat}:
  Wu.CLAMP(zn, (cin - 16 : U32), L, hzn)

# k <= |z|
def KZ(+z: List<&2, U32>, +zn: U64.U64, +cin: U32, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))) == False{} : Bool}:
  +L = Pk.lenn(z)
  +Rn = U32.to_nat((cin - 16 : U32))
  Wf.RWR(L, U32.to_nat(U64.clamp(zn, (cin - 16 : U32))), Nat.min(L, Rn), False{}, KN(zn, cin, L, hzn), Nt.le.nlt(Nat.min(L, Rn), L, Wu.MINA(L, Rn)))

# windows of 4096 bytes or more: Bd(d) for 9 < d
def A4K(+d: Nat, +h: {Nat.is_lt(9n, d) == True{} : Bool}) -> {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool}:
  Nt.le.trans(4096n, Arr.C4.Nat.up(10n, 4n), Lk.Bd(d), {==}, Nt.le.rwb(Arr.C4.Nat.up(10n, 4n), Arr.C4.Nat.up(d, 4n), Lk.Bd(d), Equal.sym(Nat, Lk.Bd(d), Arr.C4.Nat.up(d, 4n), Lk.Bd4(d)), Wt.UPG(10n, d, h, 4n)))

def B16L(+Cn: Nat, +h4: {Nat.is_lt(4095n, Cn) == True{} : Bool}) -> {Nat.is_lt(Cn, 16n) == False{} : Bool}:
  Nt.le.nlt(16n, Cn, Nt.le.trans(16n, 4095n, Cn, {==}, Nt.lt.le1(4095n, Cn, h4)))

def BM16(+cin: U32, +Cn: Nat, +hC: {U32.to_nat(cin) == Cn : Nat}, +h4: {Nat.is_lt(4095n, Cn) == True{} : Bool}) -> {U32.to_nat((cin - 16 : U32)) == Nat.sub(Cn, 16n) : Nat}:
  Equal.trans(Nat, U32.to_nat((cin - 16 : U32)), Nat.sub(U32.to_nat(cin), U32.to_nat(16)), Nat.sub(Cn, 16n), Arr.BP.U.sub(cin, 16, Wf.RWL(U32.to_nat(cin), Cn, 16n, False{}, hC, B16L(Cn, h4))),
    Equal.cong(Nat, Nat, x => Nat.sub(x, 16n), U32.to_nat(cin), Cn, hC))

def BS16(+Cn: Nat, +h4: {Nat.is_lt(4095n, Cn) == True{} : Bool}) -> {Nat.add(16n, Nat.sub(Cn, 16n)) == Cn : Nat}:
  DM.add_sub(16n, Cn, B16L(Cn, h4))

# windows of Cn = cin bytes: 16 + k <= Cn
def K16W(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +Cn: Nat, +hC: {U32.to_nat(cin) == Cn : Nat}, +h4: {Nat.is_lt(4095n, Cn) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))), 1n+Cn) == True{} : Bool}:
  +Rn = U32.to_nat((cin - 16 : U32))
  +N = U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))
  +hN = Wf.RWL(N, Nat.min(L, Rn), 1n+Rn, True{}, KN(zn, cin, L, hzn), Wu.MINB(L, Rn))
  +e = Equal.trans(Nat, Nat.add(16n, Rn), Nat.add(16n, Nat.sub(Cn, 16n)), Cn, Equal.cong(Nat, Nat, x => Nat.add(16n, x), Rn, Nat.sub(Cn, 16n), BM16(cin, Cn, hC, h4)), BS16(Cn, h4))
  Nt.le.rwb(Nat.add(16n, N), Nat.add(16n, Rn), Cn, e, Nt.add.le.r(16n, N, Rn, hN))

# windows of Cn = cin bytes: the first is full, or it reaches z's end
def HOR(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +Cn: Nat, +hC: {U32.to_nat(cin) == Cn : Nat}, +h4: {Nat.is_lt(4095n, Cn) == True{} : Bool})
    -> {Bool.or(U64.eq(U64.from_u32(U64.clamp(zn, (cin - 16 : U32))), zn), Nat.is_eq(Nat.add(16n, U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))), Cn)) == True{} : Bool}:
  +k = U64.clamp(zn, (cin - 16 : U32))
  +N = U32.to_nat(k)
  +R = U32.to_nat((cin - 16 : U32))
  +m = Nat.min(L, R)
  +eE = Wu.EQ(U64.from_u32(k), zn, N, L, Wu.FROM32(k), hzn)
  +eR = Equal.trans(Nat, Nat.add(16n, R), Nat.add(16n, Nat.sub(Cn, 16n)), Cn, Equal.cong(Nat, Nat, x => Nat.add(16n, x), R, Nat.sub(Cn, 16n), BM16(cin, Cn, hC, h4)), BS16(Cn, h4))
  Equal.trans(Bool, Bool.or(U64.eq(U64.from_u32(k), zn), Nat.is_eq(Nat.add(16n, N), Cn)), Bool.or(Nat.is_eq(N, L), Nat.is_eq(Nat.add(16n, N), Cn)), True{},
    Equal.cong(Bool, Bool, b => Bool.or(b, Nat.is_eq(Nat.add(16n, N), Cn)), U64.eq(U64.from_u32(k), zn), Nat.is_eq(N, L), eE),
    Equal.trans(Bool, Bool.or(Nat.is_eq(N, L), Nat.is_eq(Nat.add(16n, N), Cn)), Bool.or(Nat.is_eq(m, L), Nat.is_eq(Nat.add(16n, m), Cn)), True{},
      Equal.cong(Nat, Bool, n => Bool.or(Nat.is_eq(n, L), Nat.is_eq(Nat.add(16n, n), Cn)), N, m, KN(zn, cin, L, hzn)),
      Equal.trans(Bool, Bool.or(Nat.is_eq(m, L), Nat.is_eq(Nat.add(16n, m), Cn)), Bool.or(Nat.is_eq(m, L), Nat.is_eq(Nat.add(16n, m), Nat.add(16n, R))), True{},
        Equal.cong(Nat, Bool, c => Bool.or(Nat.is_eq(m, L), Nat.is_eq(Nat.add(16n, m), c)), Cn, Nat.add(16n, R), Equal.sym(Nat, Nat.add(16n, R), Cn, eR)),
        Gq.MIN2(L, R))))

# the whole input: |z| < cin - 16
def WLT(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 16 : U32))) == True{} : Bool}) -> {Nat.is_lt(L, U32.to_nat((cin - 16 : U32))) == True{} : Bool}:
  +R = (cin - 16 : U32)
  Equal.trans(Bool, Nat.is_lt(L, U32.to_nat(R)), U64.lt(zn, U64.from_u32(R)), True{}, Equal.sym(Bool, U64.lt(zn, U64.from_u32(R)), Nat.is_lt(L, U32.to_nat(R)), Wu.LT(zn, U64.from_u32(R), L, U32.to_nat(R), hzn, Wu.FROM32(R))), hl)

# k = |z|
def WN(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 16 : U32))) == True{} : Bool}) -> {U32.to_nat(U64.clamp(zn, (cin - 16 : U32))) == L : Nat}:
  Equal.trans(Nat, U32.to_nat(U64.clamp(zn, (cin - 16 : U32))), Nat.min(L, U32.to_nat((cin - 16 : U32))), L, KN(zn, cin, L, hzn), Wu.MINL(L, U32.to_nat((cin - 16 : U32)), WLT(zn, cin, L, hzn, hl)))

# the whole input: the first window holds all of it
def WEOF(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 16 : U32))) == True{} : Bool}) -> {U64.eq(U64.from_u32(U64.clamp(zn, (cin - 16 : U32))), zn) == True{} : Bool}:
  +k = U64.clamp(zn, (cin - 16 : U32))
  Equal.trans(Bool, U64.eq(U64.from_u32(k), zn), Nat.is_eq(U32.to_nat(k), L), True{}, Wu.EQ(U64.from_u32(k), zn, U32.to_nat(k), L, Wu.FROM32(k), hzn), Wc.NEQ(U32.to_nat(k), L, L, WN(zn, cin, L, hzn, hl), {==}))

# the whole input: 16 + k <= Bd(d)
def A16W(+zn: U64.U64, +cin: U32, +L: Nat, +hzn: {U64.to_nat(zn) == L : Nat}, +hl: {U64.lt(zn, U64.from_u32((cin - 16 : U32))) == True{} : Bool}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +h3: {U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))), 1n+Lk.Bd(d)) == True{} : Bool}:
  +X = Nat.add(L, U32.to_nat(16))
  +hY = Equal.trans(Nat, U64.to_nat(U64.from_u32(U32.shln(4, d))), U32.to_nat(U32.shln(4, d)), Lk.Bd(d), Wu.FROM32(U32.shln(4, d)), Wt.TN4(d, h2))
  +hle = Equal.trans(Bool, Nat.is_le(X, Lk.Bd(d)), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), True{},
    Equal.sym(Bool, U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), Nat.is_le(X, Lk.Bd(d)), Wu.LE(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)), X, Lk.Bd(d), Wu.ADDS(zn, 16, L, hzn, (cin - 16 : U32), WLT(zn, cin, L, hzn, hl)), hY)), h3)
  +hu = Wf.RWL(Nat.add(16n, L), Nat.add(L, 16n), 1n+Lk.Bd(d), True{}, Arr.C4.Nat.add_comm(16n, L), Wt.LEL(Nat.add(L, 16n), Lk.Bd(d), hle))
  Wf.RWL(Nat.add(16n, U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))), Nat.add(16n, L), 1n+Lk.Bd(d), True{}, Equal.cong(Nat, Nat, x => Nat.add(16n, x), U32.to_nat(U64.clamp(zn, (cin - 16 : U32))), L, WN(zn, cin, L, hzn, hl)), hu)

# out_lim() is deflate's wdrive out_lim()
def ELIM() -> {Rr.out_lim() == Wd.out_lim() : U32}:
  {==}

def LIM3R() -> {Nat.is_lt(Nat.add(U32.to_nat(Rr.out_lim()), 15n), Lk.Bd(18n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(Rr.out_lim()), 15n), Lk.Bd(18n)), Nat.is_lt(Nat.add(U32.to_nat(Wd.out_lim()), 15n), Lk.Bd(18n)), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(U32.to_nat(l), 15n), Lk.Bd(18n)), Rr.out_lim(), Wd.out_lim(), ELIM()), Wl.LIM3())

def LIMQR() -> {Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(Rr.out_lim())) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(Rr.out_lim())), Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(Wd.out_lim())), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(Nat.add(S.p2(15n), Nat.add(S.p2(15n), 3n)), 258n), U32.to_nat(l)), Rr.out_lim(), Wd.out_lim(), ELIM()), Wl.LIMQ(S.p2(15n), {==}))

def HQ4() -> {Ob.dd(S.p2(13n)) == S.p2(15n) : Nat}:
  Equal.trans(Nat, Ob.dd(S.p2(13n)), S.p2(2n+13n), S.p2(15n), Wt.P2S(13n), Equal.cong(Nat, Nat, k => S.p2(k), 2n+13n, 15n, {==}))

# the two modes: the whole input in the first window, or windows of
# cin = Bd(d) bytes
def TOPG(+KM: R4.Km, +fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(KM, True{}, z, out), +hbo: {Sp.is_bytes(out) == True{} : Bool}, +hqo: {Nat.is_lt(Pk.lenn(out), 1n+Wc.qm(S.p2(15n), Pk.lenn(z))) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat, a: Bool,
    +ha: {Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, d))))) == a : Bool},
    +h: {Bool.or(a, Bool.and(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))))) == True{} : Bool},
    +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), W) == True{} : Bool},
    +big: {Dr.all_ge(ss, 32768) == True{} : Bool},
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> {Gq.fin(KM, out, Dr.drive(fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 16 : U32)))), Array.new(U32, d, 0), 0), U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 16 : U32)), U64.from_nat(List.length(&2, U32, z)), cin, Rr.out_lim()), ss, U64.zero(), []}, z, Rr.out_lim())) == True{} : Bool}:
  match a:
    case True{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +L = Pk.lenn(z)
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), L, Wu.FROMNAT(List.length(&2, U32, z), W, hW, Wf.RWL(List.length(&2, U32, z), L, W, True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +c1 = Arr.BP.and.l(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)))), ha)
      +r1 = Arr.BP.and.r(U64.lt(zn, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d)))), ha)
      +hd29 = Arr.BP.and.l(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), r1)
      +h3 = Arr.BP.and.r(Nat.is_lt(d, 29n), U64.le(U64.add_u32(zn, 16), U64.from_u32(U32.shln(4, d))), r1)
      +h2 = Wt.LT29b(d, hd29)
      Gs.CORE(KM, fuel, z, out, ch, hbo, ss, d, cin, U64.clamp(zn, (cin - 16 : U32)), zn, hzn, False{}, W, hW, hz, ho, big, hd29, A16W(zn, cin, L, hzn, c1, d, h2, h3), KZ(z, zn, cin, hzn), WEOF(zn, cin, L, hzn, c1),
        Rr.out_lim(), LIM3R(), S.p2(15n), LIMQR(), {==}, S.p2(13n), HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), hqo, P, hp20, hf)
    case False{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +L = Pk.lenn(z)
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), L, Wu.FROMNAT(List.length(&2, U32, z), W, hW, Wf.RWL(List.length(&2, U32, z), L, W, True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +b0 = Arr.BP.and.l(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))), h)
      +r0 = Arr.BP.and.r(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))), h)
      +b1 = Arr.BP.and.l(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din))), r0)
      +r1 = Arr.BP.and.r(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din))), r0)
      +b2 = Arr.BP.and.l(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)), r1)
      +b3 = Arr.BP.and.r(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)), r1)
      +edd = Pk.eq.true(d, din, b0)
      +b1d = Equal.trans(Bool, Nat.is_lt(9n, d), Nat.is_lt(9n, din), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(9n, x), d, din, edd), b1)
      +b2d = Equal.trans(Bool, Nat.is_lt(d, 28n), Nat.is_lt(din, 28n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 28n), d, din, edd), b2)
      +b3d = Equal.trans(Bool, U32.is_eq(cin, U32.shln(4, d)), U32.is_eq(cin, U32.shln(4, din)), True{}, Equal.cong(Nat, Bool, x => U32.is_eq(cin, U32.shln(4, x)), d, din, edd), b3)
      +hd29 = Nt.lt.succ(d, 28n, b2d)
      +h2 = Wt.LT29b(d, hd29)
      +hC = Wt.BCN(cin, d, h2, b3d)
      +h4 = A4K(d, b1d)
      Gs.CORE(KM, fuel, z, out, ch, hbo, ss, d, cin, U64.clamp(zn, (cin - 16 : U32)), zn, hzn, True{}, W, hW, hz, ho, big, hd29, K16W(zn, cin, L, hzn, Lk.Bd(d), hC, h4), KZ(z, zn, cin, hzn), (hC, (h4, HOR(zn, cin, L, hzn, Lk.Bd(d), hC, h4))),
        Rr.out_lim(), LIM3R(), S.p2(15n), LIMQR(), {==}, S.p2(13n), HQ4(), 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==}), hqo, P, hp20, hf)

# Exported: the law (PROOF.bend's source_complete)
def SC(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +big: {Dr.all_ge(ss, 32768) == True{} : Bool}, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +P: Nat, +hp: {Arr.AR.P2(20n) == P : Nat}, +fuel: Nat, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> {Dr.ok(out, Dr.run(fuel, z, ss, d, cin, din)) == True{} : Bool}:
  TOPG(R4.KOk{}, fuel, z, out, v, Gw.GZB(1n+Pk.lenn(z), z, out, Nt.lt.self(Pk.lenn(z)), v), Gz.GRAT(1n+Pk.lenn(z), z, out, S.p2(15n), {==}, Nt.lt.self(Pk.lenn(z)), v), ss, d, cin, din, Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, d))))), {==}, inp, U64.up(64n, 1n), {==}, hz, ho, big, P, hp, hf)
