# Soundness S5, the law window_sound (PROOF-PLAN xsd 28): a drive that
# says done ended a stream SPEC.bend accepts. SOUND.m: the drive's first
# state is completeness's snapshot (wput's PB0, as wtop2's CORE) with JW
# (the input modes' facts as wtop3's TOPW reads them: d < 29, k + 17 <=
# Bd(d), k <= |z| unless the input's end, wdv's MF), so s5dr's DRV gives
# RT there and s5rest's START the stream. The proof's view is zv with k =
# 2^17 zero bytes (no program change); its one size fact is |z| + 2^17 <
# 2^64 (SOUND), from |z| < 2^63 (window_sound.sz1) or |z| + Bd(d) + 2^17
# < 2^64 (window_sound.sz2) by fsize's SZ1 / SZ2.
import Base
import ../SPEC.bend as S
import ./spec.bend as Sx
import ./hblock.bend as Hb
import ./stream.bend as St
import ./hfix.bend as Hx
import ./wstep.bend as Ws
import ./wput.bend as Wp
import ./wfill.bend as Wf
import ./wdv.bend as Wv
import ./wlim.bend as Wl
import ./wtop.bend as Wt
import ./wu64.bend as Wu
import ./wrun.bend as Wr
import ./fsize.bend as Fsz
import ./s5rest.bend as S5r
import ./s5j.bend as J
import ./s5dr.bend as Dr
import ../wdrive.bend as Wd
import ../window.bend as W
import ../deflate.bend as D
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# The first state
# ---------------

# the first reader is within the view (spelled for an abstract k: the
# conversion on the closed 2^17 overflows the checker's stack)
def HPW0(+k: Nat, +eof: Bool, +N: Nat, +s: Ws.Sp, +h: {Hb.rP(Ws.srd(s)) == 0n : Nat}) -> {Nat.is_lt(Wr.ew(k, eof, N), Hb.rP(Ws.srd(s))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Wr.ew(k, eof, N), Hb.rP(Ws.srd(s))), Nat.is_lt(Wr.ew(k, eof, N), 0n), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Wr.ew(k, eof, N), y), Hb.rP(Ws.srd(s)), 0n, h), Nt.le.nlt(0n, Wr.ew(k, eof, N), {==}))

# s5rest's START at the first snapshot (for an abstract k, as HPW0)
def TOS(+z: List<&2, U32>, +isb: {S.is_bytes(z) == True{} : Bool}, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +Q: Nat, +eQ: {Sx.p2(15n) == Q : Nat}, t: J.RTS(z, k, zn, Q, 0n, 0n, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, [], [], False{}})) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>:
  S5r.START(z, isb, k, zn, hzn, Q, eQ, t)

# Exported: the drive from the first window (k = kw bytes, the modes'
# facts) said done: the stream
def SOUND.m(+fuel: Nat, +z: List<&2, U32>, +isb: {S.is_bytes(z) == True{} : Bool}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +kw: U32, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +w: Bool, +hk17: {Nat.is_lt(Nat.add(17n, U32.to_nat(kw)), 1n+Lk.Bd(d)) == True{} : Bool}, +hkz: {Nat.is_lt(Pk.lenn(z), U32.to_nat(kw)) == False{} : Bool},
    +mf: Wv.MF(w, U64.eq(U64.from_u32(kw), zn), U32.to_nat(kw), cin, d), +lim: U32, +elim: {Wd.out_lim() == lim : U32}, +hv: {J.dd(Wd.drive(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, z, zn, cin, Wd.out_lim())) == True{} : Bool}) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>:
  +N = U32.to_nat(kw)
  +hvl = Equal.trans(Bool, J.dd(Wd.drive(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, z, zn, cin, lim)), J.dd(Wd.drive(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, z, zn, cin, Wd.out_lim())), True{}, Equal.cong(U32, Bool, l => J.dd(Wd.drive(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, z, zn, cin, l)), lim, Wd.out_lim(), Equal.sym(U32, Wd.out_lim(), lim, elim)), hv)
  +hlim = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)), Nat.is_lt(Nat.add(U32.to_nat(Wd.out_lim()), 15n), Lk.Bd(18n)), True{}, Equal.cong(U32, Bool, l => Nat.is_lt(Nat.add(U32.to_nat(l), 15n), Lk.Bd(18n)), lim, Wd.out_lim(), Equal.sym(U32, Wd.out_lim(), lim, elim)), Wl.LIM())
  +eofx = U64.eq(U64.from_u32(kw), zn)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +hNd = Nt.lelt(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hk17)
  +hb = Wf.RWL(Pk.lenn(Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(kw)), [])), Pk.lenn(List.take(&2, U32, z, U32.to_nat(kw))), Lk.Bd(d), True{}, Lk.ro.len0(List.take(&2, U32, z, U32.to_nat(kw))), Nt.lelt(Pk.lenn(List.take(&2, U32, z, U32.to_nat(kw))), N, Lk.Bd(d), Wt.TKL(z, N), hNd))
  +hE = Equal.sym(Bool, eofx, Nat.is_eq(N, Pk.lenn(z)), Wu.EQ(U64.from_u32(kw), zn, N, Pk.lenn(z), Wu.FROM32(kw), hzn))
  +eW = Equal.trans(W.Wz, W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))), 0, kw, 0, 0}, Array.new(U32, 18n, 0), 0, W.PHead{}, False{}}, Ws.wz(d, Wp.win(z, 0n, N), kw, 18n, [], 0, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, [], [], False{}}, Ws.KL{}),
    Equal.cong(Array<U32>, W.Wz, a => W.Wz{D.Br{a, 0, kw, 0, 0}, Array.new(U32, 18n, 0), 0, W.PHead{}, False{}}, Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))),
      Equal.trans(Array<U32>, Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(kw)), []))), Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))), Wp.PB0(List.take(&2, U32, z, U32.to_nat(kw)), d, hd, h2, hb),
        Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(List.take(&2, U32, l, N), []))), z, List.drop(&2, U32, z, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, z, 0n), z, Wt.DROP0(z))))),
    Equal.cong(Array<U32>, W.Wz, b => W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))), 0, kw, 0, 0}, b, 0, W.PHead{}, False{}}, Array.new(U32, 18n, 0), Arr.AR.toArr(Pk.Zt(18n)), Pk.Zt.new(18n)))
  +hv2 = J.DDE(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, Wd.DQ{Ws.wz(d, Wp.win(z, 0n, N), kw, 18n, [], 0, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, [], [], False{}}, Ws.KL{}), U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, Equal.cong(W.Wz, Wd.Ds, y => Wd.DQ{y, U64.zero(), U64.eq(U64.from_u32(kw), zn), ss, U64.zero(), []}, W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(kw)), Array.new(U32, d, 0), 0), 0, kw, 18n), Ws.wz(d, Wp.win(z, 0n, N), kw, 18n, [], 0, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, [], [], False{}}, Ws.KL{}), eW), z, zn, cin, lim, hvl)
  +hPw = HPW0(Arr.AR.P2(17n), eofx, N, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, [], [], False{}}, {==})
  t = Dr.DRV(fuel, z, Arr.AR.P2(17n), zn, hzn, hzk, Sx.p2(15n), d, hd, h2, 18n, {==}, {==}, cin, lim, hlim, w, {==}, hd29, {==}, 9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(Sx.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(Sx.p2(15n), {==}, St.fixdst(), {==}), {==}, 0n, N, kw, U64.zero(), eofx, ss, U64.zero(), [], [], 0, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, [], [], False{}}, 0n, J.JW{{==}, {==}, hkz, hE, J.W16(N, Lk.Bd(d), hk17), mf, {==}, {==}, {==}, {==}, hPw, {==}, {==}}, {==}, hv2)
  TOS(z, isb, Arr.AR.P2(17n), zn, hzn, Sx.p2(15n), {==}, t)

# the input modes (wtop3's TOPW): the whole input in the first window, or
# windows of cin = Bd(d) bytes
def SOUND.w(+fuel: Nat, +z: List<&2, U32>, +isb: {S.is_bytes(z) == True{} : Bool}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, a: Bool, +ha: {Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))))) == a : Bool}, +h: {Bool.or(a, Bool.and(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))))) == True{} : Bool},
    +hv: {J.dd(Wd.run(fuel, z, ss, d, cin)) == True{} : Bool}) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>:
  match a:
    case True{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +hz = Nt.le.lt(Pk.lenn(z), Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), U64.up(64n, 1n), Nt.le.addr(Pk.lenn(z), Arr.AR.P2(17n)), hzk)
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), Pk.lenn(z), Wu.FROMNAT(List.length(&2, U32, z), U64.up(64n, 1n), {==}, Wf.RWL(List.length(&2, U32, z), Pk.lenn(z), U64.up(64n, 1n), True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +c1 = Arr.BP.and.l(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d)))), ha)
      +r1 = Arr.BP.and.r(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d)))), ha)
      +hd29 = Arr.BP.and.l(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))), r1)
      +h3 = Arr.BP.and.r(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))), r1)
      +h2 = Wt.LT29b(d, hd29)
      SOUND.m(fuel, z, isb, hzk, ss, d, cin, hd29, U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32)), zn, hzn, False{}, Wt.A17W(zn, cin, Pk.lenn(z), hzn, c1, d, h2, h3), Wt.KZ(z, zn, cin, hzn), Wt.WEOF(zn, cin, Pk.lenn(z), hzn, c1), Wd.out_lim(), {==}, hv)
    case False{}:
      +zn = U64.from_nat(List.length(&2, U32, z))
      +hz = Nt.le.lt(Pk.lenn(z), Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), U64.up(64n, 1n), Nt.le.addr(Pk.lenn(z), Arr.AR.P2(17n)), hzk)
      +hzn = Equal.trans(Nat, U64.to_nat(zn), List.length(&2, U32, z), Pk.lenn(z), Wu.FROMNAT(List.length(&2, U32, z), U64.up(64n, 1n), {==}, Wf.RWL(List.length(&2, U32, z), Pk.lenn(z), U64.up(64n, 1n), True{}, Wu.LENL(z), hz)), Wu.LENL(z))
      +b1 = Arr.BP.and.l(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), h)
      +r1 = Arr.BP.and.r(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), h)
      +b2 = Arr.BP.and.l(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), r1)
      +b3 = Arr.BP.and.r(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), r1)
      +hd29 = Nt.lt.succ(d, 28n, b2)
      +h2 = Wt.LT29b(d, hd29)
      +hC = Wt.BCN(cin, d, h2, b3)
      +h1045 = Wt.BDG(d, b1)
      +hk17 = Wt.K17W(zn, cin, Pk.lenn(z), hzn, Lk.Bd(d), hC, h1045)
      SOUND.m(fuel, z, isb, hzk, ss, d, cin, hd29, U64.clamp(U64.from_nat(List.length(&2, U32, z)), (cin - 17 : U32)), zn, hzn, True{}, hk17, Wt.KZ(z, zn, cin, hzn), (Lk.Bd(d), (hC, (h1045, (Lk.lt.self(Lk.Bd(d)), hk17)))), Wd.out_lim(), {==}, hv)

# Exported: window_sound with the far walk's size fact |z| + 2^17 < 2^64
def SOUND(+z: List<&2, U32>, +isb: {S.is_bytes(z) == True{} : Bool}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), U64.up(64n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool}, +fuel: Nat, +wins: List<&2, Wd.Wv>, +at: U64.U64, +hv: {Wd.run(fuel, z, ss, d, cin) == Wd.Dv{wins, True{}, at} : Wd.Dv}) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>:
  SOUND.w(fuel, z, isb, hzk, ss, d, cin, Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))))), {==}, inp, Equal.cong(Wd.Dv, Bool, v => J.dd(v), Wd.run(fuel, z, ss, d, cin), Wd.Dv{wins, True{}, at}, hv))

# The size bounds
# ---------------

# both input modes have d < 29
def D29(+z: List<&2, U32>, +d: Nat, +cin: U32, a: Bool, +ha: {Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))))) == a : Bool}, +h: {Bool.or(a, Bool.and(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))))) == True{} : Bool}) -> {Nat.is_lt(d, 29n) == True{} : Bool}:
  match a:
    case True{}:
      Arr.BP.and.l(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))), Arr.BP.and.r(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d)))), ha))
    case False{}:
      Nt.lt.succ(d, 28n, Arr.BP.and.l(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d)), Arr.BP.and.r(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))), h)))

# |z| + Bd(d) + 2^17 < 2^64: |z| + 2^17 < 2^64
def HZK(+z: List<&2, U32>, +d: Nat, +h: {Nat.is_lt(Nat.add(Pk.lenn(z), Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), U64.up(64n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), U64.up(64n, 1n)) == True{} : Bool}:
  Nt.le.lt(Nat.add(Pk.lenn(z), Arr.AR.P2(17n)), Nat.add(Pk.lenn(z), Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), U64.up(64n, 1n), Nt.add.le.r(Pk.lenn(z), Arr.AR.P2(17n), Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Nt.le.addl(Lk.Bd(d), Arr.AR.P2(17n))), h)

# Exported: window_sound for |z| < 2^63
def window_sound.sz1(+z: List<&2, U32>, +isb: {S.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(63n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool}, +fuel: Nat, +wins: List<&2, Wd.Wv>, +at: U64.U64, +hv: {Wd.run(fuel, z, ss, d, cin) == Wd.Dv{wins, True{}, at} : Wd.Dv}) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>:
  +hd29 = D29(z, d, cin, Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 17), U64.from_u32(U32.shln(4, d))))), {==}, inp)
  SOUND(z, isb, HZK(z, d, Fsz.SZ1(Pk.lenn(z), Pk.lenn(z), 0n, Arr.C4.Nat.add_zero(Pk.lenn(z)), d, hd29, hz, U64.up(64n, 1n), {==})), ss, d, cin, inp, fuel, wins, at, hv)

# Exported: window_sound for |z| + Bd(d) + 2^17 < 2^64
def window_sound.sz2(+z: List<&2, U32>, +isb: {S.is_bytes(z) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +hz: {Nat.is_lt(Nat.add(Pk.lenn(z), Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), U64.up(64n, 1n)) == True{} : Bool}, +cin: U32, +inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool}, +fuel: Nat, +wins: List<&2, Wd.Wv>, +at: U64.U64, +hv: {Wd.run(fuel, z, ss, d, cin) == Wd.Dv{wins, True{}, at} : Wd.Dv}) -> Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>:
  SOUND(z, isb, HZK(z, d, Fsz.SZ2(Pk.lenn(z), Pk.lenn(z), 0n, Arr.C4.Nat.add_zero(Pk.lenn(z)), d, hz, U64.up(64n, 1n), {==})), ss, d, cin, inp, fuel, wins, at, hv)
