# The model against SPEC.bend, dynamic blocks (PROOF-PLAN.md, "SPEC.bend and
# the model", law conforms): a well-formed model BD block (okb: dbw, tsw
# and the bx facts) written by encb is a SPEC `Dynamic` block, HLIT = nl -
# 257, HDIST = nd - 1, HCLEN = nc - 4, the fields cvals of cl, the lengths
# the run-length tokens give. The converse of cs10.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./header.bend as Hh
import ./hdyn.bend as Hy
import ./tables.bend as Tb
import ./cs4.bend as C4
import ./cs10.bend as C10
import ./cr1.bend as R1
import ./cr2.bend as R2
import ./cr3.bend as R3
import ./cr4.bend as R4
import ./cr5.bend as R5
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Lists
# -----

def tk.napp(+a: List<&2, U32>, +b: List<&2, U32>) -> {List.take(&2, U32, Hh.napp(a, b), Pk.lenn(a)) == a : List<&2, U32>}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{+x, +t}:
          {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, Hh.napp(t, b), Pk.lenn(t)), t, tk.napp(t, b))

def dp.napp(+a: List<&2, U32>, +b: List<&2, U32>) -> {List.drop(&2, U32, Hh.napp(a, b), Pk.lenn(a)) == b : List<&2, U32>}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{+x, +t}:
          {==}
    case Con{+x, +t}:
      dp.napp(t, b)

def len.napp(+a: List<&2, U32>, +b: List<&2, U32>) -> {List.length(&2, U32, Hh.napp(a, b)) == Nat.add(Pk.lenn(a), List.length(&2, U32, b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hh.napp(t, b)), Nat.add(Pk.lenn(t), List.length(&2, U32, b)), len.napp(t, b))

def len.LU(+l: List<&2, Nat>) -> {List.length(&2, U32, Hy.LU(l)) == S.lenl(l) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hy.LU(t)), S.lenl(t), len.LU(t))

# lengths at most 15 survive the trip through U32
def mt.LU(+l: List<&2, Nat>, +h: {S.all_le15(l) == True{} : Bool}) -> {Hl.mt(Hy.LU(l)) == l : List<&2, Nat>}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = Hy.fnk(x, R5.le15.lt(x, Arr.BP.and.l(Nat.is_le(x, 15n), S.all_le15(t), h)))
      +e2 = mt.LU(t, Arr.BP.and.r(Nat.is_le(x, 15n), S.all_le15(t), h))
      Equal.trans(List<&2, Nat>, Con{U32.to_nat(U32.from_nat(x)), Hl.mt(Hy.LU(t))}, Con{x, Hl.mt(Hy.LU(t))}, Con{x, t}, Equal.cong(Nat, List<&2, Nat>, z => Con{z, Hl.mt(Hy.LU(t))}, U32.to_nat(U32.from_nat(x)), x, e1), Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{x, z}, Hl.mt(Hy.LU(t)), t, e2))

# Rewriting indices
# -----------------

def cds.tr(+ll: List<&2, U32>, +dl: List<&2, U32>, +ll2: List<&2, U32>, +dl2: List<&2, U32>, +e1: {ll2 == ll : List<&2, U32>}, +e2: {dl2 == dl : List<&2, U32>}, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +k: Sp.Codes<ll2, dl2, out, bits, out2, rest>) -> Sp.Codes<ll, dl, out, bits, out2, rest>:
  %e1 : Sp.Codes<_, dl, out, bits, out2, rest>
  %e2 : Sp.Codes<ll2, _, out, bits, out2, rest>
  k

def fld.tr(+nc: Nat, +K: Nat, +eK: {nc == K : Nat}, +cl: List<&2, Nat>, +b5: List<&2, Bool>, +h8: {Hy.all8(cl) == True{} : Bool}) -> Sp.Fields<3n, K, S.app(St.enccl(nc, 0n, cl), b5), R4.cvals(nc, 0n, cl), b5>:
  %eK : Sp.Fields<3n, _, S.app(St.enccl(nc, 0n, cl), b5), R4.cvals(nc, 0n, cl), b5>
  R4.fields.mk(nc, 0n, cl, b5, h8)

def lns.tr(+cs: List<&2, U32>, +cl: List<&2, Nat>, +eC: {Hl.mt(Sp.cl_lengths(cs)) == cl : List<&2, Nat>}, +rle: List<&2, St.Rt>, +b6: List<&2, Bool>, +r: Sp.Lens<Sp.cl_lengths(cs), None{}, S.app(St.encr(Hl.mt(Sp.cl_lengths(cs)), rle), b6), Hh.rld(Hy.rtks(rle), 0), b6>) -> Sp.Lens<Sp.cl_lengths(cs), None{}, S.app(St.encr(cl, rle), b6), Hh.rld(Hy.rtks(rle), 0), b6>:
  %eC : Sp.Lens<Sp.cl_lengths(cs), None{}, S.app(St.encr(_, rle), b6), Hh.rld(Hy.rtks(rle), 0), b6>
  r

# n = k + (n - k) when k <= n
def sub.k(+k: Nat, +n: Nat, +h: {Nat.is_lt(k, 1n+n) == True{} : Bool}) -> {Nat.add(k, Nat.sub(n, k)) == n : Nat}:
  Arr.V.Sub.back(n, k, Nt.le.flip(k, n, h))

# Dynamic blocks
# --------------

def dyn.mk(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +h256: {Nat.is_lt(256n, nl) == True{} : Bool}, +h289: {Nat.is_lt(nl, 289n) == True{} : Bool}, +hd0: {Nat.is_lt(0n, nd) == True{} : Bool}, +hd33: {Nat.is_lt(nd, 33n) == True{} : Bool}, +hc3: {Nat.is_lt(3n, nc) == True{} : Bool}, +hc20: {Nat.is_lt(nc, 20n) == True{} : Bool}, +h19: {Nat.is_eq(S.lenl(cl), 19n) == True{} : Bool}, +h8: {Hy.all8(cl) == True{} : Bool}, +hz: {Hy.clz(Nat.sub(19n, nc), nc, cl) == True{} : Bool}, +hvc: {S.hvalid(cl, P) == True{} : Bool}, +hll: {Nat.is_eq(S.lenl(lit), nl) == True{} : Bool}, +hld: {Nat.is_eq(S.lenl(dst), nd) == True{} : Bool}, +hvl: {S.hvalid(lit, P) == True{} : Bool}, +hvd: {S.hvalid(dst, P) == True{} : Bool}, +hw: {Hy.rwL(cl, Hy.ann(rle)) == True{} : Bool}, +hlu: {Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))) == True{} : Bool},
    +htw: {Hb.tsw(ts, lit, dst, St.onto(out, [])) == True{} : Bool}, +h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, +hr16: {St.r16(rle) == True{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool}, +hs: {St.onto(out2, []) == St.tsem(ts, St.onto(out, [])) : List<&2, U32>})
    -> Sp.Block<out, Con{False{}, Con{True{}, S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), S.app(St.encts(lit, dst, ts), rest))))))}}, out2, rest>:
  +x = Nat.sub(nl, 257n)
  +y = Nat.sub(nd, 1n)
  +z = Nat.sub(nc, 4n)
  +ex = sub.k(257n, nl, h256)
  +ey = sub.k(1n, nd, hd0)
  +ez = sub.k(4n, nc, hc3)
  +hx32 = Equal.trans(Bool, Nat.is_lt(x, 32n), Nat.is_lt(nl, 289n), True{}, Equal.cong(Nat, Bool, q => Nat.is_lt(q, 289n), Nat.add(257n, x), nl, ex), h289)
  +hx30 = Equal.trans(Bool, Nat.is_lt(x, 30n), Nat.is_lt(nl, 287n), True{}, Equal.cong(Nat, Bool, q => Nat.is_lt(q, 287n), Nat.add(257n, x), nl, ex), h287)
  +hy32 = Equal.trans(Bool, Nat.is_lt(y, 32n), Nat.is_lt(nd, 33n), True{}, Equal.cong(Nat, Bool, q => Nat.is_lt(q, 33n), Nat.add(1n, y), nd, ey), hd33)
  +hz16 = Equal.trans(Bool, Nat.is_lt(z, 16n), Nat.is_lt(nc, 20n), True{}, Equal.cong(Nat, Bool, q => Nat.is_lt(q, 20n), Nat.add(4n, z), nc, ez), hc20)
  +hlit = U32.from_nat(x)
  +hdist = U32.from_nat(y)
  +hclen = U32.from_nat(z)
  +tx = Hy.fnk(x, Arr.BP.lt.trans(x, 32n, 40n, hx32, {==}))
  +ty = Hy.fnk(y, Arr.BP.lt.trans(y, 32n, 40n, hy32, {==}))
  +tz = Hy.fnk(z, Arr.BP.lt.trans(z, 16n, 40n, hz16, {==}))
  +b6 = S.app(St.encts(lit, dst, ts), rest)
  +b5 = S.app(St.encr(cl, rle), b6)
  +b4 = S.app(St.enccl(nc, 0n, cl), b5)
  +b3 = S.app(S.bitsn(4n, hclen), b4)
  +b2 = S.app(S.bitsn(5n, hdist), b3)
  +b1 = S.app(S.bitsn(5n, hlit), b2)
  +h1 = R1.bits.mk(5n, hlit, b1, b2, {==}, Nt.lt.rw(U32.to_nat(hlit), x, 32n, tx, hx32), {==})
  +h2 = R1.bits.mk(5n, hdist, b2, b3, {==}, Nt.lt.rw(U32.to_nat(hdist), y, 32n, ty, hy32), {==})
  +h3 = R1.bits.mk(4n, hclen, b3, b4, {==}, Nt.lt.rw(U32.to_nat(hclen), z, 16n, tz, hz16), {==})
  +le29 = Equal.trans(Bool, Cmp.is_le(Nat.cmp(x, 29n)), Bool.not(Nat.is_lt(29n, x)), True{}, Arr.V.Le.lt(x, 29n), Equal.cong(Bool, Bool, c => Bool.not(c), Nat.is_lt(29n, x), False{}, Nt.le.flip(x, 29n, hx30)))
  +hr = R1.u.le.r(hlit, 29, Equal.trans(Bool, Nat.is_le(U32.to_nat(hlit), U32.to_nat(29)), Nat.is_le(x, 29n), True{}, Equal.cong(Nat, Bool, q => Nat.is_le(q, 29n), U32.to_nat(hlit), x, tx), le29))
  +K4 = U32.to_nat((hclen + 4 : U32))
  +eK4 = Equal.trans(Nat, K4, Nat.add(U32.to_nat(hclen), U32.to_nat(4)), nc, C10.uadd(hclen, 4, Nt.lt.rw(U32.to_nat(hclen), z, 512n, tz, Arr.BP.lt.trans(z, 16n, 512n, hz16, {==})), {==}),
    Equal.trans(Nat, Nat.add(U32.to_nat(hclen), U32.to_nat(4)), Nat.add(z, 4n), nc, Equal.cong(Nat, Nat, q => Nat.add(q, U32.to_nat(4)), U32.to_nat(hclen), z, tz),
      Equal.trans(Nat, Nat.add(z, 4n), Nat.add(4n, z), nc, Nt.add.comm(z, 4n), ez)))
  +h4 = fld.tr(nc, K4, Equal.sym(Nat, K4, nc, eK4), cl, b5, h8)
  +cs = R4.cvals(nc, 0n, cl)
  +M = Hl.mt(Sp.cl_lengths(cs))
  +eC = R4.cl.fix(nc, cl, h19, h8, hz, hc3, hc20)
  +e19 = Equal.trans(Nat, S.lenl(M), S.lenl(cl), 19n, Equal.cong(List<&2, Nat>, Nat, l => S.lenl(l), M, cl, eC), Tb.eqn(S.lenl(cl), 19n, h19))
  +hnC = Equal.cong(Nat, Bool, q => Nat.is_lt(512n, q), S.lenl(M), 19n, e19)
  +hvC = Equal.trans(Bool, S.hvalid(M, P), S.hvalid(cl, P), True{}, Equal.cong(List<&2, Nat>, Bool, l => S.hvalid(l, P), M, cl, eC), hvc)
  +hk = R1.cok.r(Sp.cl_lengths(cs), P, eP, hnC, hvC)
  +hwC = Equal.trans(Bool, Hy.rwL(M, Hy.ann(rle)), Hy.rwL(cl, Hy.ann(rle)), True{}, Equal.cong(List<&2, Nat>, Bool, l => Hy.rwL(l, Hy.ann(rle)), M, cl, eC), hw)
  +h5 = lns.tr(cs, cl, eC, rle, b6, R3.lens.mk(Sp.cl_lengths(cs), P, eP, hvC, hnC, rle, None{}, 0, {==}, b6, hwC, hr16))
  +ls = Hh.rld(Hy.rtks(rle), 0)
  +LL = Hy.LU(lit)
  +LD = Hy.LU(dst)
  +NA = Hh.napp(LL, LD)
  +eLU = Hy.lueq.eq(ls, NA, hlu)
  +enl = Tb.eqn(S.lenl(lit), nl, hll)
  +end = Tb.eqn(S.lenl(dst), nd, hld)
  +eLL = Equal.trans(Nat, Pk.lenn(LL), S.lenl(lit), nl, Hy.LU.len(lit), enl)
  +eLD = Equal.trans(Nat, List.length(&2, U32, LD), S.lenl(dst), nd, len.LU(dst), end)
  +eLen = Equal.trans(Nat, List.length(&2, U32, ls), List.length(&2, U32, NA), Nat.add(nl, nd), Equal.cong(List<&2, U32>, Nat, l => List.length(&2, U32, l), ls, NA, eLU),
    Equal.trans(Nat, List.length(&2, U32, NA), Nat.add(Pk.lenn(LL), List.length(&2, U32, LD)), Nat.add(nl, nd), len.napp(LL, LD),
      Equal.trans(Nat, Nat.add(Pk.lenn(LL), List.length(&2, U32, LD)), Nat.add(nl, List.length(&2, U32, LD)), Nat.add(nl, nd), Equal.cong(Nat, Nat, q => Nat.add(q, List.length(&2, U32, LD)), Pk.lenn(LL), nl, eLL), Equal.cong(Nat, Nat, q => Nat.add(nl, q), List.length(&2, U32, LD), nd, eLD))))
  +h512x = Nt.lt.rw(U32.to_nat(hlit), x, 512n, tx, Arr.BP.lt.trans(x, 32n, 512n, hx32, {==}))
  +H8 = U32.to_nat((hlit + 258 : U32))
  +e258 = Equal.trans(Nat, H8, Nat.add(U32.to_nat(hlit), U32.to_nat(258)), Nat.add(258n, x), C10.uadd(hlit, 258, h512x, {==}),
    Equal.trans(Nat, Nat.add(U32.to_nat(hlit), U32.to_nat(258)), Nat.add(x, 258n), Nat.add(258n, x), Equal.cong(Nat, Nat, q => Nat.add(q, U32.to_nat(258)), U32.to_nat(hlit), x, tx), Nt.add.comm(x, 258n)))
  +h258 = Nt.lt.rw(H8, Nat.add(258n, x), 512n, e258, Arr.BP.lt.trans(x, 32n, 254n, hx32, {==}))
  +hy512 = Nt.lt.rw(U32.to_nat(hdist), y, 512n, ty, Arr.BP.lt.trans(y, 32n, 512n, hy32, {==}))
  +HN = U32.to_nat((hlit + 258 + hdist : U32))
  +eH = Equal.trans(Nat, HN, Nat.add(H8, U32.to_nat(hdist)), Nat.add(Nat.add(258n, x), y), C10.uadd((hlit + 258 : U32), hdist, h258, hy512),
    Equal.trans(Nat, Nat.add(H8, U32.to_nat(hdist)), Nat.add(Nat.add(258n, x), U32.to_nat(hdist)), Nat.add(Nat.add(258n, x), y), Equal.cong(Nat, Nat, q => Nat.add(q, U32.to_nat(hdist)), H8, Nat.add(258n, x), e258), Equal.cong(Nat, Nat, q => Nat.add(Nat.add(258n, x), q), U32.to_nat(hdist), y, ty)))
  +eS = Equal.trans(Nat, Nat.add(nl, nd), Nat.add(Nat.add(257n, x), Nat.add(1n, y)), Nat.add(Nat.add(258n, x), y),
    Equal.trans(Nat, Nat.add(nl, nd), Nat.add(Nat.add(257n, x), nd), Nat.add(Nat.add(257n, x), Nat.add(1n, y)), Equal.cong(Nat, Nat, q => Nat.add(q, nd), nl, Nat.add(257n, x), Equal.sym(Nat, Nat.add(257n, x), nl, ex)), Equal.cong(Nat, Nat, q => Nat.add(Nat.add(257n, x), q), nd, Nat.add(1n, y), Equal.sym(Nat, Nat.add(1n, y), nd, ey))),
    Equal.cong(Nat, Nat, q => 257n+q, Nat.add(x, 1n+y), 1n+Nat.add(x, y), Arr.C4.Nat.add_succ(x, y)))
  +hn = Equal.trans(Nat, List.length(&2, U32, ls), Nat.add(nl, nd), HN, eLen, Equal.trans(Nat, Nat.add(nl, nd), Nat.add(Nat.add(258n, x), y), HN, eS, Equal.sym(Nat, HN, Nat.add(Nat.add(258n, x), y), eH)))
  +K = U32.to_nat((hlit + 257 : U32))
  +eK = Equal.trans(Nat, K, Nat.add(U32.to_nat(hlit), U32.to_nat(257)), nl, C10.uadd(hlit, 257, h512x, {==}),
    Equal.trans(Nat, Nat.add(U32.to_nat(hlit), U32.to_nat(257)), Nat.add(x, 257n), nl, Equal.cong(Nat, Nat, q => Nat.add(q, U32.to_nat(257)), U32.to_nat(hlit), x, tx),
      Equal.trans(Nat, Nat.add(x, 257n), Nat.add(257n, x), nl, Nt.add.comm(x, 257n), ex)))
  +eKL = Equal.trans(Nat, K, nl, Pk.lenn(LL), eK, Equal.sym(Nat, Pk.lenn(LL), nl, eLL))
  +ETK = Equal.trans(List<&2, U32>, List.take(&2, U32, ls, K), List.take(&2, U32, NA, K), LL, Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, K), ls, NA, eLU),
    Equal.trans(List<&2, U32>, List.take(&2, U32, NA, K), List.take(&2, U32, NA, Pk.lenn(LL)), LL, Equal.cong(Nat, List<&2, U32>, q => List.take(&2, U32, NA, q), K, Pk.lenn(LL), eKL), tk.napp(LL, LD)))
  +EDK = Equal.trans(List<&2, U32>, List.drop(&2, U32, ls, K), List.drop(&2, U32, NA, K), LD, Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, K), ls, NA, eLU),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, NA, K), List.drop(&2, U32, NA, Pk.lenn(LL)), LD, Equal.cong(Nat, List<&2, U32>, q => List.drop(&2, U32, NA, q), K, Pk.lenn(LL), eKL), dp.napp(LL, LD)))
  +mL = mt.LU(lit, Arr.BP.and.l(S.all_le15(lit), Nat.is_le(S.kraft_go(lit), P), hvl))
  +mD = mt.LU(dst, Arr.BP.and.l(S.all_le15(dst), Nat.is_le(S.kraft_go(dst), P), hvd))
  +hv1 = Equal.trans(Bool, S.hvalid(Hl.mt(LL), P), S.hvalid(lit, P), True{}, Equal.cong(List<&2, Nat>, Bool, l => S.hvalid(l, P), Hl.mt(LL), lit, mL), hvl)
  +hv2 = Equal.trans(Bool, S.hvalid(Hl.mt(LD), P), S.hvalid(dst, P), True{}, Equal.cong(List<&2, Nat>, Bool, l => S.hvalid(l, P), Hl.mt(LD), dst, mD), hvd)
  +hn1 = Equal.trans(Bool, Nat.is_lt(512n, S.lenl(Hl.mt(LL))), Nat.is_lt(512n, nl), False{}, Equal.cong(Nat, Bool, q => Nat.is_lt(512n, q), S.lenl(Hl.mt(LL)), nl, Equal.trans(Nat, S.lenl(Hl.mt(LL)), S.lenl(lit), nl, Equal.cong(List<&2, Nat>, Nat, l => S.lenl(l), Hl.mt(LL), lit, mL), enl)), Nt.le.flip(nl, 512n, Arr.BP.lt.trans(nl, 289n, 513n, h289, {==})))
  +hn2 = Equal.trans(Bool, Nat.is_lt(512n, S.lenl(Hl.mt(LD))), Nat.is_lt(512n, nd), False{}, Equal.cong(Nat, Bool, q => Nat.is_lt(512n, q), S.lenl(Hl.mt(LD)), nd, Equal.trans(Nat, S.lenl(Hl.mt(LD)), S.lenl(dst), nd, Equal.cong(List<&2, Nat>, Nat, l => S.lenl(l), Hl.mt(LD), dst, mD), end)), Nt.le.flip(nd, 512n, Arr.BP.lt.trans(nd, 33n, 513n, hd33, {==})))
  +hL2 = Equal.trans(Bool, C4.dv(30n, dst, Hl.mt(LD), 0n), C4.dv(30n, dst, dst, 0n), True{}, Equal.cong(List<&2, Nat>, Bool, l => C4.dv(30n, dst, l, 0n), Hl.mt(LD), dst, mD), C4.dv.refl(30n, dst, 0n))
  +k = cds.tr(List.take(&2, U32, ls, K), List.drop(&2, U32, ls, K), LL, LD, Equal.sym(List<&2, U32>, List.take(&2, U32, ls, K), LL, ETK), Equal.sym(List<&2, U32>, List.drop(&2, U32, ls, K), LD, EDK), out, b6, out2, rest,
    R2.codes.mk(LL, LD, lit, dst, mL, hL2, P, eP, hv1, hn1, hv2, hn2, ts, out, out2, rest, htw, hx, hs))
  +cL = Equal.trans(Bool, Sp.code_ok(List.take(&2, U32, ls, K)), Sp.code_ok(LL), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.code_ok(l), List.take(&2, U32, ls, K), LL, ETK), R1.cok.r(LL, P, eP, hn1, hv1))
  +cD = Equal.trans(Bool, Sp.code_ok(List.drop(&2, U32, ls, K)), Sp.code_ok(LD), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.code_ok(l), List.drop(&2, U32, ls, K), LD, EDK), R1.cok.r(LD, P, eP, hn2, hv2))
  Sp.Dynamic{b1, R1.bits.mk(2n, 2, Con{False{}, Con{True{}, b1}}, b1, {==}, {==}, {==}), hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, cL, cD, k}

# the dbw conjuncts
def dyn.of(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +out: List<&2, U32>, +out2: List<&2, U32>, +rest: List<&2, Bool>,
    +hd: {Hy.dbw(nl, nd, nc, cl, rle, lit, dst, P) == True{} : Bool},
    +htw: {Hb.tsw(ts, lit, dst, St.onto(out, [])) == True{} : Bool}, +h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, +hr16: {St.r16(rle) == True{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool}, +hs: {St.onto(out2, []) == St.tsem(ts, St.onto(out, [])) : List<&2, U32>})
    -> Sp.Block<out, Con{False{}, Con{True{}, S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), S.app(St.encts(lit, dst, ts), rest))))))}}, out2, rest>:
  +q0 = Arr.BP.and.l(Nat.is_lt(256n, nl), Bool.and(Nat.is_lt(nl, 289n), Bool.and(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))))))))), hd)
  +t0 = Arr.BP.and.r(Nat.is_lt(256n, nl), Bool.and(Nat.is_lt(nl, 289n), Bool.and(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))))))))), hd)
  +q1 = Arr.BP.and.l(Nat.is_lt(nl, 289n), Bool.and(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))))))))), t0)
  +t1 = Arr.BP.and.r(Nat.is_lt(nl, 289n), Bool.and(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))))))))), t0)
  +q2 = Arr.BP.and.l(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))))))), t1)
  +t2 = Arr.BP.and.r(Nat.is_lt(0n, nd), Bool.and(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))))))), t1)
  +q3 = Arr.BP.and.l(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))))))), t2)
  +t3 = Arr.BP.and.r(Nat.is_lt(nd, 33n), Bool.and(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))))))), t2)
  +q4 = Arr.BP.and.l(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))))), t3)
  +t4 = Arr.BP.and.r(Nat.is_lt(3n, nc), Bool.and(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))))), t3)
  +q5 = Arr.BP.and.l(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))))), t4)
  +t5 = Arr.BP.and.r(Nat.is_lt(nc, 20n), Bool.and(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))))), t4)
  +q6 = Arr.BP.and.l(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))), t5)
  +t6 = Arr.BP.and.r(Nat.is_eq(S.lenl(cl), 19n), Bool.and(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))))), t5)
  +q7 = Arr.BP.and.l(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))), t6)
  +t7 = Arr.BP.and.r(Hy.all8(cl), Bool.and(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))))), t6)
  +q8 = Arr.BP.and.l(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))), t7)
  +t8 = Arr.BP.and.r(Hy.clz(Nat.sub(19n, nc), nc, cl), Bool.and(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))))), t7)
  +q9 = Arr.BP.and.l(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))), t8)
  +t9 = Arr.BP.and.r(S.hvalid(cl, P), Bool.and(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))))), t8)
  +q10 = Arr.BP.and.l(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))), t9)
  +t10 = Arr.BP.and.r(Nat.is_eq(S.lenl(lit), nl), Bool.and(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))))), t9)
  +q11 = Arr.BP.and.l(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))), t10)
  +t11 = Arr.BP.and.r(Nat.is_eq(S.lenl(dst), nd), Bool.and(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))))), t10)
  +q12 = Arr.BP.and.l(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))), t11)
  +t12 = Arr.BP.and.r(S.hvalid(lit, P), Bool.and(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))))), t11)
  +q13 = Arr.BP.and.l(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))), t12)
  +t13 = Arr.BP.and.r(S.hvalid(dst, P), Bool.and(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst)))), t12)
  +q14 = Arr.BP.and.l(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))), t13)
  +t14 = Arr.BP.and.r(Hy.rwL(cl, Hy.ann(rle)), Hy.lueq(Hh.rld(Hy.rtks(rle), 0), Hh.napp(Hy.LU(lit), Hy.LU(dst))), t13)
  dyn.mk(P, eP, nl, nd, nc, cl, rle, lit, dst, ts, out, out2, rest, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, t14, htw, h287, hr16, hx, hs)
