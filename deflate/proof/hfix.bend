# Huffman layer, the fixed tables: fixed_tables() builds its two tables
# from RFC 1951's fixed lengths (stream.bend's fixlit / fixdst), both valid.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ./hcnt.bend as K
import ./henc.bend as E
import ./htab.bend as T
import ./stream.bend as St
import ./packed.bend as Pk
import ../deflate.bend as D

# The arrays
# ----------

# the array of v's, as Array.new(U32, d, v) makes it
def Vt(+d: Nat, +v: U32) -> Arr.D.BT:
  match d:
    case 0n:
      Arr.BTL{v}
    case 1n+e:
      Arr.BTN{Vt(e, v), Vt(e, v)}

def Vt.new(+d: Nat, +v: U32) -> {Array.new(U32, d, v) == Arr.AR.toArr(Vt(d, v)) : Array<U32>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %Vt.new(p, v) : {ANode{Array.new(U32, p, v), Array.new(U32, p, v)} == ANode{_, _} : Array<U32>}
      {==}

def Vt.perf(+d: Nat, +v: U32) -> {Arr.AR.perf(d, Vt(d, v)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      Arr.BP.and.mk(Arr.AR.perf(p, Vt(p, v)), Arr.AR.perf(p, Vt(p, v)), Vt.perf(p, v), Vt.perf(p, v))

# fix_lens' tree
def flm(+n: Nat, +L: Arr.D.BT, +i: Nat, +iU: U32) -> Arr.D.BT:
  match n:
    case 0n:
      L
    case 1n+(+p):
      flm(p, Arr.AR.A.put(9n, L, i, D.fix_len(iU)), 1n+i, (iU + 1 : U32))

def flm.perf(+n: Nat, +L: Arr.D.BT, +i: Nat, +iU: U32, +hL: {Arr.AR.perf(9n, L) == True{} : Bool}) -> {Arr.AR.perf(9n, flm(n, L, i, iU)) == True{} : Bool}:
  match n:
    case 0n:
      hL
    case 1n+(+p):
      flm.perf(p, Arr.AR.A.put(9n, L, i, D.fix_len(iU)), 1n+i, (iU + 1 : U32), Arr.AR.perf.put(9n, L, i, D.fix_len(iU), hL))

def FLR(+n: Nat, +L: Arr.D.BT, +hL: {Arr.AR.perf(9n, L) == True{} : Bool}, +i: Nat, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, n), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {D.fix_lens(n, Arr.AR.toArr(L), iU) == Arr.AR.toArr(flm(n, L, i, iU)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hi9 = Arr.V.Lt.mono(i, p, Arr.AR.P2(9n), K.lt.of.add(i, p, Arr.AR.P2(9n), hb))
      +hiU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(iU), Arr.AR.P2(9n)), Nat.is_lt(i, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(iU), i, hi), hi9)
      +v = D.fix_len(iU)
      +s1 = Arr.AR.set.ok(9n, Arr.AR.toArr(L), L, {==}, hL, {==}, iU, v, hiU)
      +ec = Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(9n, L, z, v), U32.to_nat(iU), i, hi)
      +L2 = Arr.AR.A.put(9n, L, i, v)
      +ih = FLR(p, L2, Arr.AR.perf.put(9n, L, i, v, hL), 1n+i, (iU + 1 : U32), K.inc(9n, {==}, iU, i, hi, hi9), E.add.s(i, p, 1n+Arr.AR.P2(9n), hb))
      Equal.trans(Array<U32>, D.fix_lens(p, Array.set(U32, Arr.AR.toArr(L), iU, v), (iU + 1 : U32)), D.fix_lens(p, Arr.AR.toArr(Arr.AR.A.put(9n, L, U32.to_nat(iU), v)), (iU + 1 : U32)), Arr.AR.toArr(flm(p, L2, 1n+i, (iU + 1 : U32))),
        Equal.cong(Array<U32>, Array<U32>, a => D.fix_lens(p, a, (iU + 1 : U32)), Array.set(U32, Arr.AR.toArr(L), iU, v), Arr.AR.toArr(Arr.AR.A.put(9n, L, U32.to_nat(iU), v)), s1),
        Equal.trans(Array<U32>, D.fix_lens(p, Arr.AR.toArr(Arr.AR.A.put(9n, L, U32.to_nat(iU), v)), (iU + 1 : U32)), D.fix_lens(p, Arr.AR.toArr(L2), (iU + 1 : U32)), Arr.AR.toArr(flm(p, L2, 1n+i, (iU + 1 : U32))),
          Equal.cong(Arr.D.BT, Array<U32>, x => D.fix_lens(p, Arr.AR.toArr(x), (iU + 1 : U32)), Arr.AR.A.put(9n, L, U32.to_nat(iU), v), L2, ec), ih))

# the literal/length lengths' tree and the distance lengths' tree
def FLT() -> Arr.D.BT:
  flm(288n, Pk.Zt(9n), 0n, 0)

def FDT() -> Arr.D.BT:
  Vt(5n, 5)

def FL.eq() -> {D.fix_lens(288n, Array.new(U32, 9n, 0), 0) == Arr.AR.toArr(FLT()) : Array<U32>}:
  Equal.trans(Array<U32>, D.fix_lens(288n, Array.new(U32, 9n, 0), 0), D.fix_lens(288n, Arr.AR.toArr(Pk.Zt(9n)), 0), Arr.AR.toArr(FLT()),
    Equal.cong(Array<U32>, Array<U32>, a => D.fix_lens(288n, a, 0), Array.new(U32, 9n, 0), Arr.AR.toArr(Pk.Zt(9n)), Pk.Zt.new(9n)),
    FLR(288n, Pk.Zt(9n), Pk.Zt.perf(9n), 0n, 0, {==}, {==}))

def FL.perf() -> {Arr.AR.perf(9n, FLT()) == True{} : Bool}:
  flm.perf(288n, Pk.Zt(9n), 0n, 0, Pk.Zt.perf(9n))

def FL.mirr() -> {K.mirr(9n, FLT(), St.fixlit(), 0n) == True{} : Bool}:
  {==}

def FD.mirr() -> {K.mirr(5n, FDT(), St.fixdst(), 0n) == True{} : Bool}:
  {==}

# Validity
# --------

# Kraft's sum in units of 2^-9 (every length at most 9)
def kr9(+xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      match h:
        case 0n:
          kr9(t)
        case 1n+(+m):
          Nat.add(S.p2(Nat.sub(9n, 1n+m)), kr9(t))

def all_le9(+xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_le(h, 9n), all_le9(t))

def subk(+k: Nat, +a: Nat, +m: Nat, +h: {Nat.is_lt(a, m) == False{} : Bool}) -> {Nat.sub(Nat.add(k, a), m) == Nat.add(k, Nat.sub(a, m)) : Nat}:
  match a m:
    case a 0n:
      Equal.trans(Nat, Nat.sub(Nat.add(k, a), 0n), Nat.add(k, a), Nat.add(k, Nat.sub(a, 0n)), Arr.AR.sub0(Nat.add(k, a)), Equal.cong(Nat, Nat, z => Nat.add(k, z), a, Nat.sub(a, 0n), Equal.sym(Nat, Nat.sub(a, 0n), a, Arr.AR.sub0(a))))
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.tf({Nat.sub(Nat.add(k, 0n), 1n+y) == Nat.add(k, Nat.sub(0n, 1n+y)) : Nat}, h)
    case 1n+(+x) 1n+(+y):
      Equal.trans(Nat, Nat.sub(Nat.add(k, 1n+x), 1n+y), Nat.sub(1n+Nat.add(k, x), 1n+y), Nat.add(k, Nat.sub(x, y)), Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+y), Nat.add(k, 1n+x), 1n+Nat.add(k, x), Arr.C4.Nat.add_succ(k, x)), subk(k, x, y, h))

# 2^(15 - L) = 2^6 2^(9 - L), for 1 <= L <= 9
def pw(+m: Nat, +hm: {Nat.is_lt(m, 9n) == True{} : Bool}) -> {S.p2(Nat.sub(15n, 1n+m)) == Arr.C4.Nat.up(6n, S.p2(Nat.sub(9n, 1n+m))) : Nat}:
  +e = subk(6n, 8n, m, Arr.BP.lt.succ.flip(m, 8n, hm))
  Equal.trans(Nat, S.p2(Nat.sub(14n, m)), S.p2(Nat.add(6n, Nat.sub(8n, m))), Arr.C4.Nat.up(6n, S.p2(Nat.sub(8n, m))), Equal.cong(Nat, Nat, z => S.p2(z), Nat.sub(14n, m), Nat.add(6n, Nat.sub(8n, m)), e), Equal.sym(Nat, Arr.C4.Nat.up(6n, S.p2(Nat.sub(8n, m))), S.p2(Nat.add(6n, Nat.sub(8n, m))), H.up.p2(6n, Nat.sub(8n, m))))

def up.add(+k: Nat, +a: Nat, +b: Nat) -> {Arr.C4.Nat.up(k, Nat.add(a, b)) == Nat.add(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.double(Arr.C4.Nat.up(q, Nat.add(a, b))), Nat.double(Nat.add(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b))), Nat.add(Nat.double(Arr.C4.Nat.up(q, a)), Nat.double(Arr.C4.Nat.up(q, b))),
        Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(q, Nat.add(a, b)), Nat.add(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), up.add(q, a, b)),
        Arr.C4.Nat.double_add(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)))

def up.le(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, b), Arr.C4.Nat.up(k, a)) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+q):
      H.dbl.le(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b), up.le(q, a, b, h))

def K9(+xs: List<&2, Nat>, +h: {all_le9(xs) == True{} : Bool}) -> {S.kraft_go(xs) == Arr.C4.Nat.up(6n, kr9(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+hd, +t}:
      match hd:
        case 0n:
          K9(t, Arr.BP.and.r(Nat.is_le(0n, 9n), all_le9(t), h))
        case 1n+(+m):
          +hm = K.le.lt(1n+m, 9n, Arr.BP.and.l(Nat.is_le(1n+m, 9n), all_le9(t), h))
          +ih = K9(t, Arr.BP.and.r(Nat.is_le(1n+m, 9n), all_le9(t), h))
          +a = S.p2(Nat.sub(9n, 1n+m))
          Equal.trans(Nat, Nat.add(S.p2(Nat.sub(15n, 1n+m)), S.kraft_go(t)), Nat.add(Arr.C4.Nat.up(6n, a), Arr.C4.Nat.up(6n, kr9(t))), Arr.C4.Nat.up(6n, Nat.add(a, kr9(t))),
            Equal.trans(Nat, Nat.add(S.p2(Nat.sub(15n, 1n+m)), S.kraft_go(t)), Nat.add(Arr.C4.Nat.up(6n, a), S.kraft_go(t)), Nat.add(Arr.C4.Nat.up(6n, a), Arr.C4.Nat.up(6n, kr9(t))),
              Equal.cong(Nat, Nat, z => Nat.add(z, S.kraft_go(t)), S.p2(Nat.sub(15n, 1n+m)), Arr.C4.Nat.up(6n, a), pw(m, hm)),
              Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(6n, a), z), S.kraft_go(t), Arr.C4.Nat.up(6n, kr9(t)), ih)),
            Equal.sym(Nat, Arr.C4.Nat.up(6n, Nat.add(a, kr9(t))), Nat.add(Arr.C4.Nat.up(6n, a), Arr.C4.Nat.up(6n, kr9(t))), up.add(6n, a, kr9(t))))

# a list whose sum in 2^-9 units is at most 2^9 is valid
def V9(+xs: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +h15: {S.all_le15(xs) == True{} : Bool}, +h9: {all_le9(xs) == True{} : Bool}, +hk: {Nat.is_lt(S.p2(9n), kr9(xs)) == False{} : Bool}) -> {S.hvalid(xs, P) == True{} : Bool}:
  +k9 = K9(xs, h9)
  +u = up.le(6n, kr9(xs), S.p2(9n), hk)
  +eP = Equal.trans(Nat, Arr.C4.Nat.up(6n, S.p2(9n)), S.p2(15n), P, Equal.trans(Nat, Arr.C4.Nat.up(6n, S.p2(9n)), S.p2(Nat.add(6n, 9n)), S.p2(15n), H.up.p2(6n, 9n), Equal.cong(Nat, Nat, z => S.p2(z), Nat.add(6n, 9n), 15n, {==})), hP)
  +nl = Equal.trans(Bool, Nat.is_lt(P, S.kraft_go(xs)), Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), Arr.C4.Nat.up(6n, kr9(xs))), False{},
    Equal.trans(Bool, Nat.is_lt(P, S.kraft_go(xs)), Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), S.kraft_go(xs)), Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), Arr.C4.Nat.up(6n, kr9(xs))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.kraft_go(xs)), P, Arr.C4.Nat.up(6n, S.p2(9n)), Equal.sym(Nat, Arr.C4.Nat.up(6n, S.p2(9n)), P, eP)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.C4.Nat.up(6n, S.p2(9n)), z), S.kraft_go(xs), Arr.C4.Nat.up(6n, kr9(xs)), k9)), u)
  Arr.BP.and.mk(S.all_le15(xs), Nat.is_le(S.kraft_go(xs), P), h15, E.le.of.nlt(P, S.kraft_go(xs), nl))

def FL.valid(+P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {S.hvalid(St.fixlit(), P) == True{} : Bool}:
  V9(St.fixlit(), P, hP, {==}, {==}, {==})

def FD.valid(+P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {S.hvalid(St.fixdst(), P) == True{} : Bool}:
  V9(St.fixdst(), P, hP, {==}, {==}, {==})

# fixed_tables()
# --------------

# fixed_tables unfolded once, on its own (the big tables then meet only
# rigidly)
def FT0() -> {D.fixed_tables() == D.Hs{D.huf_build(D.fix_lens(288n, Array.new(U32, 9n, 0), 0), 288), D.huf_build(Array.new(U32, 5n, 5), 30)} : D.Hs}:
  {==}

def FT() -> {D.fixed_tables() == D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}} : D.Hs}:
  +h1 = T.HB(9n, {==}, FLT(), FL.perf(), St.fixlit(), FL.mirr(), {==}, {==}, {==}, 288, {==})
  +h2 = T.HB(5n, {==}, FDT(), Vt.perf(5n, 5), St.fixdst(), FD.mirr(), {==}, {==}, {==}, 30, {==})
  Equal.trans(D.Hs, D.fixed_tables(), D.Hs{D.huf_build(D.fix_lens(288n, Array.new(U32, 9n, 0), 0), 288), D.huf_build(Array.new(U32, 5n, 5), 30)}, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}}, FT0(), Equal.trans(D.Hs, D.Hs{D.huf_build(D.fix_lens(288n, Array.new(U32, 9n, 0), 0), 288), D.huf_build(Array.new(U32, 5n, 5), 30)}, D.Hs{D.huf_build(Arr.AR.toArr(FLT()), 288), D.huf_build(Array.new(U32, 5n, 5), 30)}, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}},
    Equal.cong(Array<U32>, D.Hs, a => D.Hs{D.huf_build(a, 288), D.huf_build(Array.new(U32, 5n, 5), 30)}, D.fix_lens(288n, Array.new(U32, 9n, 0), 0), Arr.AR.toArr(FLT()), FL.eq()),
    Equal.trans(D.Hs, D.Hs{D.huf_build(Arr.AR.toArr(FLT()), 288), D.huf_build(Array.new(U32, 5n, 5), 30)}, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.huf_build(Array.new(U32, 5n, 5), 30)}, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}},
      Equal.cong(D.Huf, D.Hs, x => D.Hs{x, D.huf_build(Array.new(U32, 5n, 5), 30)}, D.huf_build(Arr.AR.toArr(FLT()), 288), D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, h1),
      Equal.trans(D.Hs, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.huf_build(Array.new(U32, 5n, 5), 30)}, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.huf_build(Arr.AR.toArr(FDT()), 30)}, D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}},
        Equal.cong(Array<U32>, D.Hs, a => D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, D.huf_build(a, 30)}, Array.new(U32, 5n, 5), Arr.AR.toArr(FDT()), Vt.new(5n, 5)),
        Equal.cong(D.Huf, D.Hs, x => D.Hs{D.Huf{Arr.AR.toArr(K.Cz(St.fixlit())), Arr.AR.toArr(T.SY(St.fixlit())), D.hfast_of(Arr.AR.toArr(FLT()), Arr.AR.toArr(K.Cz(St.fixlit())), 288)}, x}, D.huf_build(Arr.AR.toArr(FDT()), 30), D.Huf{Arr.AR.toArr(K.Cz(St.fixdst())), Arr.AR.toArr(T.SY(St.fixdst())), D.hfast_of(Arr.AR.toArr(FDT()), Arr.AR.toArr(K.Cz(St.fixdst())), 30)}, h2)))))
