# SPEC.bend against the proof's model, Huffman codes (PROOF-PLAN.md, "SPEC.bend
# and the model"): SPEC's codes are U32 lengths and U32 arithmetic; the
# model's are their values (mt) and Nat arithmetic. A SPEC code that is
# usable (code_ok) and has at most 512 lengths is hvalid, and a SPEC
# codeword is the model's hbits of a live symbol.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./hbits.bend as Hi
import ./hmath.bend as H
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./reader.bend as Rd
import ./cs1.bend as C1
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Comparisons and small facts
# ---------------------------

def ueqn(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

def tu(+b: Bool) -> {U32.to_nat(Bool.to_u32(b)) == Bool.pick(Nat, b, 1n, 0n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pk.le(+b: Bool) -> {Nat.is_lt(1n, Bool.pick(Nat, b, 1n, 0n)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a count of the first k is at most the length
def hcnt.le(+xs: List<&2, Nat>, +k: Nat, +L: Nat) -> {Nat.is_lt(S.lenl(xs), S.hcnt(xs, k, L)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match k:
        case 0n:
          Arr.V.Lt.no0(1n+S.lenl(t))
        case 1n+(+j):
          Hl.le.add2(Bool.pick(Nat, Nat.is_eq(h, L), 1n, 0n), S.hcnt(t, j, L), 1n, S.lenl(t), pk.le(Nat.is_eq(h, L)), hcnt.le(t, j, L))

def lenmt(+xs: List<&2, U32>) -> {S.lenl(Hl.mt(xs)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, S.lenl(Hl.mt(t)), List.length(&2, U32, t), lenmt(t))

# 512 < 2^32
def b512() -> {Nat.is_lt(512n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lt.rw(512n, Arr.AR.P2(9n), Arr.C4.Nat.up(32n, 1n), {==}, Nt.p2up(9n, 32n, {==}))

# x <= 512 gives x < 2^32
def u512(+x: Nat, +h: {Nat.is_lt(512n, x) == False{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(x, 512n, Arr.C4.Nat.up(32n, 1n), h, b512())

# Counts
# ------

# bl_count over the first n lengths is hcnt (at most 512 lengths)
def blc.take(+lens: List<&2, U32>, +n: Nat, +l: U32, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}) -> {U32.to_nat(Sp.bl_count(List.take(&2, U32, lens, n), l)) == S.hcnt(Hl.mt(lens), n, U32.to_nat(l)) : Nat}:
  match lens:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match n:
        case 0n:
          {==}
        case 1n+(+p):
          +L = U32.to_nat(l)
          +hnt = Hl.nl.trans(S.lenl(Hl.mt(t)), 1n+S.lenl(Hl.mt(t)), 512n, Arr.V.Lt.asym(S.lenl(Hl.mt(t)), 1n+S.lenl(Hl.mt(t)), Nt.lt.self(S.lenl(Hl.mt(t)))), hn)
          +ih = blc.take(t, p, l, hnt)
          +ep = Equal.trans(Nat, U32.to_nat(Bool.to_u32(U32.is_eq(h, l))), U32.to_nat(Bool.to_u32(Nat.is_eq(U32.to_nat(h), L))), Bool.pick(Nat, Nat.is_eq(U32.to_nat(h), L), 1n, 0n),
            Equal.cong(Bool, Nat, b => U32.to_nat(Bool.to_u32(b)), U32.is_eq(h, l), Nat.is_eq(U32.to_nat(h), L), ueqn(h, l)), tu(Nat.is_eq(U32.to_nat(h), L)))
          +X = Nat.add(U32.to_nat(Bool.to_u32(U32.is_eq(h, l))), U32.to_nat(Sp.bl_count(List.take(&2, U32, t, p), l)))
          +Y = S.hcnt(Hl.mt(Con{h, t}), 1n+p, L)
          +exy = Equal.trans(Nat, X, Nat.add(Bool.pick(Nat, Nat.is_eq(U32.to_nat(h), L), 1n, 0n), U32.to_nat(Sp.bl_count(List.take(&2, U32, t, p), l))), Y,
            Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(Sp.bl_count(List.take(&2, U32, t, p), l))), U32.to_nat(Bool.to_u32(U32.is_eq(h, l))), Bool.pick(Nat, Nat.is_eq(U32.to_nat(h), L), 1n, 0n), ep),
            Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Nat.is_eq(U32.to_nat(h), L), 1n, 0n), z), U32.to_nat(Sp.bl_count(List.take(&2, U32, t, p), l)), S.hcnt(Hl.mt(t), p, L), ih))
          +hy = u512(Y, Hl.nl.trans(Y, S.lenl(Hl.mt(Con{h, t})), 512n, hcnt.le(Hl.mt(Con{h, t}), 1n+p, L), hn))
          +hx = Nt.lt.rw(X, Y, Arr.C4.Nat.up(32n, 1n), exy, hy)
          Equal.trans(Nat, U32.to_nat(U32.add(Bool.to_u32(U32.is_eq(h, l)), Sp.bl_count(List.take(&2, U32, t, p), l))), X, Y, Arr.BP.U.add(Bool.to_u32(U32.is_eq(h, l)), Sp.bl_count(List.take(&2, U32, t, p), l), hx), exy)

def take.len(+lens: List<&2, U32>) -> {List.take(&2, U32, lens, List.length(&2, U32, lens)) == lens : List<&2, U32>}:
  match lens:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{h, r}, List.take(&2, U32, t, List.length(&2, U32, t)), t, take.len(t))

# bl_count over all lengths is hcount's count
def blc(+lens: List<&2, U32>, +l: U32, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}) -> {U32.to_nat(Sp.bl_count(lens, l)) == S.hcnt(Hl.mt(lens), S.lenl(Hl.mt(lens)), U32.to_nat(l)) : Nat}:
  +N = List.length(&2, U32, lens)
  Equal.trans(Nat, U32.to_nat(Sp.bl_count(lens, l)), U32.to_nat(Sp.bl_count(List.take(&2, U32, lens, N), l)), S.hcnt(Hl.mt(lens), S.lenl(Hl.mt(lens)), U32.to_nat(l)),
    Equal.cong(List<&2, U32>, Nat, r => U32.to_nat(Sp.bl_count(r, l)), lens, List.take(&2, U32, lens, N), Equal.sym(List<&2, U32>, List.take(&2, U32, lens, N), lens, take.len(lens))),
    Equal.trans(Nat, U32.to_nat(Sp.bl_count(List.take(&2, U32, lens, N), l)), S.hcnt(Hl.mt(lens), N, U32.to_nat(l)), S.hcnt(Hl.mt(lens), S.lenl(Hl.mt(lens)), U32.to_nat(l)),
      blc.take(lens, N, l, hn),
      Equal.cong(Nat, Nat, k => S.hcnt(Hl.mt(lens), k, U32.to_nat(l)), N, S.lenl(Hl.mt(lens)), Equal.sym(Nat, S.lenl(Hl.mt(lens)), N, lenmt(lens)))))

# step 1's count is hcount
def blc0(+lens: List<&2, U32>, +k: Nat, +hk: {Nat.is_lt(k, 16n) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}) -> {U32.to_nat(Sp.bl_count0(lens, k)) == S.hcount(Hl.mt(lens), k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, U32.to_nat(Sp.bl_count(lens, U32.from_nat(1n+j))), S.hcnt(Hl.mt(lens), S.lenl(Hl.mt(lens)), U32.to_nat(U32.from_nat(1n+j))), S.hcount(Hl.mt(lens), 1n+j),
        blc(lens, U32.from_nat(1n+j), hn),
        Equal.cong(Nat, Nat, z => S.hcnt(Hl.mt(lens), S.lenl(Hl.mt(lens)), z), U32.to_nat(U32.from_nat(1n+j)), 1n+j, Rd.fn.ok(1n+j, Arr.BP.lt.trans(1n+j, 16n, 17n, hk, {==}))))

# Kraft
# -----

# kraft_one(l) = 2^(15 - l) as a shift of 1 (l <= 15)
def kw(+L: Nat, +hle: {Nat.is_le(L, 15n) == True{} : Bool}) -> {U32.shrn(32768, L) == U32.shln(1, U32.to_nat((15 - U32.from_nat(L) : U32))) : U32}:
  match L:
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
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n+(+e):
      Arr.C1.Bool.clash.ft({U32.shrn(32768, 16n+e) == U32.shln(1, U32.to_nat((15 - U32.from_nat(16n+e) : U32))) : U32}, hle)

def kone.go(+h: U32, +L: Nat, +hL: {U32.to_nat(h) == L : Nat}, +hle: {Nat.is_le(L, 15n) == True{} : Bool}) -> {U32.to_nat(Sp.kraft_one(h)) == Hl.kterm(L) : Nat}:
  match L:
    case 0n:
      +e0 = Nt.uinj(h, 0, hL)
      Equal.cong(U32, Nat, u => U32.to_nat(Sp.kraft_one(u)), h, 0, e0)
    case 1n+(+m):
      +hz = Equal.trans(Bool, U32.is_zero(h), Nat.is_eq(U32.to_nat(h), 0n), False{}, ueqn(h, 0), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U32.to_nat(h), 1n+m, hL))
      +e1 = Equal.cong(Bool, U32, z => Sp.kraft_one.if(h, z), U32.is_zero(h), False{}, hz)
      +eh = Nt.hfl(h, 1n+m, hL)
      +e2 = Equal.trans(U32, U32.shrn(32768, U32.to_nat(h)), U32.shrn(32768, 1n+m), U32.shln(1, U32.to_nat((15 - h : U32))),
        Equal.cong(Nat, U32, z => U32.shrn(32768, z), U32.to_nat(h), 1n+m, hL),
        Equal.trans(U32, U32.shrn(32768, 1n+m), U32.shln(1, U32.to_nat((15 - U32.from_nat(1n+m) : U32))), U32.shln(1, U32.to_nat((15 - h : U32))), kw(1n+m, hle),
          Equal.cong(U32, U32, u => U32.shln(1, U32.to_nat((15 - u : U32))), U32.from_nat(1n+m), h, eh)))
      Equal.trans(Nat, U32.to_nat(Sp.kraft_one(h)), U32.to_nat(U32.shln(1, U32.to_nat((15 - h : U32)))), Hl.kterm(1n+m),
        Equal.cong(U32, Nat, u => U32.to_nat(u), Sp.kraft_one(h), U32.shln(1, U32.to_nat((15 - h : U32))), Equal.trans(U32, Sp.kraft_one(h), U32.shrn(32768, U32.to_nat(h)), U32.shln(1, U32.to_nat((15 - h : U32))), e1, e2)),
        Hl.TMn(h, 1n+m, hL, {==}, hle))

def le15.u(+h: U32, +hh: {U32.is_le(h, 15) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(h), 15n) == True{} : Bool}:
  Hl.u.le(h, 15, hh)

# lens_le15 is all_le15 of the values
def le15(+lens: List<&2, U32>, +h: {Sp.lens_le15(lens) == True{} : Bool}) -> {S.all_le15(Hl.mt(lens)) == True{} : Bool}:
  match lens:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(Nat.is_le(U32.to_nat(x), 15n), S.all_le15(Hl.mt(t)), le15.u(x, Arr.BP.and.l(U32.is_le(x, 15), Sp.lens_le15(t), h)), le15(t, Arr.BP.and.r(U32.is_le(x, 15), Sp.lens_le15(t), h)))

# the Kraft sum, in U32 and in Nat, while it stays below 2^32
def kraft.nat(+lens: List<&2, U32>, +hle: {Sp.lens_le15(lens) == True{} : Bool}, +hb: {Nat.is_lt(S.kraft_go(Hl.mt(lens)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(Sp.kraft(lens)) == S.kraft_go(Hl.mt(lens)) : Nat}:
  match lens:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = le15.u(h, Arr.BP.and.l(U32.is_le(h, 15), Sp.lens_le15(t), hle))
      +ht = Arr.BP.and.r(U32.is_le(h, 15), Sp.lens_le15(t), hle)
      +K = S.kraft_go(Hl.mt(Con{h, t}))
      +ekg = Equal.sym(Nat, S.kraft_go(Hl.mt(Con{h, t})), Nat.add(Hl.kterm(U32.to_nat(h)), S.kraft_go(Hl.mt(t))), Hl.kg(U32.to_nat(h), Hl.mt(t)))
      +hbt = Nt.lt.k(Hl.kterm(U32.to_nat(h)), S.kraft_go(Hl.mt(t)), Arr.C4.Nat.up(32n, 1n), Nt.lt.rw(Nat.add(Hl.kterm(U32.to_nat(h)), S.kraft_go(Hl.mt(t))), K, Arr.C4.Nat.up(32n, 1n), ekg, hb))
      +ih = kraft.nat(t, ht, hbt)
      +e1 = kone.go(h, U32.to_nat(h), {==}, h1)
      +X = Nat.add(U32.to_nat(Sp.kraft_one(h)), U32.to_nat(Sp.kraft(t)))
      +ex = Equal.trans(Nat, X, Nat.add(Hl.kterm(U32.to_nat(h)), S.kraft_go(Hl.mt(t))), K,
        Equal.trans(Nat, X, Nat.add(Hl.kterm(U32.to_nat(h)), U32.to_nat(Sp.kraft(t))), Nat.add(Hl.kterm(U32.to_nat(h)), S.kraft_go(Hl.mt(t))),
          Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(Sp.kraft(t))), U32.to_nat(Sp.kraft_one(h)), Hl.kterm(U32.to_nat(h)), e1),
          Equal.cong(Nat, Nat, z => Nat.add(Hl.kterm(U32.to_nat(h)), z), U32.to_nat(Sp.kraft(t)), S.kraft_go(Hl.mt(t)), ih)),
        ekg)
      Equal.trans(Nat, U32.to_nat(U32.add(Sp.kraft_one(h), Sp.kraft(t))), X, K, Arr.BP.U.add(Sp.kraft_one(h), Sp.kraft(t), Nt.lt.rw(X, K, Arr.C4.Nat.up(32n, 1n), ex, hb)), ex)

# the Kraft sum is at most 2^15 per length
def kgk(+xs: List<&2, Nat>, +P: Nat, +eP: {S.p2(15n) == P : Nat}) -> {Nat.is_lt(Hl.kk(S.lenl(xs), P), S.kraft_go(xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Bool, Nat.is_lt(Nat.add(P, Hl.kk(S.lenl(t), P)), S.kraft_go(Con{h, t})), Nat.is_lt(Nat.add(P, Hl.kk(S.lenl(t), P)), Nat.add(Hl.kterm(h), S.kraft_go(t))), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, Hl.kk(S.lenl(t), P)), z), S.kraft_go(Con{h, t}), Nat.add(Hl.kterm(h), S.kraft_go(t)), Hl.kg(h, t)),
        Hl.le.add2(Hl.kterm(h), S.kraft_go(t), P, Hl.kk(S.lenl(t), P), Hl.KT(P, eP, h), kgk(t, P, eP)))

# ... so at most 512 lengths sum below 2^32
def kbound(+xs: List<&2, Nat>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hn: {Nat.is_lt(S.p2(9n), S.lenl(xs)) == False{} : Bool}) -> {Nat.is_lt(S.kraft_go(xs), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +Y = Arr.AR.P2(Nat.add(9n, 15n))
  +e1 = Equal.trans(Nat, Hl.kk(S.p2(9n), P), Hl.kk(S.p2(9n), S.p2(15n)), Y,
    Equal.cong(Nat, Nat, z => Hl.kk(S.p2(9n), z), P, S.p2(15n), Equal.sym(Nat, S.p2(15n), P, eP)),
    Equal.trans(Nat, Hl.kk(S.p2(9n), S.p2(15n)), S.p2(Nat.add(9n, 15n)), Y, Hl.kk.p2(9n, 15n), Equal.sym(Nat, Y, S.p2(Nat.add(9n, 15n)), Hl.PP(Nat.add(9n, 15n)))))
  +h1 = Hl.nl.trans(S.kraft_go(xs), Hl.kk(S.lenl(xs), P), Hl.kk(S.p2(9n), P), kgk(xs, P, eP), Hl.kk.mono(S.lenl(xs), S.p2(9n), P, hn))
  +h2 = Equal.trans(Bool, Nat.is_lt(Y, S.kraft_go(xs)), Nat.is_lt(Hl.kk(S.p2(9n), P), S.kraft_go(xs)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.kraft_go(xs)), Y, Hl.kk(S.p2(9n), P), Equal.sym(Nat, Hl.kk(S.p2(9n), P), Y, e1)), h1)
  Arr.BP.le.lt.trans(S.kraft_go(xs), Y, Arr.C4.Nat.up(32n, 1n), h2, Nt.p2up(Nat.add(9n, 15n), 32n, {==}))

# a usable SPEC code of at most 512 lengths is hvalid
def cok(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +h: {Sp.code_ok(lens) == True{} : Bool}) -> {S.hvalid(Hl.mt(lens), P) == True{} : Bool}:
  +hl = Arr.BP.and.l(Sp.lens_le15(lens), U32.is_le(Sp.kraft(lens), 32768), h)
  +hk = Arr.BP.and.r(Sp.lens_le15(lens), U32.is_le(Sp.kraft(lens), 32768), h)
  +KG = S.kraft_go(Hl.mt(lens))
  +ek = kraft.nat(lens, hl, kbound(Hl.mt(lens), P, eP, hn))
  +hk2 = Equal.trans(Bool, Nat.is_le(KG, P), Nat.is_le(U32.to_nat(Sp.kraft(lens)), U32.to_nat(32768)), True{},
    Equal.trans(Bool, Nat.is_le(KG, P), Nat.is_le(U32.to_nat(Sp.kraft(lens)), P), Nat.is_le(U32.to_nat(Sp.kraft(lens)), U32.to_nat(32768)),
      Equal.cong(Nat, Bool, z => Nat.is_le(z, P), KG, U32.to_nat(Sp.kraft(lens)), Equal.sym(Nat, U32.to_nat(Sp.kraft(lens)), KG, ek)),
      Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(Sp.kraft(lens)), z), P, U32.to_nat(32768), Equal.sym(Nat, U32.to_nat(32768), P, Hl.e32768(P, eP)))),
    Hl.u.le(Sp.kraft(lens), 32768, hk))
  Arr.BP.and.mk(S.all_le15(Hl.mt(lens)), Nat.is_le(KG, P), le15(lens, hl), hk2)

# Bit order
# ---------

def rv(+xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      []
    case Con{+h, +t}:
      S.app(rv(t), [h])

def rv.snoc(+xs: List<&2, Bool>, +b: Bool) -> {rv(S.app(xs, [b])) == Con{b, rv(xs)} : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, [h]), rv(S.app(t, [b])), Con{b, rv(t)}, rv.snoc(t, b))

def halfk(+k: Nat, +x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+(+p):
      Hi.half(halfk(p, x))

def hk.comm(+k: Nat, +x: Nat) -> {halfk(k, Hi.half(x)) == Hi.half(halfk(k, x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Hi.half(z), halfk(p, Hi.half(x)), Hi.half(halfk(p, x)), hk.comm(p, x))

def lsb.snoc(+k: Nat, +x: Nat) -> {Hi.lsb(1n+k, x) == S.app(Hi.lsb(k, x), [Hi.odd(halfk(k, x))]) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, Bool>, Con{Hi.odd(x), Hi.lsb(1n+p, Hi.half(x))}, Con{Hi.odd(x), S.app(Hi.lsb(p, Hi.half(x)), [Hi.odd(halfk(p, Hi.half(x)))])}, Con{Hi.odd(x), S.app(Hi.lsb(p, Hi.half(x)), [Hi.odd(Hi.half(halfk(p, x)))])},
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Hi.odd(x), l}, Hi.lsb(1n+p, Hi.half(x)), S.app(Hi.lsb(p, Hi.half(x)), [Hi.odd(halfk(p, Hi.half(x)))]), lsb.snoc(p, Hi.half(x))),
        Equal.cong(Nat, List<&2, Bool>, z => Con{Hi.odd(x), S.app(Hi.lsb(p, Hi.half(x)), [Hi.odd(z)])}, halfk(p, Hi.half(x)), Hi.half(halfk(p, x)), hk.comm(p, x)))

def shrn.nat(+c: U32, +k: Nat) -> {U32.to_nat(U32.shrn(c, k)) == halfk(k, U32.to_nat(c)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, U32.to_nat(U32.shrn(U32.shrn(c, p), 1n)), Hi.half(U32.to_nat(U32.shrn(c, p))), Hi.half(halfk(p, U32.to_nat(c))), Hi.U.half(U32.shrn(c, p)),
        Equal.cong(Nat, Nat, z => Hi.half(z), U32.to_nat(U32.shrn(c, p)), halfk(p, U32.to_nat(c)), shrn.nat(c, p)))

# SPEC's msb is the reversed low bits
def smsb.rv(+c: U32, +k: Nat) -> {Sp.msb(c, k) == rv(Hi.lsb(k, U32.to_nat(c))) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +x = U32.to_nat(c)
      +eb = Equal.trans(Bool, U32.is_eq(U32.and(U32.shrn(c, p), 1), 1), Hi.odd(U32.to_nat(U32.shrn(c, p))), Hi.odd(halfk(p, x)), Hi.U.odd(U32.shrn(c, p)),
        Equal.cong(Nat, Bool, z => Hi.odd(z), U32.to_nat(U32.shrn(c, p)), halfk(p, x), shrn.nat(c, p)))
      Equal.trans(List<&2, Bool>, Con{U32.is_eq(U32.and(U32.shrn(c, p), 1), 1), Sp.msb(c, p)}, Con{Hi.odd(halfk(p, x)), rv(Hi.lsb(p, x))}, rv(Hi.lsb(1n+p, x)),
        Equal.trans(List<&2, Bool>, Con{U32.is_eq(U32.and(U32.shrn(c, p), 1), 1), Sp.msb(c, p)}, Con{Hi.odd(halfk(p, x)), Sp.msb(c, p)}, Con{Hi.odd(halfk(p, x)), rv(Hi.lsb(p, x))},
          Equal.cong(Bool, List<&2, Bool>, b => Con{b, Sp.msb(c, p)}, U32.is_eq(U32.and(U32.shrn(c, p), 1), 1), Hi.odd(halfk(p, x)), eb),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Hi.odd(halfk(p, x)), l}, Sp.msb(c, p), rv(Hi.lsb(p, x)), smsb.rv(c, p))),
        Equal.sym(List<&2, Bool>, rv(Hi.lsb(1n+p, x)), Con{Hi.odd(halfk(p, x)), rv(Hi.lsb(p, x))},
          Equal.trans(List<&2, Bool>, rv(Hi.lsb(1n+p, x)), rv(S.app(Hi.lsb(p, x), [Hi.odd(halfk(p, x))])), Con{Hi.odd(halfk(p, x)), rv(Hi.lsb(p, x))},
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => rv(l), Hi.lsb(1n+p, x), S.app(Hi.lsb(p, x), [Hi.odd(halfk(p, x))]), lsb.snoc(p, x)),
            rv.snoc(Hi.lsb(p, x), Hi.odd(halfk(p, x))))))

# the model's msb (of a value below 2^k) is the reversed low bits
def msb.rv(+k: Nat, +c: Nat, +hc: {Nat.is_lt(c, S.p2(k)) == True{} : Bool}) -> {S.msb(k, c) == rv(Hi.lsb(k, c)) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hh = Hi.half.lt(c, S.p2(p), hc)
      Equal.trans(List<&2, Bool>, S.msb(1n+p, c), S.app(S.msb(p, Hi.half(c)), [Hi.odd(c)]), S.app(rv(Hi.lsb(p, Hi.half(c))), [Hi.odd(c)]),
        Hi.msb.snoc(p, c, hc, Nat.is_lt(c, S.p2(p)), {==}),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, [Hi.odd(c)]), S.msb(p, Hi.half(c)), rv(Hi.lsb(p, Hi.half(c))), msb.rv(p, Hi.half(c), hh)))

def msb.eq(+c: U32, +k: Nat, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(k)) == True{} : Bool}) -> {Sp.msb(c, k) == S.msb(k, U32.to_nat(c)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, Sp.msb(c, k), rv(Hi.lsb(k, U32.to_nat(c))), S.msb(k, U32.to_nat(c)), smsb.rv(c, k), Equal.sym(List<&2, Bool>, S.msb(k, U32.to_nat(c)), rv(Hi.lsb(k, U32.to_nat(c))), msb.rv(k, U32.to_nat(c), hc)))
