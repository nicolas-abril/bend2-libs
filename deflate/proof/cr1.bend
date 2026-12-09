# The model against SPEC.bend, bits, codes and symbols (PROOF-PLAN.md,
# "SPEC.bend and the model", law conforms): the converse of cs1-cs3. A
# value below 2^n written in n bits is a `Bits` field; an hvalid code of
# at most 512 lengths is usable (code_ok); the model's hbits of a live
# symbol is SPEC's codeword, so it is a `Sym`.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./hbits.bend as Hi
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./rbits.bend as RB
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs3.bend as C3
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Bits
# ----

def bup.s(+b: Bool, +a: Nat) -> {Hi.bup(b, 1n+a) == 2n+Hi.bup(b, a) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# a number is its low bit over its half
def bup.split(x: Nat) -> {Hi.bup(Hi.odd(x), Hi.half(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+y):
      Equal.trans(Nat, Hi.bup(Hi.odd(y), 1n+Hi.half(y)), 2n+Hi.bup(Hi.odd(y), Hi.half(y)), 2n+y, bup.s(Hi.odd(y), Hi.half(y)),
        Equal.cong(Nat, Nat, z => 2n+z, Hi.bup(Hi.odd(y), Hi.half(y)), y, bup.split(y)))

def val.bup(+b: Bool, +t: List<&2, Bool>) -> {S.val(Con{b, t}) == Hi.bup(b, S.val(t)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def lt1(+x: Nat, +h: {Nat.is_lt(x, 1n) == True{} : Bool}) -> {0n == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Arr.V.Lt.no0(y)), h))

# the value of the low k bits of x < 2^k is x
def val.lsb(k: Nat, +x: Nat, +h: {Nat.is_lt(x, S.p2(k)) == True{} : Bool}) -> {S.val(Hi.lsb(k, x)) == x : Nat}:
  match k:
    case 0n:
      lt1(x, h)
    case 1n+(+p):
      Equal.trans(Nat, S.val(Con{Hi.odd(x), Hi.lsb(p, Hi.half(x))}), Hi.bup(Hi.odd(x), S.val(Hi.lsb(p, Hi.half(x)))), x, val.bup(Hi.odd(x), Hi.lsb(p, Hi.half(x))),
        Equal.trans(Nat, Hi.bup(Hi.odd(x), S.val(Hi.lsb(p, Hi.half(x)))), Hi.bup(Hi.odd(x), Hi.half(x)), x,
          Equal.cong(Nat, Nat, z => Hi.bup(Hi.odd(x), z), S.val(Hi.lsb(p, Hi.half(x))), Hi.half(x), val.lsb(p, Hi.half(x), Hi.half.lt(x, S.p2(p), h))),
          bup.split(x)))

def val.bitsn(+k: Nat, +v: U32, +h: {Nat.is_lt(U32.to_nat(v), S.p2(k)) == True{} : Bool}) -> {S.val(S.bitsn(k, v)) == U32.to_nat(v) : Nat}:
  Equal.trans(Nat, S.val(S.bitsn(k, v)), S.val(Hi.lsb(k, U32.to_nat(v))), U32.to_nat(v), Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.bitsn(k, v), Hi.lsb(k, U32.to_nat(v)), Hi.bitsn.lsb(k, v)),
    val.lsb(k, U32.to_nat(v), h))

# a value below 2^n, n < 32, written in n bits is a Bits field
def bits.mk(+n: Nat, +v: U32, +bits: List<&2, Bool>, +rest: List<&2, Bool>, +h32: {Nat.is_lt(n, 32n) == True{} : Bool}, +hv: {Nat.is_lt(U32.to_nat(v), S.p2(n)) == True{} : Bool}, +hb: {bits == S.app(S.bitsn(n, v), rest) : List<&2, Bool>}) -> Sp.Bits<n, bits, v, rest>:
  +ex = S.bitsn(n, v)
  +eL = Equal.trans(Nat, List.length(&2, Bool, ex), S.blen(ex), n, C1.len.eq(ex), RB.bits.len(n, v))
  +hl = Nt.lt.rw(S.blen(ex), n, 32n, RB.bits.len(n, v), h32)
  +eV = Nt.uinj(Sp.lsb(ex), v, Equal.trans(Nat, U32.to_nat(Sp.lsb(ex)), S.val(ex), U32.to_nat(v), C1.lsb.nat(ex, hl), val.bitsn(n, v, hv)))
  Sp.Bits{ex, eL, Equal.trans(List<&2, Bool>, bits, S.app(ex, rest), List.append(&2, Bool, ex, rest), hb, Equal.sym(List<&2, Bool>, List.append(&2, Bool, ex, rest), S.app(ex, rest), C1.app.eq(ex, rest))), eV}

# Codes
# -----

def u.le.r(+a: U32, +b: U32, +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), True{},
    Equal.sym(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b), Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))), h)

def le15.r(+lens: List<&2, U32>, +h: {S.all_le15(Hl.mt(lens)) == True{} : Bool}) -> {Sp.lens_le15(lens) == True{} : Bool}:
  match lens:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_le(x, 15), Sp.lens_le15(t), u.le.r(x, 15, Arr.BP.and.l(Nat.is_le(U32.to_nat(x), 15n), S.all_le15(Hl.mt(t)), h)), le15.r(t, Arr.BP.and.r(Nat.is_le(U32.to_nat(x), 15n), S.all_le15(Hl.mt(t)), h)))

# an hvalid code of at most 512 lengths is usable
def cok.r(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +h: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}) -> {Sp.code_ok(lens) == True{} : Bool}:
  +ha = Arr.BP.and.l(S.all_le15(Hl.mt(lens)), Nat.is_le(S.kraft_go(Hl.mt(lens)), P), h)
  +hk = Arr.BP.and.r(S.all_le15(Hl.mt(lens)), Nat.is_le(S.kraft_go(Hl.mt(lens)), P), h)
  +hl = le15.r(lens, ha)
  +KG = S.kraft_go(Hl.mt(lens))
  +ek = C2.kraft.nat(lens, hl, C2.kbound(Hl.mt(lens), P, eP, hn))
  +hk2 = Equal.trans(Bool, Nat.is_le(U32.to_nat(Sp.kraft(lens)), U32.to_nat(32768)), Nat.is_le(KG, P), True{},
    Equal.trans(Bool, Nat.is_le(U32.to_nat(Sp.kraft(lens)), U32.to_nat(32768)), Nat.is_le(KG, U32.to_nat(32768)), Nat.is_le(KG, P),
      Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(32768)), U32.to_nat(Sp.kraft(lens)), KG, ek),
      Equal.cong(Nat, Bool, z => Nat.is_le(KG, z), U32.to_nat(32768), P, Hl.e32768(P, eP))),
    hk)
  Arr.BP.and.mk(Sp.lens_le15(lens), U32.is_le(Sp.kraft(lens), 32768), hl, u.le.r(Sp.kraft(lens), 32768, hk2))

# Symbols
# -------

def get.none(+lens: List<&2, U32>, +n: Nat, +h: {List.get(&2, U32, lens, n) == None{} : Maybe<&2, U32>}) -> {Nat.is_lt(n, S.lenl(Hl.mt(lens))) == False{} : Bool}:
  match lens n:
    case Nil{} n:
      Arr.V.Lt.no0(n)
    case Con{+x, +t} 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, S.lenl(Hl.mt(Con{x, t}))) == False{} : Bool}, Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_none(&2, U32, m), Some{x}, None{}, h))
    case Con{+x, +t} 1n+(+m):
      get.none(t, m, h)

def cw.mk.l(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +n: Nat, +l: U32, +hg: {List.get(&2, U32, lens, n) == Some{l} : Maybe<&2, U32>}, z: Bool, +hz: {U32.is_zero(l) == z : Bool}, +hl: {Hb.live(Hl.mt(lens), n) == True{} : Bool})
    -> {Sp.codeword.len(lens, n, l, z) == Some{S.hbits(Hl.mt(lens), n)} : Maybe<&2, List<&2, Bool>>}:
  match z:
    case True{}:
      +e0 = Equal.trans(Bool, Nat.is_eq(S.nth(Hl.mt(lens), n), 0n), Nat.is_eq(U32.to_nat(l), 0n), True{}, Equal.cong(Nat, Bool, w => Nat.is_eq(w, 0n), S.nth(Hl.mt(lens), n), U32.to_nat(l), C3.get.nth(lens, n, l, hg)),
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(l), 0n), U32.is_eq(l, 0), True{}, Equal.sym(Bool, U32.is_eq(l, 0), Nat.is_eq(U32.to_nat(l), 0n), C2.ueqn(l, 0)), hz))
      +h2 = Arr.BP.and.r(Nat.is_lt(n, S.lenl(Hl.mt(lens))), Bool.not(Nat.is_eq(S.nth(Hl.mt(lens), n), 0n)), hl)
      Arr.C1.Bool.clash.ft({Sp.codeword.len(lens, n, l, True{}) == Some{S.hbits(Hl.mt(lens), n)} : Maybe<&2, List<&2, Bool>>},
        Equal.trans(Bool, False{}, Bool.not(Nat.is_eq(S.nth(Hl.mt(lens), n), 0n)), True{}, Equal.cong(Bool, Bool, b => Bool.not(b), True{}, Nat.is_eq(S.nth(Hl.mt(lens), n), 0n), Equal.sym(Bool, Nat.is_eq(S.nth(Hl.mt(lens), n), 0n), True{}, e0)), h2))
    case False{}:
      +cw = Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l))
      Equal.cong(List<&2, Bool>, Maybe<&2, List<&2, Bool>>, c => Some{c}, cw, S.hbits(Hl.mt(lens), n), C3.cw.hb2(lens, P, eP, hv, hn, n, l, hg, cw, {==}, U32.to_nat(l), {==}, C3.nz(l, hz)))

def cw.mk.g(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +n: Nat, +m: Maybe<&2, U32>, +hm: {List.get(&2, U32, lens, n) == m : Maybe<&2, U32>}, +hl: {Hb.live(Hl.mt(lens), n) == True{} : Bool})
    -> {Sp.codeword.get(lens, n, m) == Some{S.hbits(Hl.mt(lens), n)} : Maybe<&2, List<&2, Bool>>}:
  match m:
    case None{}:
      +h1 = Arr.BP.and.l(Nat.is_lt(n, S.lenl(Hl.mt(lens))), Bool.not(Nat.is_eq(S.nth(Hl.mt(lens), n), 0n)), hl)
      Arr.C1.Bool.clash.ft({Sp.codeword.get(lens, n, None{}) == Some{S.hbits(Hl.mt(lens), n)} : Maybe<&2, List<&2, Bool>>},
        Equal.trans(Bool, False{}, Nat.is_lt(n, S.lenl(Hl.mt(lens))), True{}, Equal.sym(Bool, Nat.is_lt(n, S.lenl(Hl.mt(lens))), False{}, get.none(lens, n, hm)), h1))
    case Some{+l}:
      cw.mk.l(lens, P, eP, hv, hn, n, l, hm, U32.is_zero(l), {==}, hl)

# the model's hbits of a live symbol is its codeword
def cw.mk(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +s: U32, +hl: {Hb.live(Hl.mt(lens), U32.to_nat(s)) == True{} : Bool})
    -> {Sp.codeword(lens, s) == Some{S.hbits(Hl.mt(lens), U32.to_nat(s))} : Maybe<&2, List<&2, Bool>>}:
  cw.mk.g(lens, P, eP, hv, hn, U32.to_nat(s), List.get(&2, U32, lens, U32.to_nat(s)), {==}, hl)

# ... so it is a Sym
def sym.mk(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +s: U32, +hl: {Hb.live(Hl.mt(lens), U32.to_nat(s)) == True{} : Bool}, +bits: List<&2, Bool>, +rest: List<&2, Bool>, +hb: {bits == S.app(S.hbits(Hl.mt(lens), U32.to_nat(s)), rest) : List<&2, Bool>})
    -> Sp.Sym<lens, bits, s, rest>:
  +cw = S.hbits(Hl.mt(lens), U32.to_nat(s))
  Sp.Sym{cw, cw.mk(lens, P, eP, hv, hn, s, hl), Equal.trans(List<&2, Bool>, bits, S.app(cw, rest), List.append(&2, Bool, cw, rest), hb, Equal.sym(List<&2, Bool>, List.append(&2, Bool, cw, rest), S.app(cw, rest), C1.app.eq(cw, rest)))}
