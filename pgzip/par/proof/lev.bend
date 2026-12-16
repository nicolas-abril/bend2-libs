# lgr's constant facts (EV) hold for the program's own chunks: 2^18 words,
# 2^15 marker lanes (chain.bend's E0, run.bend's 16384n).
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/hfix.bend as Hx
import ../../../deflate/proof/hufflens.bend as Hl
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lgr.bend as Lg1

# powers of two as the machine's numbers
def P2U(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +u: U32, +e: {Arr.AR.A.pow(k) == u : U32}) -> {U32.to_nat(u) == Arr.AR.P2(k) : Nat}:
  Equal.trans(Nat, U32.to_nat(u), U32.to_nat(Arr.AR.A.pow(k)), Arr.AR.P2(k), Equal.cong(U32, Nat, w => U32.to_nat(w), u, Arr.AR.A.pow(k), Equal.sym(U32, Arr.AR.A.pow(k), u, e)), Arr.AR.pow.val(k, hk))

def S2U(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +u: U32, +e: {Arr.AR.A.pow(k) == u : U32}) -> {U32.to_nat(u) == S.p2(k) : Nat}:
  Equal.trans(Nat, U32.to_nat(u), Arr.AR.P2(k), S.p2(k), P2U(k, hk, u, e), Hl.PP(k))

# a comparison of two numbers the machine has
def LTU(+a: U32, +b: U32, +x: Nat, +y: Nat, +ha: {U32.to_nat(a) == x : Nat}, +hb: {U32.to_nat(b) == y : Nat}, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(x, y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, y), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), True{},
    Equal.trans(Bool, Nat.is_lt(x, y), Nat.is_lt(U32.to_nat(a), y), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)),
      Equal.cong(Nat, Bool, v => Nat.is_lt(v, y), x, U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), x, ha)),
      Equal.cong(Nat, Bool, v => Nat.is_lt(U32.to_nat(a), v), y, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), y, hb))),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Lk.u.lt(a, b), h))

def P2S(+k: Nat) -> {Nat.double(Arr.AR.P2(k)) == Arr.AR.P2(1n+k) : Nat}:
  {==}

def ASC(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, v => 1n+v, Nat.add(Nat.add(q, b), c), Nat.add(q, Nat.add(b, c)), ASC(q, b, c))

# four times a number, one step of it at a time: the checker compares
# closed numbers one deeper for each 1n+, and 16384 of them come close to
# its stack
def QUAD(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +eb: {b == Nat.add(a, a) : Nat}, +ec: {c == Nat.add(a, b) : Nat}, +ed: {d == Nat.add(a, c) : Nat}) -> {d == Nat.double(Nat.double(a)) : Nat}:
  +A2 = Nat.add(a, a)
  +e1 = Equal.trans(Nat, d, Nat.add(a, c), Nat.add(a, Nat.add(a, b)), ed, Equal.cong(Nat, Nat, v => Nat.add(a, v), c, Nat.add(a, b), ec))
  +e2 = Equal.trans(Nat, d, Nat.add(a, Nat.add(a, b)), Nat.add(a, Nat.add(a, A2)), e1, Equal.cong(Nat, Nat, v => Nat.add(a, Nat.add(a, v)), b, A2, eb))
  +e3 = Equal.trans(Nat, d, Nat.add(a, Nat.add(a, A2)), Nat.add(A2, A2), e2, Equal.sym(Nat, Nat.add(A2, A2), Nat.add(a, Nat.add(a, A2)), ASC(a, a, A2)))
  +e4 = Equal.trans(Nat, d, Nat.add(A2, A2), Nat.double(A2), e3, Equal.sym(Nat, Nat.double(A2), Nat.add(A2, A2), Nt.dbl.add(A2)))
  Equal.trans(Nat, d, Nat.double(A2), Nat.double(Nat.double(a)), e4, Equal.cong(Nat, Nat, v => Nat.double(v), A2, Nat.double(a), Equal.sym(Nat, Nat.double(a), A2, Nt.dbl.add(a))))

def P14() -> {16384n == Arr.AR.P2(14n) : Nat}:
  Equal.trans(Nat, 16384n, Nat.double(Nat.double(4096n)), Arr.AR.P2(14n), QUAD(4096n, 8192n, 12288n, 16384n, {==}, {==}, {==}),
    Equal.trans(Nat, Nat.double(Nat.double(4096n)), Nat.double(Nat.double(Arr.AR.P2(12n))), Arr.AR.P2(14n), Equal.cong(Nat, Nat, v => Nat.double(Nat.double(v)), 4096n, Arr.AR.P2(12n), {==}),
      Equal.trans(Nat, Nat.double(Nat.double(Arr.AR.P2(12n))), Nat.double(Arr.AR.P2(13n)), Arr.AR.P2(14n), Equal.cong(Nat, Nat, v => Nat.double(v), Nat.double(Arr.AR.P2(12n)), Arr.AR.P2(13n), P2S(12n)), P2S(13n))))

def U14() -> {U32.to_nat(16384) == 16384n : Nat}:
  Equal.trans(Nat, U32.to_nat(16384), Arr.AR.P2(14n), 16384n, P2U(14n, {==}, 16384, {==}), Equal.sym(Nat, 16384n, Arr.AR.P2(14n), P14()))

# half a window
def HM() -> {Nat.double(16384n) == Arr.AR.P2(15n) : Nat}:
  Equal.trans(Nat, Nat.double(16384n), Nat.double(Arr.AR.P2(14n)), Arr.AR.P2(15n), Equal.cong(Nat, Nat, v => Nat.double(v), 16384n, Arr.AR.P2(14n), P14()), P2S(14n))

# a sum of two of them, each at most 2^19
def GEU(+b: U32, +h: {U32.is_lt(524288, b) == False{} : Bool}) -> {Nat.is_lt(S.p2(19n), U32.to_nat(b)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.p2(19n), U32.to_nat(b)), Nat.is_lt(U32.to_nat(524288), U32.to_nat(b)), False{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, U32.to_nat(b)), S.p2(19n), U32.to_nat(524288), Equal.sym(Nat, U32.to_nat(524288), S.p2(19n), S2U(19n, {==}, 524288, {==}))),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(524288), U32.to_nat(b)), U32.is_lt(524288, b), False{}, Lk.u.lt(524288, b), h))

def SUM(+a: U32, +b: U32, +x: Nat, +y: Nat, +ha: {U32.to_nat(a) == x : Nat}, +hb: {U32.to_nat(b) == y : Nat}, +h1: {U32.is_lt(524288, a) == False{} : Bool}, +h2: {U32.is_lt(524288, b) == False{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(x, y) : Nat}:
  +e1 = Gh.UA(a, b, U32.to_nat(a), U32.to_nat(b), {==}, {==}, Hl.SB(U32.to_nat(a), U32.to_nat(b), 19n, 32n, S.p2(19n), {==}, GEU(a, h1), GEU(b, h2), {==}))
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(x, y), e1,
    Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(x, U32.to_nat(b)), Nat.add(x, y), Equal.cong(Nat, Nat, v => Nat.add(v, U32.to_nat(b)), U32.to_nat(a), x, ha), Equal.cong(Nat, Nat, v => Nat.add(x, v), U32.to_nat(b), y, hb)))

# 256 and two halves
def HQ() -> {U32.to_nat((256 + 32768 : U32)) == Nat.add(256n, Nat.double(16384n)) : Nat}:
  SUM(256, 32768, 256n, Nat.double(16384n), {==}, Equal.trans(Nat, U32.to_nat(32768), Arr.AR.P2(15n), Nat.double(16384n), P2U(15n, {==}, 32768, {==}), Equal.sym(Nat, Nat.double(16384n), Arr.AR.P2(15n), HM())), {==}, {==})

# a segment's room in a chunk
def HLM() -> {Nat.is_lt(Nat.add(U32.to_nat(C.pl_lim(17n)), 15n), Nat.double(Arr.AR.P2(18n))) == True{} : Bool}:
  LTU((C.pl_lim(17n) + 15 : U32), 524288, Nat.add(U32.to_nat(C.pl_lim(17n)), 15n), Nat.double(Arr.AR.P2(18n)), SUM(C.pl_lim(17n), 15, U32.to_nat(C.pl_lim(17n)), 15n, {==}, {==}, {==}, {==}), Equal.trans(Nat, U32.to_nat(524288), Arr.AR.P2(19n), Nat.double(Arr.AR.P2(18n)), P2U(19n, {==}, 524288, {==}), Equal.sym(Nat, Nat.double(Arr.AR.P2(18n)), Arr.AR.P2(19n), P2S(18n))), {==})

# the facts as EV has them
def E.lim() -> {Nat.is_lt(Nat.add(U32.to_nat(C.pl_lim(17n)), 15n), Nat.double(Arr.AR.P2(1n+17n))) == True{} : Bool}:
  HLM()

def E.Ql() -> {Nat.is_lt(S.p2(15n), 1n+U32.to_nat(C.pl_lim(17n))) == True{} : Bool}:
  Nt.lt.le1(S.p2(15n), U32.to_nat(C.pl_lim(17n)), LTU(32768, C.pl_lim(17n), S.p2(15n), U32.to_nat(C.pl_lim(17n)), S2U(15n, {==}, 32768, {==}), {==}, {==}))

def E.me() -> {Nat.is_lt(16384n, 1n+Arr.AR.P2(1n+17n)) == True{} : Bool}:
  Nt.lt.le1(16384n, Arr.AR.P2(18n), LTU(16384, 262144, 16384n, Arr.AR.P2(18n), U14(), P2U(18n, {==}, 262144, {==}), {==}))

def E.q() -> {Nat.is_lt(Nat.add(256n, Nat.double(16384n)), 1n+S.p2(16n)) == True{} : Bool}:
  Nt.lt.le1(Nat.add(256n, Nat.double(16384n)), S.p2(16n), LTU((256 + 32768 : U32), 65536, Nat.add(256n, Nat.double(16384n)), S.p2(16n), HQ(), S2U(16n, {==}, 65536, {==}), {==}))

def E.qp() -> {Nat.is_lt(Nat.add(256n, Nat.double(16384n)), 1n+Arr.AR.P2(16n)) == True{} : Bool}:
  Nt.lt.le1(Nat.add(256n, Nat.double(16384n)), Arr.AR.P2(16n), LTU((256 + 32768 : U32), 65536, Nat.add(256n, Nat.double(16384n)), Arr.AR.P2(16n), HQ(), P2U(16n, {==}, 65536, {==}), {==}))

def E.Pb() -> {Nat.is_lt(256n, 1n+Arr.AR.P2(16n)) == True{} : Bool}:
  Nt.lt.le1(256n, Arr.AR.P2(16n), LTU(256, 65536, 256n, Arr.AR.P2(16n), {==}, P2U(16n, {==}, 65536, {==}), {==}))

def E.m() -> {Nat.double(16384n) == S.p2(15n) : Nat}:
  Equal.trans(Nat, Nat.double(16384n), Arr.AR.P2(15n), S.p2(15n), HM(), Hl.PP(15n))

# Exported
def EV0(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +hN15: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> Lg1.EV<z, I, N, n, d, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n)>:
  +hQ = S2U(15n, {==}, 32768, {==})
  Lg1.EV{hd, h2, hn, hzI, hN15, hNd, hN64, hNU, hK, E.lim(), {==}, {==}, E.Ql(),
    {==}, E.m(), hQ, {==}, {==},
    E.me(),
    E.q(),
    E.qp(),
    E.Pb(), {==},
    9n, Hx.FLT(), St.fixlit(), {==}, 5n, Hx.FDT(), St.fixdst(), {==}, Hb.FTR(), Hb.FT1(S.p2(15n), {==}, St.fixlit(), {==}), Hb.FT2(S.p2(15n), {==}, St.fixdst(), {==})}
