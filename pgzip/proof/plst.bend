# A16's list-level step (PAR-PLAN.md 3): pair.bend decodes after the two
# byte planes P1 = plane1(marks_go(N, 0)), P2 = plane2(marks_go(N, 0)) of
# the N = 32768 markers. A run after the markers is a run after each plane
# (laws 12 and 15: RUNW), its output rmap(Pi, ·) of the marker output, and
# the two planes resolve to rmap(w, ·) of it for any window w of N bytes
# (RES2): a byte has equal planes, a marker different ones (PL), whose
# pidx is its index; a marker past the window is 0 in both planes and in
# w.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ../planes.bend as Pl
import ./lst.bend as Ls
import ./run.bend as Rn
import ./subst.bend as Sb
import ./valid.bend as Va
import ./back.bend as Bk
import ./resolve.bend as Rv
import ./planes.bend as Pn
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Runs after a window
# -------------------

# a run after the markers of a window w of n <= 32768 elements is a run
# after w, to what its output stands for
def RUNW(+w: List<&2, U32>, +n: Nat, +hn: {List.length(&2, U32, w) == n : Nat}, +hb: {Nat.is_le(n, 32768n) == True{} : Bool}, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<X.marks(n), bits, m2, rest>) -> X.Run<w, bits, X.rmap(w, m2), rest>:
  +e = Va.marks.res(w, n, hn, hb)
  %e : X.Run<_, bits, X.rmap(w, m2), rest>
  Sb.run.mk0(w, X.marks(n), bits, m2, rest, r)

# the same for blocks
def BLOCKSW(+w: List<&2, U32>, +n: Nat, +hn: {List.length(&2, U32, w) == n : Nat}, +hb: {Nat.is_le(n, 32768n) == True{} : Bool}, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +k: S.Blocks<X.marks(n), bits, m2, rest>) -> S.Blocks<w, bits, X.rmap(w, m2), rest>:
  +e = Va.marks.res(w, n, hn, hb)
  %e : S.Blocks<_, bits, X.rmap(w, m2), rest>
  Sb.blocks.mk0(w, X.marks(n), bits, m2, rest, k)

# The planes of the markers
# -------------------------

def mk.len(n: Nat, +c: U32) -> {List.length(&2, U32, X.marks_go(n, c)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, X.marks_go(k, (c + 1 : U32))), k, mk.len(k, (c + 1 : U32)))

def p1.len(+xs: List<&2, U32>) -> {List.length(&2, U32, X.plane1(xs)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, X.plane1(t)), List.length(&2, U32, t), p1.len(t))

def p2.len(+xs: List<&2, U32>) -> {List.length(&2, U32, X.plane2(xs)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, X.plane2(t)), List.length(&2, U32, t), p2.len(t))

def p1.at(+xs: List<&2, U32>, +i: Nat, h: {Nat.is_lt(i, List.length(&2, U32, xs)) == True{} : Bool}) -> {S.at(X.plane1(xs), i) == Pl.pl1(S.at(xs, i)) : U32}:
  match xs i:
    case Nil{} i:
      Rn.lt0.no({S.at(X.plane1([]), i) == Pl.pl1(S.at([], i)) : U32}, i, h)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      p1.at(t, p, h)

def p2.at(+xs: List<&2, U32>, +i: Nat, h: {Nat.is_lt(i, List.length(&2, U32, xs)) == True{} : Bool}) -> {S.at(X.plane2(xs), i) == Pl.pl2(S.at(xs, i)) : U32}:
  match xs i:
    case Nil{} i:
      Rn.lt0.no({S.at(X.plane2([]), i) == Pl.pl2(S.at([], i)) : U32}, i, h)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      p2.at(t, p, h)

# element i of the indices from c is c + i
def mk.at(n: Nat, +c: U32, +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(c), n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(S.at(X.marks_go(n, c), i)) == Nat.add(U32.to_nat(c), i) : Nat}:
  match n i:
    case 0n i:
      Rn.lt0.no({U32.to_nat(S.at(X.marks_go(0n, c), i)) == Nat.add(U32.to_nat(c), i) : Nat}, i, h)
    case 1n+(+k) 0n:
      Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), Arr.C4.Nat.add_zero(U32.to_nat(c)))
    case 1n+(+k) 1n+(+p):
      +tc = U32.to_nat(c)
      +ea = Ls.add.succ(tc, k)
      +hb0 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(tc, k), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(tc, 1n+k), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), 1n+Nat.add(tc, k), Nat.add(tc, 1n+k), Equal.sym(Nat, Nat.add(tc, 1n+k), 1n+Nat.add(tc, k), ea)), hb)
      +hU = Nt.lelt(1n+tc, 1n+Nat.add(tc, k), Arr.C4.Nat.up(32n, 1n), Nt.le.addr(tc, k), hb0)
      +ec = Nt.succ.gen(c, tc, {==}, hU)
      +hb1 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((c + 1 : U32)), k), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+Nat.add(tc, k), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((c + 1 : U32)), k), 1n+Nat.add(tc, k), Equal.trans(Nat, Nat.add(U32.to_nat((c + 1 : U32)), k), Nat.add(1n+tc, k), 1n+Nat.add(tc, k), Equal.cong(Nat, Nat, z => Nat.add(z, k), U32.to_nat((c + 1 : U32)), 1n+tc, ec), {==})), hb0)
      +ih = mk.at(k, (c + 1 : U32), p, h, hb1)
      Equal.trans(Nat, U32.to_nat(S.at(X.marks_go(k, (c + 1 : U32)), p)), Nat.add(1n+tc, p), Nat.add(tc, 1n+p),
        Equal.trans(Nat, U32.to_nat(S.at(X.marks_go(k, (c + 1 : U32)), p)), Nat.add(U32.to_nat((c + 1 : U32)), p), Nat.add(1n+tc, p), ih, Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat((c + 1 : U32)), 1n+tc, ec)),
        Equal.sym(Nat, Nat.add(tc, 1n+p), 1n+Nat.add(tc, p), Ls.add.succ(tc, p)))

# 128 * 256 = 32768, one product step at a time (the checker adds literals
# natively, but unfolds Nat.mul(128n, 256n) as a unary Nat)
def mstep(+n: Nat, +m: Nat, +hm: {1n+n == m : Nat}, +v: Nat, +w: Nat, +hw: {Nat.add(256n, v) == w : Nat}, +e: {Nat.mul(n, 256n) == v : Nat}) -> {Nat.mul(m, 256n) == w : Nat}:
  %hm : {Nat.mul(_, 256n) == w : Nat}
  %hw : {Nat.mul(1n+n, 256n) == _ : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(256n, z), Nat.mul(n, 256n), v, e)

def M128() -> {Nat.mul(128n, 256n) == 32768n : Nat}:
  +e0 = mstep(0n, 1n, {==}, 0n, 256n, {==}, {==})
  +e1 = mstep(1n, 2n, {==}, 256n, 512n, {==}, e0)
  +e2 = mstep(2n, 3n, {==}, 512n, 768n, {==}, e1)
  +e3 = mstep(3n, 4n, {==}, 768n, 1024n, {==}, e2)
  +e4 = mstep(4n, 5n, {==}, 1024n, 1280n, {==}, e3)
  +e5 = mstep(5n, 6n, {==}, 1280n, 1536n, {==}, e4)
  +e6 = mstep(6n, 7n, {==}, 1536n, 1792n, {==}, e5)
  +e7 = mstep(7n, 8n, {==}, 1792n, 2048n, {==}, e6)
  +e8 = mstep(8n, 9n, {==}, 2048n, 2304n, {==}, e7)
  +e9 = mstep(9n, 10n, {==}, 2304n, 2560n, {==}, e8)
  +e10 = mstep(10n, 11n, {==}, 2560n, 2816n, {==}, e9)
  +e11 = mstep(11n, 12n, {==}, 2816n, 3072n, {==}, e10)
  +e12 = mstep(12n, 13n, {==}, 3072n, 3328n, {==}, e11)
  +e13 = mstep(13n, 14n, {==}, 3328n, 3584n, {==}, e12)
  +e14 = mstep(14n, 15n, {==}, 3584n, 3840n, {==}, e13)
  +e15 = mstep(15n, 16n, {==}, 3840n, 4096n, {==}, e14)
  +e16 = mstep(16n, 17n, {==}, 4096n, 4352n, {==}, e15)
  +e17 = mstep(17n, 18n, {==}, 4352n, 4608n, {==}, e16)
  +e18 = mstep(18n, 19n, {==}, 4608n, 4864n, {==}, e17)
  +e19 = mstep(19n, 20n, {==}, 4864n, 5120n, {==}, e18)
  +e20 = mstep(20n, 21n, {==}, 5120n, 5376n, {==}, e19)
  +e21 = mstep(21n, 22n, {==}, 5376n, 5632n, {==}, e20)
  +e22 = mstep(22n, 23n, {==}, 5632n, 5888n, {==}, e21)
  +e23 = mstep(23n, 24n, {==}, 5888n, 6144n, {==}, e22)
  +e24 = mstep(24n, 25n, {==}, 6144n, 6400n, {==}, e23)
  +e25 = mstep(25n, 26n, {==}, 6400n, 6656n, {==}, e24)
  +e26 = mstep(26n, 27n, {==}, 6656n, 6912n, {==}, e25)
  +e27 = mstep(27n, 28n, {==}, 6912n, 7168n, {==}, e26)
  +e28 = mstep(28n, 29n, {==}, 7168n, 7424n, {==}, e27)
  +e29 = mstep(29n, 30n, {==}, 7424n, 7680n, {==}, e28)
  +e30 = mstep(30n, 31n, {==}, 7680n, 7936n, {==}, e29)
  +e31 = mstep(31n, 32n, {==}, 7936n, 8192n, {==}, e30)
  +e32 = mstep(32n, 33n, {==}, 8192n, 8448n, {==}, e31)
  +e33 = mstep(33n, 34n, {==}, 8448n, 8704n, {==}, e32)
  +e34 = mstep(34n, 35n, {==}, 8704n, 8960n, {==}, e33)
  +e35 = mstep(35n, 36n, {==}, 8960n, 9216n, {==}, e34)
  +e36 = mstep(36n, 37n, {==}, 9216n, 9472n, {==}, e35)
  +e37 = mstep(37n, 38n, {==}, 9472n, 9728n, {==}, e36)
  +e38 = mstep(38n, 39n, {==}, 9728n, 9984n, {==}, e37)
  +e39 = mstep(39n, 40n, {==}, 9984n, 10240n, {==}, e38)
  +e40 = mstep(40n, 41n, {==}, 10240n, 10496n, {==}, e39)
  +e41 = mstep(41n, 42n, {==}, 10496n, 10752n, {==}, e40)
  +e42 = mstep(42n, 43n, {==}, 10752n, 11008n, {==}, e41)
  +e43 = mstep(43n, 44n, {==}, 11008n, 11264n, {==}, e42)
  +e44 = mstep(44n, 45n, {==}, 11264n, 11520n, {==}, e43)
  +e45 = mstep(45n, 46n, {==}, 11520n, 11776n, {==}, e44)
  +e46 = mstep(46n, 47n, {==}, 11776n, 12032n, {==}, e45)
  +e47 = mstep(47n, 48n, {==}, 12032n, 12288n, {==}, e46)
  +e48 = mstep(48n, 49n, {==}, 12288n, 12544n, {==}, e47)
  +e49 = mstep(49n, 50n, {==}, 12544n, 12800n, {==}, e48)
  +e50 = mstep(50n, 51n, {==}, 12800n, 13056n, {==}, e49)
  +e51 = mstep(51n, 52n, {==}, 13056n, 13312n, {==}, e50)
  +e52 = mstep(52n, 53n, {==}, 13312n, 13568n, {==}, e51)
  +e53 = mstep(53n, 54n, {==}, 13568n, 13824n, {==}, e52)
  +e54 = mstep(54n, 55n, {==}, 13824n, 14080n, {==}, e53)
  +e55 = mstep(55n, 56n, {==}, 14080n, 14336n, {==}, e54)
  +e56 = mstep(56n, 57n, {==}, 14336n, 14592n, {==}, e55)
  +e57 = mstep(57n, 58n, {==}, 14592n, 14848n, {==}, e56)
  +e58 = mstep(58n, 59n, {==}, 14848n, 15104n, {==}, e57)
  +e59 = mstep(59n, 60n, {==}, 15104n, 15360n, {==}, e58)
  +e60 = mstep(60n, 61n, {==}, 15360n, 15616n, {==}, e59)
  +e61 = mstep(61n, 62n, {==}, 15616n, 15872n, {==}, e60)
  +e62 = mstep(62n, 63n, {==}, 15872n, 16128n, {==}, e61)
  +e63 = mstep(63n, 64n, {==}, 16128n, 16384n, {==}, e62)
  +e64 = mstep(64n, 65n, {==}, 16384n, 16640n, {==}, e63)
  +e65 = mstep(65n, 66n, {==}, 16640n, 16896n, {==}, e64)
  +e66 = mstep(66n, 67n, {==}, 16896n, 17152n, {==}, e65)
  +e67 = mstep(67n, 68n, {==}, 17152n, 17408n, {==}, e66)
  +e68 = mstep(68n, 69n, {==}, 17408n, 17664n, {==}, e67)
  +e69 = mstep(69n, 70n, {==}, 17664n, 17920n, {==}, e68)
  +e70 = mstep(70n, 71n, {==}, 17920n, 18176n, {==}, e69)
  +e71 = mstep(71n, 72n, {==}, 18176n, 18432n, {==}, e70)
  +e72 = mstep(72n, 73n, {==}, 18432n, 18688n, {==}, e71)
  +e73 = mstep(73n, 74n, {==}, 18688n, 18944n, {==}, e72)
  +e74 = mstep(74n, 75n, {==}, 18944n, 19200n, {==}, e73)
  +e75 = mstep(75n, 76n, {==}, 19200n, 19456n, {==}, e74)
  +e76 = mstep(76n, 77n, {==}, 19456n, 19712n, {==}, e75)
  +e77 = mstep(77n, 78n, {==}, 19712n, 19968n, {==}, e76)
  +e78 = mstep(78n, 79n, {==}, 19968n, 20224n, {==}, e77)
  +e79 = mstep(79n, 80n, {==}, 20224n, 20480n, {==}, e78)
  +e80 = mstep(80n, 81n, {==}, 20480n, 20736n, {==}, e79)
  +e81 = mstep(81n, 82n, {==}, 20736n, 20992n, {==}, e80)
  +e82 = mstep(82n, 83n, {==}, 20992n, 21248n, {==}, e81)
  +e83 = mstep(83n, 84n, {==}, 21248n, 21504n, {==}, e82)
  +e84 = mstep(84n, 85n, {==}, 21504n, 21760n, {==}, e83)
  +e85 = mstep(85n, 86n, {==}, 21760n, 22016n, {==}, e84)
  +e86 = mstep(86n, 87n, {==}, 22016n, 22272n, {==}, e85)
  +e87 = mstep(87n, 88n, {==}, 22272n, 22528n, {==}, e86)
  +e88 = mstep(88n, 89n, {==}, 22528n, 22784n, {==}, e87)
  +e89 = mstep(89n, 90n, {==}, 22784n, 23040n, {==}, e88)
  +e90 = mstep(90n, 91n, {==}, 23040n, 23296n, {==}, e89)
  +e91 = mstep(91n, 92n, {==}, 23296n, 23552n, {==}, e90)
  +e92 = mstep(92n, 93n, {==}, 23552n, 23808n, {==}, e91)
  +e93 = mstep(93n, 94n, {==}, 23808n, 24064n, {==}, e92)
  +e94 = mstep(94n, 95n, {==}, 24064n, 24320n, {==}, e93)
  +e95 = mstep(95n, 96n, {==}, 24320n, 24576n, {==}, e94)
  +e96 = mstep(96n, 97n, {==}, 24576n, 24832n, {==}, e95)
  +e97 = mstep(97n, 98n, {==}, 24832n, 25088n, {==}, e96)
  +e98 = mstep(98n, 99n, {==}, 25088n, 25344n, {==}, e97)
  +e99 = mstep(99n, 100n, {==}, 25344n, 25600n, {==}, e98)
  +e100 = mstep(100n, 101n, {==}, 25600n, 25856n, {==}, e99)
  +e101 = mstep(101n, 102n, {==}, 25856n, 26112n, {==}, e100)
  +e102 = mstep(102n, 103n, {==}, 26112n, 26368n, {==}, e101)
  +e103 = mstep(103n, 104n, {==}, 26368n, 26624n, {==}, e102)
  +e104 = mstep(104n, 105n, {==}, 26624n, 26880n, {==}, e103)
  +e105 = mstep(105n, 106n, {==}, 26880n, 27136n, {==}, e104)
  +e106 = mstep(106n, 107n, {==}, 27136n, 27392n, {==}, e105)
  +e107 = mstep(107n, 108n, {==}, 27392n, 27648n, {==}, e106)
  +e108 = mstep(108n, 109n, {==}, 27648n, 27904n, {==}, e107)
  +e109 = mstep(109n, 110n, {==}, 27904n, 28160n, {==}, e108)
  +e110 = mstep(110n, 111n, {==}, 28160n, 28416n, {==}, e109)
  +e111 = mstep(111n, 112n, {==}, 28416n, 28672n, {==}, e110)
  +e112 = mstep(112n, 113n, {==}, 28672n, 28928n, {==}, e111)
  +e113 = mstep(113n, 114n, {==}, 28928n, 29184n, {==}, e112)
  +e114 = mstep(114n, 115n, {==}, 29184n, 29440n, {==}, e113)
  +e115 = mstep(115n, 116n, {==}, 29440n, 29696n, {==}, e114)
  +e116 = mstep(116n, 117n, {==}, 29696n, 29952n, {==}, e115)
  +e117 = mstep(117n, 118n, {==}, 29952n, 30208n, {==}, e116)
  +e118 = mstep(118n, 119n, {==}, 30208n, 30464n, {==}, e117)
  +e119 = mstep(119n, 120n, {==}, 30464n, 30720n, {==}, e118)
  +e120 = mstep(120n, 121n, {==}, 30720n, 30976n, {==}, e119)
  +e121 = mstep(121n, 122n, {==}, 30976n, 31232n, {==}, e120)
  +e122 = mstep(122n, 123n, {==}, 31232n, 31488n, {==}, e121)
  +e123 = mstep(123n, 124n, {==}, 31488n, 31744n, {==}, e122)
  +e124 = mstep(124n, 125n, {==}, 31744n, 32000n, {==}, e123)
  +e125 = mstep(125n, 126n, {==}, 32000n, 32256n, {==}, e124)
  +e126 = mstep(126n, 127n, {==}, 32256n, 32512n, {==}, e125)
  +e127 = mstep(127n, 128n, {==}, 32512n, 32768n, {==}, e126)
  e127

# Resolving two planes
# --------------------

def res2.byte(+w: List<&2, U32>, +x: U32) -> {X.res2(w, x, x) == x : U32}:
  +e = Equal.sym(Bool, U32.is_eq(x, x), True{}, Nt.ueqr(x))
  %e : {X.res2.if(w, x, x, _) == x : U32}
  {==}

def res2.pair(+w: List<&2, U32>, +ku: U32, pl: {U32.is_eq(Pl.pl1(ku), Pl.pl2(ku)) == False{} : Bool} & {Pl.pidx(Pl.pl1(ku), Pl.pl2(ku)) == ku : U32}) -> {X.res2(w, Pl.pl1(ku), Pl.pl2(ku)) == S.at(w, U32.to_nat(ku)) : U32}:
  match pl:
    case (+ne, +ei):
      +e = Equal.sym(Bool, U32.is_eq(Pl.pl1(ku), Pl.pl2(ku)), False{}, ne)
      %e : {X.res2.if(w, Pl.pl1(ku), Pl.pl2(ku), _) == S.at(w, U32.to_nat(ku)) : U32}
      Equal.cong(U32, U32, z => S.at(w, U32.to_nat(z)), Pl.pidx(Pl.pl1(ku), Pl.pl2(ku)), ku, ei)

# different planes of index ku resolve to byte ku of w
def res2.mark(+w: List<&2, U32>, +ku: U32, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hK: {Nat.is_lt(U32.to_nat(ku), N) == True{} : Bool}) -> {X.res2(w, Pl.pl1(ku), Pl.pl2(ku)) == S.at(w, U32.to_nat(ku)) : U32}:
  res2.pair(w, ku, Pn.PL(ku, N, hN, hK))

# a marker x (not a byte) of index k = x - 256 below N
def res2.in(+w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +x: U32, +hx: {U32.is_lt(x, 256) == False{} : Bool}, +hk: {Nat.is_lt(Nat.sub(U32.to_nat(x), 256n), N) == True{} : Bool})
    -> {X.res2(w, X.res(X.plane1(X.marks_go(N, 0)), x), X.res(X.plane2(X.marks_go(N, 0)), x)) == X.res(w, x) : U32}:
  +M = X.marks_go(N, 0)
  +k = Nat.sub(U32.to_nat(x), 256n)
  +ku = S.at(M, k)
  +hl = Equal.trans(Bool, Nat.is_lt(k, List.length(&2, U32, M)), Nat.is_lt(k, N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(k, z), List.length(&2, U32, M), N, mk.len(N, 0)), hk)
  +hup = Equal.trans(Bool, Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.mul(128n, 256n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), N, Nat.mul(128n, 256n), Equal.sym(Nat, Nat.mul(128n, 256n), N, hN)), Equal.trans(Bool, Nat.is_lt(Nat.mul(128n, 256n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(32768n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.mul(128n, 256n), 32768n, M128()), {==}))
  +hup0 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(0), N), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(0), N), N, {==}), hup)
  +eku0 = mk.at(N, 0, k, hk, hup0)
  +eku = Equal.trans(Nat, U32.to_nat(ku), Nat.add(U32.to_nat(0), k), k, eku0, {==})
  +hK = Equal.trans(Bool, Nat.is_lt(U32.to_nat(ku), N), Nat.is_lt(k, N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), U32.to_nat(ku), k, eku), hk)
  +e1 = Equal.sym(Bool, U32.is_lt(x, 256), False{}, hx)
  %e1 : {X.res2(w, X.res.if(X.plane1(M), x, _), X.res.if(X.plane2(M), x, _)) == X.res.if(w, x, _) : U32}
  +a1 = p1.at(M, k, hl)
  +a2 = p2.at(M, k, hl)
  Equal.trans(U32, X.res2(w, S.at(X.plane1(M), k), S.at(X.plane2(M), k)), X.res2(w, Pl.pl1(ku), Pl.pl2(ku)), S.at(w, k),
    Equal.trans(U32, X.res2(w, S.at(X.plane1(M), k), S.at(X.plane2(M), k)), X.res2(w, Pl.pl1(ku), S.at(X.plane2(M), k)), X.res2(w, Pl.pl1(ku), Pl.pl2(ku)),
      Equal.cong(U32, U32, z => X.res2(w, z, S.at(X.plane2(M), k)), S.at(X.plane1(M), k), Pl.pl1(ku), a1),
      Equal.cong(U32, U32, z => X.res2(w, Pl.pl1(ku), z), S.at(X.plane2(M), k), Pl.pl2(ku), a2)),
    Equal.trans(U32, X.res2(w, Pl.pl1(ku), Pl.pl2(ku)), S.at(w, U32.to_nat(ku)), S.at(w, k), res2.mark(w, ku, N, hN, hK), Equal.cong(Nat, U32, z => S.at(w, z), U32.to_nat(ku), k, eku)))

# a marker past the N planes and past w: 0 everywhere
def res2.out(+w: List<&2, U32>, +N: Nat, +hw: {List.length(&2, U32, w) == N : Nat}, +x: U32, +hx: {U32.is_lt(x, 256) == False{} : Bool}, +hk: {Nat.is_le(N, Nat.sub(U32.to_nat(x), 256n)) == True{} : Bool})
    -> {X.res2(w, X.res(X.plane1(X.marks_go(N, 0)), x), X.res(X.plane2(X.marks_go(N, 0)), x)) == X.res(w, x) : U32}:
  +M = X.marks_go(N, 0)
  +k = Nat.sub(U32.to_nat(x), 256n)
  +e1 = Equal.sym(Bool, U32.is_lt(x, 256), False{}, hx)
  %e1 : {X.res2(w, X.res.if(X.plane1(M), x, _), X.res.if(X.plane2(M), x, _)) == X.res.if(w, x, _) : U32}
  +eM = mk.len(N, 0)
  +h1 = Equal.trans(Bool, Nat.is_le(List.length(&2, U32, X.plane1(M)), k), Nat.is_le(N, k), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, k), List.length(&2, U32, X.plane1(M)), N, Equal.trans(Nat, List.length(&2, U32, X.plane1(M)), List.length(&2, U32, M), N, p1.len(M), eM)), hk)
  +h2 = Equal.trans(Bool, Nat.is_le(List.length(&2, U32, X.plane2(M)), k), Nat.is_le(N, k), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, k), List.length(&2, U32, X.plane2(M)), N, Equal.trans(Nat, List.length(&2, U32, X.plane2(M)), List.length(&2, U32, M), N, p2.len(M), eM)), hk)
  +hw2 = Equal.trans(Bool, Nat.is_le(List.length(&2, U32, w), k), Nat.is_le(N, k), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, k), List.length(&2, U32, w), N, hw), hk)
  +z1 = Equal.sym(U32, S.at(X.plane1(M), k), 0, Rv.at.past(X.plane1(M), k, h1))
  +z2 = Equal.sym(U32, S.at(X.plane2(M), k), 0, Rv.at.past(X.plane2(M), k, h2))
  +z3 = Equal.sym(U32, S.at(w, k), 0, Rv.at.past(w, k, hw2))
  %z1 : {X.res2(w, _, S.at(X.plane2(M), k)) == S.at(w, k) : U32}
  %z2 : {X.res2(w, 0, _) == S.at(w, k) : U32}
  %z3 : {X.res2(w, 0, 0) == _ : U32}
  {==}

def res2.mk(+w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hw: {List.length(&2, U32, w) == N : Nat}, +x: U32, d: Bool, +hd: {Nat.is_le(N, Nat.sub(U32.to_nat(x), 256n)) == d : Bool}, +hx: {U32.is_lt(x, 256) == False{} : Bool})
    -> {X.res2(w, X.res(X.plane1(X.marks_go(N, 0)), x), X.res(X.plane2(X.marks_go(N, 0)), x)) == X.res(w, x) : U32}:
  match d:
    case True{}:
      res2.out(w, N, hw, x, hx, hd)
    case False{}:
      res2.in(w, N, hN, x, hx, Bk.le.false(N, Nat.sub(U32.to_nat(x), 256n), hd))

def res2.el(+w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hw: {List.length(&2, U32, w) == N : Nat}, +x: U32, c: Bool, +hc: {U32.is_lt(x, 256) == c : Bool})
    -> {X.res2(w, X.res(X.plane1(X.marks_go(N, 0)), x), X.res(X.plane2(X.marks_go(N, 0)), x)) == X.res(w, x) : U32}:
  match c:
    case True{}:
      +M = X.marks_go(N, 0)
      +e1 = Equal.sym(U32, X.res(X.plane1(M), x), x, Sb.res.byte(X.plane1(M), x, hc))
      +e2 = Equal.sym(U32, X.res(X.plane2(M), x), x, Sb.res.byte(X.plane2(M), x, hc))
      +e3 = Equal.sym(U32, X.res(w, x), x, Sb.res.byte(w, x, hc))
      %e1 : {X.res2(w, _, X.res(X.plane2(M), x)) == X.res(w, x) : U32}
      %e2 : {X.res2(w, x, _) == X.res(w, x) : U32}
      %e3 : {X.res2(w, x, x) == _ : U32}
      res2.byte(w, x)
    case False{}:
      res2.mk(w, N, hN, hw, x, Nat.is_le(N, Nat.sub(U32.to_nat(x), 256n)), {==}, hc)

# Exported: the planes of a marker output resolve, through any window w of
# N = 32768 bytes (N a parameter: give 32768n and {==}), to what it stands
# for
def RES2(+w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hw: {List.length(&2, U32, w) == N : Nat}, +ys: List<&2, U32>)
    -> {X.rmap2(w, X.rmap(X.plane1(X.marks_go(N, 0)), ys), X.rmap(X.plane2(X.marks_go(N, 0)), ys)) == X.rmap(w, ys) : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      +M = X.marks_go(N, 0)
      Equal.trans(List<&2, U32>, Con{X.res2(w, X.res(X.plane1(M), y), X.res(X.plane2(M), y)), X.rmap2(w, X.rmap(X.plane1(M), t), X.rmap(X.plane2(M), t))}, Con{X.res(w, y), X.rmap2(w, X.rmap(X.plane1(M), t), X.rmap(X.plane2(M), t))}, Con{X.res(w, y), X.rmap(w, t)},
        Equal.cong(U32, List<&2, U32>, z => Con{z, X.rmap2(w, X.rmap(X.plane1(M), t), X.rmap(X.plane2(M), t))}, X.res2(w, X.res(X.plane1(M), y), X.res(X.plane2(M), y)), X.res(w, y), res2.el(w, N, hN, hw, y, U32.is_lt(y, 256), {==})),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{X.res(w, y), z}, X.rmap2(w, X.rmap(X.plane1(M), t), X.rmap(X.plane2(M), t)), X.rmap(w, t), RES2(w, N, hN, hw, t)))

# the planes have N elements, N <= 32768
def PLEN1(+N: Nat) -> {List.length(&2, U32, X.plane1(X.marks_go(N, 0))) == N : Nat}:
  Equal.trans(Nat, List.length(&2, U32, X.plane1(X.marks_go(N, 0))), List.length(&2, U32, X.marks_go(N, 0)), N, p1.len(X.marks_go(N, 0)), mk.len(N, 0))

def PLEN2(+N: Nat) -> {List.length(&2, U32, X.plane2(X.marks_go(N, 0))) == N : Nat}:
  Equal.trans(Nat, List.length(&2, U32, X.plane2(X.marks_go(N, 0))), List.length(&2, U32, X.marks_go(N, 0)), N, p2.len(X.marks_go(N, 0)), mk.len(N, 0))

def NLE(+N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}) -> {Nat.is_le(N, 32768n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(N, 32768n), Nat.is_le(Nat.mul(128n, 256n), 32768n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 32768n), N, Nat.mul(128n, 256n), Equal.sym(Nat, Nat.mul(128n, 256n), N, hN)), Equal.trans(Bool, Nat.is_le(Nat.mul(128n, 256n), 32768n), Nat.is_le(32768n, 32768n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 32768n), Nat.mul(128n, 256n), 32768n, M128()), {==}))

# Exported (A16): a run after the N markers is a run after each plane, and
# the planes it writes resolve through w to what the marker output stands
# for
def PLANES(+w: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hw: {List.length(&2, U32, w) == N : Nat}, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<X.marks(N), bits, m2, rest>)
    -> X.Run<X.plane1(X.marks_go(N, 0)), bits, X.rmap(X.plane1(X.marks_go(N, 0)), m2), rest> & X.Run<X.plane2(X.marks_go(N, 0)), bits, X.rmap(X.plane2(X.marks_go(N, 0)), m2), rest> & {X.rmap2(w, X.rmap(X.plane1(X.marks_go(N, 0)), m2), X.rmap(X.plane2(X.marks_go(N, 0)), m2)) == X.rmap(w, m2) : List<&2, U32>}:
  +hb = NLE(N, hN)
  (RUNW(X.plane1(X.marks_go(N, 0)), N, PLEN1(N), hb, bits, m2, rest, r), RUNW(X.plane2(X.marks_go(N, 0)), N, PLEN2(N), hb, bits, m2, rest, r), RES2(w, N, hN, hw, m2))
