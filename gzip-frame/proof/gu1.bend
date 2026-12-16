# A gzip member's header is unambiguous (soundness plan S0, xsd 3): two
# headers SPEC.bend accepts that begin one byte string (each followed by
# its own rest) have the same fields, so they are one header and the rests
# agree: ID1 ID2 CM FLG, then MTIME (4 bytes), XFL, OS, FEXTRA's field (as
# long as its XLEN says), FNAME's and FCOMMENT's zero-terminated strings.
# FHCRC's two bytes are there or not as FLG says.
import Base
import ../SPEC.bend as G
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/su1.bend as U
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def L(+xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def ap(+a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

def PT(+a: List<&2, U32>, +b: List<&2, U32>, +y1: List<&2, U32>, +y2: List<&2, U32>) -> Data:
  Sigma<&2, &2, {a == b : List<&2, U32>}, _ => {y1 == y2 : List<&2, U32>}>

def emp(+xs: List<&2, U32>, +h: {List.is_empty(&2, U32, xs) == True{} : Bool}) -> {xs == [] : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.C1.Bool.clash.ft({Con{x, t} == [] : List<&2, U32>}, h)

def neq.t(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, h)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, p, q, neq.t(p, q, h))

def sub0(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

# both empty, or of one length: cancel
def cancel.l(+a: List<&2, U32>, +b: List<&2, U32>, +y1: List<&2, U32>, +y2: List<&2, U32>, +hl: {L(a) == L(b) : Nat}, +e: {ap(a, y1) == ap(b, y2) : List<&2, U32>}) -> PT(a, b, y1, y2):
  U.cancel(U32, a, y1, b, y2, hl, e)

def nil.l(+a: List<&2, U32>, +b: List<&2, U32>, +ha: {a == [] : List<&2, U32>}, +hb: {b == [] : List<&2, U32>}) -> {L(a) == L(b) : Nat}:
  Equal.trans(Nat, L(a), 0n, L(b), Equal.cong(List<&2, U32>, Nat, z => L(z), a, [], ha), Equal.sym(Nat, L(b), 0n, Equal.cong(List<&2, U32>, Nat, z => L(z), b, [], hb)))

def bt(-F: U32 -> Bool, +a: U32, +b: U32, +ef: {a == b : U32}, +h: {F(b) == True{} : Bool}) -> {F(a) == True{} : Bool}:
  Equal.trans(Bool, F(a), F(b), True{}, Equal.cong(U32, Bool, F, a, b, ef), h)

# FEXTRA
# ------

def h0(+xs: List<&2, U32>) -> U32:
  U.hd(U32, 0, xs)

def h1(+xs: List<&2, U32>) -> U32:
  U.hd(U32, 0, U.tl(U32, xs))

def xlen(+xs: List<&2, U32>) -> Nat:
  U32.to_nat((h0(xs) + 256 * h1(xs) : U32))

def go.len(+ex: List<&2, U32>, +h: {G.extra_ok.go(ex) == True{} : Bool}) -> {L(ex) == 2n+xlen(ex) : Nat}:
  match ex:
    case Nil{}:
      Arr.C1.Bool.clash.ft({0n == 2n+xlen([]) : Nat}, h)
    case Con{+a, +r}:
      match r:
        case Nil{}:
          Arr.C1.Bool.clash.ft({1n == 2n+xlen([a]) : Nat}, h)
        case Con{+b, +d}:
          Equal.cong(Nat, Nat, z => 2n+z, L(d), U32.to_nat((a + 256 * b : U32)), neq.t(L(d), U32.to_nat((a + 256 * b : U32)), h))

def go.x(+ex: List<&2, U32>, +y: List<&2, U32>, +h: {G.extra_ok.go(ex) == True{} : Bool}) -> {xlen(ap(ex, y)) == xlen(ex) : Nat}:
  match ex:
    case Nil{}:
      Arr.C1.Bool.clash.ft({xlen(y) == xlen([]) : Nat}, h)
    case Con{+a, +r}:
      match r:
        case Nil{}:
          Arr.C1.Bool.clash.ft({xlen(Con{a, y}) == xlen([a]) : Nat}, h)
        case Con{+b, +d}:
          {==}

def go.u(+ex1: List<&2, U32>, +ex2: List<&2, U32>, +g1: {G.extra_ok.go(ex1) == True{} : Bool}, +g2: {G.extra_ok.go(ex2) == True{} : Bool}, +y1: List<&2, U32>, +y2: List<&2, U32>, +e: {ap(ex1, y1) == ap(ex2, y2) : List<&2, U32>}) -> {L(ex1) == L(ex2) : Nat}:
  +x = Equal.trans(Nat, xlen(ex1), xlen(ap(ex1, y1)), xlen(ex2), Equal.sym(Nat, xlen(ap(ex1, y1)), xlen(ex1), go.x(ex1, y1, g1)),
    Equal.trans(Nat, xlen(ap(ex1, y1)), xlen(ap(ex2, y2)), xlen(ex2), Equal.cong(List<&2, U32>, Nat, z => xlen(z), ap(ex1, y1), ap(ex2, y2), e), go.x(ex2, y2, g2)))
  Equal.trans(Nat, L(ex1), 2n+xlen(ex1), L(ex2), go.len(ex1, g1), Equal.trans(Nat, 2n+xlen(ex1), 2n+xlen(ex2), L(ex2), Equal.cong(Nat, Nat, z => 2n+z, xlen(ex1), xlen(ex2), x), Equal.sym(Nat, L(ex2), 2n+xlen(ex2), go.len(ex2, g2))))

def ex.if.u(set: Bool, +ex1: List<&2, U32>, +ex2: List<&2, U32>, +g1: {G.extra_ok.if(ex1, set) == True{} : Bool}, +g2: {G.extra_ok.if(ex2, set) == True{} : Bool}, +y1: List<&2, U32>, +y2: List<&2, U32>, +e: {ap(ex1, y1) == ap(ex2, y2) : List<&2, U32>}) -> PT(ex1, ex2, y1, y2):
  match set:
    case False{}:
      cancel.l(ex1, ex2, y1, y2, nil.l(ex1, ex2, emp(ex1, g1), emp(ex2, g2)), e)
    case True{}:
      cancel.l(ex1, ex2, y1, y2, go.u(ex1, ex2, g1, g2, y1, y2, e), e)

# FNAME, FCOMMENT
# ---------------

def zgo.nil(-T: Type, +h: {G.zstr_ok.go([]) == True{} : Bool}) -> T:
  Arr.C1.Bool.clash.ft(T, h)

def zgo.one(+a: U32, +h: {G.zstr_ok.go([a]) == True{} : Bool}) -> {U32.is_eq(a, 0) == True{} : Bool}:
  Arr.BP.and.l(U32.is_eq(a, 0), True{}, Arr.BP.and.l(Bool.and(U32.is_eq(a, 0), True{}), True{}, h))

def BE(+c: U32, +t: List<&2, U32>, +k: Nat) -> Bool:
  G.bytes_eq(List.drop(&2, U32, Con{c, t}, k), [0])

def AN(+c: U32, +t: List<&2, U32>, +k: Nat) -> Bool:
  G.all_nonzero(List.take(&2, U32, Con{c, t}, k))

def zgo.cons(+a: U32, +c: U32, +t: List<&2, U32>, +h: {G.zstr_ok.go(Con{a, Con{c, t}}) == True{} : Bool}) -> Sigma<&2, &2, {G.zstr_ok.go(Con{c, t}) == True{} : Bool}, _ => {U32.is_ne(a, 0) == True{} : Bool}>:
  +n = L(t)
  +hb = Arr.BP.and.l(BE(c, t, n), Bool.and(U32.is_ne(a, 0), AN(c, t, n)), h)
  +hr = Arr.BP.and.r(BE(c, t, n), Bool.and(U32.is_ne(a, 0), AN(c, t, n)), h)
  +ha = Arr.BP.and.l(U32.is_ne(a, 0), AN(c, t, n), hr)
  +hn = Arr.BP.and.r(U32.is_ne(a, 0), AN(c, t, n), hr)
  +g = Arr.BP.and.mk(BE(c, t, n), AN(c, t, n), hb, hn)
  +es = Equal.cong(Nat, Bool, k => Bool.and(BE(c, t, k), AN(c, t, k)), Nat.sub(n, 0n), n, sub0(n))
  (Equal.trans(Bool, G.zstr_ok.go(Con{c, t}), Bool.and(BE(c, t, n), AN(c, t, n)), True{}, es, g), ha)

def ne.eq(-T: Type, +a: U32, +b: U32, +e: {a == b : U32}, +h1: {U32.is_eq(a, 0) == True{} : Bool}, +h2: {U32.is_ne(b, 0) == True{} : Bool}) -> T:
  +x = Equal.trans(Bool, U32.is_eq(b, 0), U32.is_eq(a, 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), b, a, Equal.sym(U32, a, b, e)), h1)
  Arr.C1.Bool.clash.ft(T, Equal.trans(Bool, False{}, Bool.not(U32.is_eq(b, 0)), True{}, Equal.cong(Bool, Bool, z => Bool.not(z), True{}, U32.is_eq(b, 0), Equal.sym(Bool, U32.is_eq(b, 0), True{}, x)), h2))

def zgo.u(+s1: List<&2, U32>, +s2: List<&2, U32>, +g1: {G.zstr_ok.go(s1) == True{} : Bool}, +g2: {G.zstr_ok.go(s2) == True{} : Bool}, +y1: List<&2, U32>, +y2: List<&2, U32>, +e: {ap(s1, y1) == ap(s2, y2) : List<&2, U32>}) -> {L(s1) == L(s2) : Nat}:
  match s1:
    case Nil{}:
      zgo.nil({0n == L(s2) : Nat}, g1)
    case Con{+a, +t1}:
      match t1:
        case Nil{}:
          match s2:
            case Nil{}:
              zgo.nil({1n == 0n : Nat}, g2)
            case Con{+b, +t2}:
              match t2:
                case Nil{}:
                  {==}
                case Con{+c, +u}:
                  ne.eq({1n == L(Con{b, Con{c, u}}) : Nat}, a, b, U.con.hd(U32, a, b, y1, ap(Con{c, u}, y2), e), zgo.one(a, g1), U.snd({G.zstr_ok.go(Con{c, u}) == True{} : Bool}, {U32.is_ne(b, 0) == True{} : Bool}, zgo.cons(b, c, u, g2)))
        case Con{+c, +u}:
          match s2:
            case Nil{}:
              zgo.nil({L(Con{a, Con{c, u}}) == 0n : Nat}, g2)
            case Con{+b, +t2}:
              match t2:
                case Nil{}:
                  ne.eq({L(Con{a, Con{c, u}}) == 1n : Nat}, b, a, Equal.sym(U32, a, b, U.con.hd(U32, a, b, ap(Con{c, u}, y1), y2, e)), zgo.one(b, g2), U.snd({G.zstr_ok.go(Con{c, u}) == True{} : Bool}, {U32.is_ne(a, 0) == True{} : Bool}, zgo.cons(a, c, u, g1)))
                case Con{+d, +w}:
                  +k1 = U.fst({G.zstr_ok.go(Con{c, u}) == True{} : Bool}, {U32.is_ne(a, 0) == True{} : Bool}, zgo.cons(a, c, u, g1))
                  +k2 = U.fst({G.zstr_ok.go(Con{d, w}) == True{} : Bool}, {U32.is_ne(b, 0) == True{} : Bool}, zgo.cons(b, d, w, g2))
                  Equal.cong(Nat, Nat, z => 1n+z, L(Con{c, u}), L(Con{d, w}), zgo.u(Con{c, u}, Con{d, w}, k1, k2, y1, y2, U.con.tl(U32, a, b, ap(Con{c, u}, y1), ap(Con{d, w}, y2), e)))

def zs.if.u(set: Bool, +s1: List<&2, U32>, +s2: List<&2, U32>, +g1: {G.zstr_ok.if(s1, set) == True{} : Bool}, +g2: {G.zstr_ok.if(s2, set) == True{} : Bool}, +y1: List<&2, U32>, +y2: List<&2, U32>, +e: {ap(s1, y1) == ap(s2, y2) : List<&2, U32>}) -> PT(s1, s2, y1, y2):
  match set:
    case False{}:
      cancel.l(s1, s2, y1, y2, nil.l(s1, s2, emp(s1, g1), emp(s2, g2)), e)
    case True{}:
      cancel.l(s1, s2, y1, y2, zgo.u(s1, s2, g1, g2, y1, y2, e), e)

# FHCRC
# -----

def be2(+c: List<&2, U32>, +p: U32, +q: U32, +h: {G.bytes_eq(c, [p, q]) == True{} : Bool}) -> {L(c) == 2n : Nat}:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft({0n == 2n : Nat}, h)
    case Con{+x, +r}:
      match r:
        case Nil{}:
          Arr.C1.Bool.clash.ft({1n == 2n : Nat}, Arr.BP.and.r(U32.is_eq(x, p), False{}, h))
        case Con{+y, +r2}:
          match r2:
            case Nil{}:
              {==}
            case Con{+w, +r3}:
              Arr.C1.Bool.clash.ft({3n+L(r3) == 2n : Nat}, Arr.BP.and.r(U32.is_eq(y, q), False{}, Arr.BP.and.r(U32.is_eq(x, p), Bool.and(U32.is_eq(y, q), False{}), h)))

def c16.len(set: Bool, +hd1: List<&2, U32>, +hd2: List<&2, U32>, +c1: List<&2, U32>, +c2: List<&2, U32>, +g1: {G.hcrc_ok.if(hd1, c1, set) == True{} : Bool}, +g2: {G.hcrc_ok.if(hd2, c2, set) == True{} : Bool}) -> {L(c1) == L(c2) : Nat}:
  match set:
    case False{}:
      nil.l(c1, c2, emp(c1, g1), emp(c2, g2))
    case True{}:
      +x1 = be2(c1, U32.and(U32.and(G.crc32(hd1), 65535), 255), U32.and(U32.shrn(U32.and(G.crc32(hd1), 65535), 8n), 255), g1)
      +x2 = be2(c2, U32.and(U32.and(G.crc32(hd2), 65535), 255), U32.and(U32.shrn(U32.and(G.crc32(hd2), 65535), 8n), 255), g2)
      Equal.trans(Nat, L(c1), 2n, L(c2), x1, Equal.sym(Nat, L(c2), 2n, x2))

# The header
# ----------

def hdr(+flg: U32, +mt: List<&2, U32>, +xfl: U32, +os: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>) -> List<&2, U32>:
  G.header(flg, mt, xfl, os, ex, nm, cm)

def hdr.assoc(+flg: U32, +mt: List<&2, U32>, +xfl: U32, +os: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +W: List<&2, U32>) -> {ap(hdr(flg, mt, xfl, os, ex, nm, cm), W) == Con{31, Con{139, Con{8, Con{flg, ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, ap(cm, W)))}})}}}} : List<&2, U32>}:
  Equal.trans(List<&2, U32>, ap(ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, cm))}})), W), ap([31, 139, 8, flg], ap(ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, cm))}}), W)), ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, ap(cm, W)))}})), U.assoc(U32, [31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, cm))}}), W),
    Equal.trans(List<&2, U32>, ap([31, 139, 8, flg], ap(ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, cm))}}), W)), ap([31, 139, 8, flg], ap(mt, ap(Con{xfl, Con{os, ap(ex, ap(nm, cm))}}, W))), ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, ap(cm, W)))}})), Equal.cong(List<&2, U32>, List<&2, U32>, w => ap([31, 139, 8, flg], w), ap(ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, cm))}}), W), ap(mt, ap(Con{xfl, Con{os, ap(ex, ap(nm, cm))}}, W)), U.assoc(U32, mt, Con{xfl, Con{os, ap(ex, ap(nm, cm))}}, W)),
      Equal.trans(List<&2, U32>, ap([31, 139, 8, flg], ap(mt, ap(Con{xfl, Con{os, ap(ex, ap(nm, cm))}}, W))), ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, ap(ap(nm, cm), W))}})), ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, ap(nm, ap(cm, W)))}})), Equal.cong(List<&2, U32>, List<&2, U32>, w => ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, w}})), ap(ap(ex, ap(nm, cm)), W), ap(ex, ap(ap(nm, cm), W)), U.assoc(U32, ex, ap(nm, cm), W)),
        Equal.cong(List<&2, U32>, List<&2, U32>, w => ap([31, 139, 8, flg], ap(mt, Con{xfl, Con{os, ap(ex, w)}})), ap(ap(nm, cm), W), ap(nm, ap(cm, W)), U.assoc(U32, nm, cm, W)))))

def Yf(+xfl: U32, +os: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +W: List<&2, U32>) -> List<&2, U32>:
  Con{xfl, Con{os, ap(ex, ap(nm, ap(cm, W)))}}

def H4(+a: U32, +b: U32, +c: U32, +d: U32, +X: List<&2, U32>) -> List<&2, U32>:
  Con{a, Con{b, Con{c, Con{d, X}}}}

def HDR(+flg1: U32, +flg2: U32, +mt1: List<&2, U32>, +mt2: List<&2, U32>, +xfl1: U32, +xfl2: U32, +os1: U32, +os2: U32, +ex1: List<&2, U32>, +ex2: List<&2, U32>, +nm1: List<&2, U32>, +nm2: List<&2, U32>, +cm1: List<&2, U32>, +cm2: List<&2, U32>, +W1: List<&2, U32>, +W2: List<&2, U32>) -> Data:
  Sigma<&2, &2, {flg1 == flg2 : U32}, _ => Sigma<&2, &2, {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg2, mt2, xfl2, os2, ex2, nm2, cm2) : List<&2, U32>}, _ => {W1 == W2 : List<&2, U32>}>>

def hdr.eq(+flg1: U32, +flg2: U32, +mt1: List<&2, U32>, +mt2: List<&2, U32>, +xfl1: U32, +xfl2: U32, +os1: U32, +os2: U32, +ex1: List<&2, U32>, +ex2: List<&2, U32>, +nm1: List<&2, U32>, +nm2: List<&2, U32>, +cm1: List<&2, U32>, +cm2: List<&2, U32>,
    +ef: {flg1 == flg2 : U32}, +em: {mt1 == mt2 : List<&2, U32>}, +ex: {xfl1 == xfl2 : U32}, +eo: {os1 == os2 : U32}, +ee: {ex1 == ex2 : List<&2, U32>}, +en: {nm1 == nm2 : List<&2, U32>}, +ec: {cm1 == cm2 : List<&2, U32>}) -> {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg2, mt2, xfl2, os2, ex2, nm2, cm2) : List<&2, U32>}:
  %ef : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(_, mt2, xfl2, os2, ex2, nm2, cm2) : List<&2, U32>}
  %em : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg1, _, xfl2, os2, ex2, nm2, cm2) : List<&2, U32>}
  %ex : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg1, mt1, _, os2, ex2, nm2, cm2) : List<&2, U32>}
  %eo : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg1, mt1, xfl1, _, ex2, nm2, cm2) : List<&2, U32>}
  %ee : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg1, mt1, xfl1, os1, _, nm2, cm2) : List<&2, U32>}
  %en : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg1, mt1, xfl1, os1, ex1, _, cm2) : List<&2, U32>}
  %ec : {hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1) == hdr(flg1, mt1, xfl1, os1, ex1, nm1, _) : List<&2, U32>}
  {==}

# two accepted headers, each then its own rest, of one byte string
def hdr.u(+flg1: U32, +mt1: List<&2, U32>, +hm1: {L(mt1) == 4n : Nat}, +xfl1: U32, +os1: U32, +ex1: List<&2, U32>, +hx1: {G.extra_ok(flg1, ex1) == True{} : Bool}, +nm1: List<&2, U32>, +hn1: {G.zstr_ok(flg1, 3n, nm1) == True{} : Bool}, +cm1: List<&2, U32>, +hc1: {G.zstr_ok(flg1, 4n, cm1) == True{} : Bool},
    +flg2: U32, +mt2: List<&2, U32>, +hm2: {L(mt2) == 4n : Nat}, +xfl2: U32, +os2: U32, +ex2: List<&2, U32>, +hx2: {G.extra_ok(flg2, ex2) == True{} : Bool}, +nm2: List<&2, U32>, +hn2: {G.zstr_ok(flg2, 3n, nm2) == True{} : Bool}, +cm2: List<&2, U32>, +hc2: {G.zstr_ok(flg2, 4n, cm2) == True{} : Bool},
    +W1: List<&2, U32>, +W2: List<&2, U32>, +e: {ap(hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1), W1) == ap(hdr(flg2, mt2, xfl2, os2, ex2, nm2, cm2), W2) : List<&2, U32>}) -> HDR(flg1, flg2, mt1, mt2, xfl1, xfl2, os1, os2, ex1, ex2, nm1, nm2, cm1, cm2, W1, W2):
  +X1 = ap(mt1, Con{xfl1, Con{os1, ap(ex1, ap(nm1, ap(cm1, W1)))}})
  +X2 = ap(mt2, Con{xfl2, Con{os2, ap(ex2, ap(nm2, ap(cm2, W2)))}})
  +E0 = Equal.trans(List<&2, U32>, H4(31, 139, 8, flg1, X1), ap(hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1), W1), H4(31, 139, 8, flg2, X2), Equal.sym(List<&2, U32>, ap(hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1), W1), H4(31, 139, 8, flg1, X1), hdr.assoc(flg1, mt1, xfl1, os1, ex1, nm1, cm1, W1)),
    Equal.trans(List<&2, U32>, ap(hdr(flg1, mt1, xfl1, os1, ex1, nm1, cm1), W1), ap(hdr(flg2, mt2, xfl2, os2, ex2, nm2, cm2), W2), H4(31, 139, 8, flg2, X2), e, hdr.assoc(flg2, mt2, xfl2, os2, ex2, nm2, cm2, W2)))
  +c4 = cancel.l([31, 139, 8, flg1], [31, 139, 8, flg2], X1, X2, {==}, E0)
  +ef = U.con.hd(U32, flg1, flg2, [], [], U.con.tl(U32, 8, 8, [flg1], [flg2], U.con.tl(U32, 139, 139, [8, flg1], [8, flg2], U.con.tl(U32, 31, 31, [139, 8, flg1], [139, 8, flg2], U.fst({[31, 139, 8, flg1] == [31, 139, 8, flg2] : List<&2, U32>}, {X1 == X2 : List<&2, U32>}, c4)))))
  +Y1 = Yf(xfl1, os1, ex1, nm1, cm1, W1)
  +Y2 = Yf(xfl2, os2, ex2, nm2, cm2, W2)
  +cm = cancel.l(mt1, mt2, Y1, Y2, Equal.trans(Nat, L(mt1), 4n, L(mt2), hm1, Equal.sym(Nat, L(mt2), 4n, hm2)), U.snd({[31, 139, 8, flg1] == [31, 139, 8, flg2] : List<&2, U32>}, {X1 == X2 : List<&2, U32>}, c4))
  +EY = U.snd({mt1 == mt2 : List<&2, U32>}, {Y1 == Y2 : List<&2, U32>}, cm)
  +Z1 = ap(ex1, ap(nm1, ap(cm1, W1)))
  +Z2 = ap(ex2, ap(nm2, ap(cm2, W2)))
  +exl = U.con.hd(U32, xfl1, xfl2, Con{os1, Z1}, Con{os2, Z2}, EY)
  +EY2 = U.con.tl(U32, xfl1, xfl2, Con{os1, Z1}, Con{os2, Z2}, EY)
  +eos = U.con.hd(U32, os1, os2, Z1, Z2, EY2)
  +EZ = U.con.tl(U32, os1, os2, Z1, Z2, EY2)
  +ux = ex.if.u(G.flag(flg1, 2n), ex1, ex2, hx1, bt(z => G.extra_ok(z, ex2), flg1, flg2, ef, hx2), ap(nm1, ap(cm1, W1)), ap(nm2, ap(cm2, W2)), EZ)
  +un = zs.if.u(G.flag(flg1, 3n), nm1, nm2, hn1, bt(z => G.zstr_ok(z, 3n, nm2), flg1, flg2, ef, hn2), ap(cm1, W1), ap(cm2, W2), U.snd({ex1 == ex2 : List<&2, U32>}, {ap(nm1, ap(cm1, W1)) == ap(nm2, ap(cm2, W2)) : List<&2, U32>}, ux))
  +uc = zs.if.u(G.flag(flg1, 4n), cm1, cm2, hc1, bt(z => G.zstr_ok(z, 4n, cm2), flg1, flg2, ef, hc2), W1, W2, U.snd({nm1 == nm2 : List<&2, U32>}, {ap(cm1, W1) == ap(cm2, W2) : List<&2, U32>}, un))
  +eh = hdr.eq(flg1, flg2, mt1, mt2, xfl1, xfl2, os1, os2, ex1, ex2, nm1, nm2, cm1, cm2, ef, U.fst({mt1 == mt2 : List<&2, U32>}, {Y1 == Y2 : List<&2, U32>}, cm), exl, eos,
    U.fst({ex1 == ex2 : List<&2, U32>}, {ap(nm1, ap(cm1, W1)) == ap(nm2, ap(cm2, W2)) : List<&2, U32>}, ux), U.fst({nm1 == nm2 : List<&2, U32>}, {ap(cm1, W1) == ap(cm2, W2) : List<&2, U32>}, un), U.fst({cm1 == cm2 : List<&2, U32>}, {W1 == W2 : List<&2, U32>}, uc))
  (ef, (eh, U.snd({cm1 == cm2 : List<&2, U32>}, {W1 == W2 : List<&2, U32>}, uc)))

def app2(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>, +e1: {a == b : List<&2, U32>}, +e2: {c == d : List<&2, U32>}) -> {ap(a, c) == ap(b, d) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, ap(a, c), ap(b, c), ap(b, d), Equal.cong(List<&2, U32>, List<&2, U32>, z => ap(z, c), a, b, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => ap(b, z), c, d, e2))
