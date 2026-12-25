# A region gives its view back: the finder, the segments, the headers and
# the region's loop only read the view's array, from any key and whatever
# its bytes, and the array they hand on is the one they were given. So what
# spec_go gives holds the view as it was (SPGV), and so does a region's
# whole work (SPECV). Each f.v runs f once (lbad's VP) and is written by
# gen_lvk.py from f's own text; the rest is from lvk.in.
import Base
import ../../../byte-words/words.bend as Words
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/fast.bend as Fa
import ../../../deflate/window.bend as W
import ../../../gzip-frame/head.bend as Gzh
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gzwg.bend as Wg
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/array.bend as Arr
import ../../seg.bend as SG
import ../lane.bend as Ln
import ../seg.bend as P
import ../find.bend as F
import ../mark.bend as Ml
import ../resw.bend as Rw
import ../chain.bend as C
import ./ltb.bend as Tb
import ./lbad.bend as Lb

# The array each state holds
# --------------------------

def jA(r: D.Br & Bool) -> Array<U32>:
  match r:
    case (br, v):
      Wg.bA(br)

def nA(st: D.Inf) -> Array<U32>:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      Wg.bA(br)

def dA(c: D.Cd) -> Array<U32>:
  match c:
    case D.Cd{st, hs, done}:
      nA(st)

def fA(r: Fa.Rf) -> Array<U32>:
  match r:
    case Fa.Rf{a, ip, lo, hi, bc}:
      a

def lA(r: Fa.Fl) -> Array<U32>:
  match r:
    case Fa.Fl{cd, left}:
      dA(cd)

def wA(z: W.Wz) -> Array<U32>:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      Wg.bA(br)

def rA(r: Rr.Rd) -> Array<U32>:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      wA(z)

def gA(g: C.Gw) -> Array<U32>:
  match g:
    case C.Gw{x, act, q, done, cs, ms}:
      wA(x)

def eA(g: C.Ge) -> Array<U32>:
  match g:
    case C.Ge{x, cs, ms}:
      wA(x)

def uA(r: Array<U32> & C.Xs) -> Array<U32>:
  match r:
    case (a, x):
      a

def kA(r: F.Fd) -> Array<U32>:
  match r:
    case F.Fd{a, key}:
      a

def pA(r: F.Pr) -> Array<U32>:
  match r:
    case F.Pr{a, t, ok}:
      a

def cA(r: F.Sc) -> Array<U32>:
  match r:
    case F.Sc{a, t, q, m, key, done}:
      a

def hA(r: F.Hd) -> Array<U32>:
  match r:
    case F.Hd{a, v, key, done}:
      a

# the loop's stops
def s4(+s: U32) -> Bool:
  Bool.or(U32.is_eq(s, 0), Bool.or(U32.is_eq(s, 1), Bool.or(U32.is_eq(s, 2), U32.is_eq(s, 3))))

type S4<-s: U32> is Data:
  S0{e: {0 == s : U32}}
  S1{e: {1 == s : U32}}
  S2{e: {2 == s : U32}}
  S3{e: {3 == s : U32}}

def s4.d(a: Bool, b: Bool, c: Bool, d: Bool, +s: U32, +ha: {U32.is_eq(s, 0) == a : Bool}, +hb: {U32.is_eq(s, 1) == b : Bool}, +hc: {U32.is_eq(s, 2) == c : Bool}, +hd: {U32.is_eq(s, 3) == d : Bool}, +h: {Bool.or(a, Bool.or(b, Bool.or(c, d))) == True{} : Bool}) -> S4<s>:
  match a, b, c, d:
    case True{}, +b, +c, +d:
      S0{Equal.sym(U32, s, 0, Nt.ueq(s, 0, ha))}
    case False{}, True{}, +c, +d:
      S1{Equal.sym(U32, s, 1, Nt.ueq(s, 1, hb))}
    case False{}, False{}, True{}, +d:
      S2{Equal.sym(U32, s, 2, Nt.ueq(s, 2, hc))}
    case False{}, False{}, False{}, True{}:
      S3{Equal.sym(U32, s, 3, Nt.ueq(s, 3, hd))}
    case False{}, False{}, False{}, False{}:
      Nt.clash.ft(S4<s>, h)

def s4.of(+s: U32, +h: {s4(s) == True{} : Bool}) -> S4<s>:
  s4.d(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), s, {==}, {==}, {==}, {==}, h)

def ZP(-A: Array<U32>, z: Fa.Fz) -> Data:
  match z:
    case Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}:
      Tb.And({a == A : Array<U32>}, {s4(stop) == True{} : Bool})

def FP(-A: Array<U32>, e: Fa.Fe) -> Data:
  match e:
    case Fa.Fe{st, left}:
      ZP(A, st)

# gzwg's runs
def UP(-T: Type, -p: T -> Array<U32>, -x: T, -y: Array<U32>, -A: Array<U32>, r: Wg.QT(T, p, x, y), +h: {y == A : Array<U32>}) -> Lb.VP(T, v => {p(v) == A : Array<U32>}, x):
  match r:
    case (v, k):
      match k:
        case (+e, +q):
          (v, (e, Equal.trans(Array<U32>, p(v), y, A, q, h)))

# The programs
# ------------


def Fa_rf_got.v(-A: Array<U32>, r: Array<U32> & U32, +ip: U32, +lo: U32, +bc: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Fa.Rf, v => {fA(v) == A : Array<U32>}, Fa.rf_got(r, ip, lo, bc)):
  match r:
    case (a, +w):
      Lb.RET(Fa.Rf, v => {fA(v) == A : Array<U32>}, Fa.Rf{a, (ip + 1 : U32), (lo .|. U32.shln(w, U32.to_nat(bc)) : U32), U32.shrn((w >> 1n : U32), U32.to_nat((31 - bc : U32))), (bc + 32 : U32)}, hA0)

def Fa_refill.v(-A: Array<U32>, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, short: Bool, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Rf, v => {fA(v) == A : Array<U32>}, Fa.refill(a, ip, lo, hi, bc, short)):
  match short:
    case True{}:
      Lb.BIND(Array<U32> & U32, Fa.Rf, v => {Wg.rA(v) == A : Array<U32>}, v => {fA(v) == A : Array<U32>}, s1 => Fa.rf_got(s1, ip, lo, bc), Array.get(U32, a, ip), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, ip), a, A, Wg.Q.get(a, ip), hA0), s1 => k1 => Fa_rf_got.v(A, s1, ip, lo, bc, k1))
    case False{}:
      Lb.RET(Fa.Rf, v => {fA(v) == A : Array<U32>}, Fa.Rf{a, ip, lo, hi, bc}, hA0)

def Fa_fz_copied.v(-A: Array<U32>, st: Fa.Cf, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, +pos: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Fa.fz_copied(st, a, ip, lo, hi, bc, lt, dt, pos)):
  match st:
    case Fa.Cf{out}:
      Lb.RET(Fa.Fz, v => ZP(A, v), Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 0, 0}, (hA0, {==}))

def Ln_fz_dist.v(-A: Array<U32>, hit: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +e: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_dist(hit, a, ip, lo, hi, bc, lt, dt, out, pos, len, e)):
  match hit:
    case True{}:
      +l = (e .&. 15 : U32)
      +x = ((e >> 20n) .&. 15 : U32)
      +t = (l + x : U32)
      +dist = (((e >> 4n) .&. 65535) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32)
      Fa_fz_copied.v(A, Ln.copy(U32.is_ge(dist, 10), out, pos, len, dist), a, ip, Fa.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), lt, dt, (pos + len : U32), hA0)
    case False{}:
      Lb.RET(Fa.Fz, v => ZP(A, v), Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 3, len}, (hA0, {==}))

def Ln_fz_dent.v(-A: Array<U32>, r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_dent(r, a, ip, lo, hi, bc, lt, out, pos, len)):
  match r:
    case (dt, +e):
      Ln_fz_dist.v(A, U32.is_lt(e, 2147483648), a, ip, lo, hi, bc, lt, dt, out, pos, len, e, hA0)

def Ln_fz_dref.v(-A: Array<U32>, r: Fa.Rf, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +hA0: {fA(r) == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_dref(r, lt, dt, out, pos, len)):
  match r:
    case Fa.Rf{a, +ip, +lo, +hi, +bc}:
      +b = lo
      Ln_fz_dent.v(A, Array.get(U32, dt, b), a, ip, b, hi, bc, lt, out, pos, len, hA0)

def Ln_fz_len.v(-A: Array<U32>, hit: Bool, eob: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +e: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_len(hit, eob, a, ip, lo, hi, bc, lt, dt, out, pos, e)):
  match hit, eob:
    case True{}, False{}:
      +l = (e .&. 15 : U32)
      +x = ((e >> 13n) .&. 7 : U32)
      +t = (l + x : U32)
      +b2 = (bc - t : U32)
      Lb.BIND(Fa.Rf, Fa.Fz, v => {fA(v) == A : Array<U32>}, v => ZP(A, v), s2 => Ln.fz_dref(s2, lt, dt, out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32)), Fa.refill(a, ip, Fa.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), b2, U32.is_lt(b2, 32)), Fa_refill.v(A, a, ip, Fa.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), b2, U32.is_lt(b2, 32), hA0), s2 => k2 => Ln_fz_dref.v(A, s2, lt, dt, out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32), k2))
    case True{}, True{}:
      +l = (e .&. 15 : U32)
      Lb.RET(Fa.Fz, v => ZP(A, v), Fa.Fz{a, ip, Fa.fun(lo, hi, l), U32.shrn(hi, U32.to_nat(l)), (bc - l : U32), lt, dt, out, pos, 1, 0}, (hA0, {==}))
    case False{}, +k:
      Lb.RET(Fa.Fz, v => ZP(A, v), Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 2, 0}, (hA0, {==}))

def Ln_fz_sym.v(-A: Array<U32>, lit: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +e: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_sym(lit, a, ip, lo, hi, bc, lt, dt, out, pos, e)):
  match lit:
    case True{}:
      +l = (e .&. 15 : U32)
      Lb.RET(Fa.Fz, v => ZP(A, v), Fa.Fz{a, ip, Fa.fun(lo, hi, l), U32.shrn(hi, U32.to_nat(l)), (bc - l : U32), lt, dt, Ln.put(out, pos, (e >> 4n : U32)), (pos + 1 : U32), 0, 0}, (hA0, {==}))
    case False{}:
      Ln_fz_len.v(A, U32.is_lt(e, 2147483648), U32.is_eq((e >> 4n : U32), 256), a, ip, lo, hi, bc, lt, dt, out, pos, e, hA0)

def Ln_fz_look.v(-A: Array<U32>, r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, dt: Array<U32>, out: Array<U32>, +pos: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_look(r, a, ip, lo, hi, bc, dt, out, pos)):
  match r:
    case (lt, +e):
      Ln_fz_sym.v(A, U32.is_lt(e, 4096), a, ip, lo, hi, bc, lt, dt, out, pos, e, hA0)

def Ln_fz_ref.v(-A: Array<U32>, r: Fa.Rf, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +hA0: {fA(r) == A : Array<U32>}) -> Lb.VP(Fa.Fz, v => ZP(A, v), Ln.fz_ref(r, lt, dt, out, pos)):
  match r:
    case Fa.Rf{a, +ip, +lo, +hi, +bc}:
      +b = lo
      Ln_fz_look.v(A, Array.get(U32, lt, b), a, ip, b, hi, bc, dt, out, pos, hA0)

def Ln_fz_loop.s(-A: Array<U32>, +p: Nat, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +stop: U32, +len: U32, +h: {a == A : Array<U32>}, s: S4<stop>, rec: @z: Fa.Fz -> ZP(A, z) -> Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(p, z))) -> Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len})):
  match s:
    case S0{+e}:
      %e : Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      Lb.BIND(Fa.Fz, Fa.Fe, v => ZP(A, v), v => FP(A, v), z => Ln.fz_loop(p, z), Ln.fz_ref(Fa.refill(a, ip, lo, hi, bc, U32.is_lt(bc, 32)), lt, dt, out, pos),
        Lb.BIND(Fa.Rf, Fa.Fz, v => {fA(v) == A : Array<U32>}, v => ZP(A, v), r => Ln.fz_ref(r, lt, dt, out, pos), Fa.refill(a, ip, lo, hi, bc, U32.is_lt(bc, 32)), Fa_refill.v(A, a, ip, lo, hi, bc, U32.is_lt(bc, 32), h), r => k => Ln_fz_ref.v(A, r, lt, dt, out, pos, k)),
        z => k => rec(z, k))
    case S1{+e}:
      %e : Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      Lb.RET(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 1, len}), (h, {==}))
    case S2{+e}:
      %e : Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      Lb.RET(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 2, len}), (h, {==}))
    case S3{+e}:
      %e : Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      Lb.RET(Fa.Fe, v => FP(A, v), Ln.fz_loop(1n+p, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 3, len}), (h, {==}))

def Ln_fz_loop.v(-A: Array<U32>, n: Nat, st: Fa.Fz, h: ZP(A, st)) -> Lb.VP(Fa.Fe, v => FP(A, v), Ln.fz_loop(n, st)):
  match n, st, h:
    case 0n, Fa.Fz{a, +ip, +lo, +hi, +bc, lt, dt, out, +pos, +stop, +len}, hh:
      Lb.RET(Fa.Fe, v => FP(A, v), Ln.fz_loop(0n, Fa.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}), hh)
    case 1n+(+p), Fa.Fz{a, +ip, +lo, +hi, +bc, lt, dt, out, +pos, +stop, +len}, (+ha, +hs):
      Ln_fz_loop.s(A, p, a, ip, lo, hi, bc, lt, dt, out, pos, stop, len, ha, s4.of(stop, hs), z => k => Ln_fz_loop.v(A, p, z, k))


def Ln_sl_copied.v(-A: Array<U32>, st: Fa.Cf, br: D.Br, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.sl_copied(st, br, lit, dst, cap, pos, last)):
  match st:
    case Fa.Cf{out}:
      Lb.RET(D.Cd, v => {dA(v) == A : Array<U32>}, D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{lit, dst}, False{}}, hA0)

def Ln_dist_fin.v(-A: Array<U32>, r: D.Br & U32, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.dist_fin(r, lit, dst, out, cap, pos, len, dbase, last)):
  match r:
    case (br, +extra):
      +dist = (dbase + extra : U32)
      Ln_sl_copied.v(A, Ln.copy(U32.is_ge(dist, 10), out, pos, len, dist), br, lit, dst, cap, (pos + len : U32), last, hA0)

def Ln_dist_sym.v(-A: Array<U32>, d: D.Hd, lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +hA0: {Wg.hA(d) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.dist_sym(d, lit, out, cap, pos, len, last)):
  match d:
    case D.Hd{br, dst, +sym}:
      +c = sym
      Lb.BIND(D.Br & U32, D.Cd, v => {Wg.pA(v) == A : Array<U32>}, v => {dA(v) == A : Array<U32>}, s3 => Ln.dist_fin(s3, lit, dst, out, cap, pos, len, (c .&. 65535 : U32), last), D.br_bits(U32.to_nat((c >> 16n : U32)), br), UP(D.Br & U32, Wg.pA, D.br_bits(U32.to_nat((c >> 16n : U32)), br), Wg.bA(br), A, Wg.Q.br_bits(U32.to_nat((c >> 16n : U32)), br), hA0), s3 => k3 => Ln_dist_fin.v(A, s3, lit, dst, out, cap, pos, len, (c .&. 65535 : U32), last, k3))

def Ln_len_fin.v(-A: Array<U32>, r: D.Br & U32, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.len_fin(r, lit, dst, out, cap, pos, lbase, last)):
  match r:
    case (br, +extra):
      Lb.BIND(D.Hd, D.Cd, v => {Wg.hA(v) == A : Array<U32>}, v => {dA(v) == A : Array<U32>}, s4 => Ln.dist_sym(s4, lit, out, cap, pos, (lbase + extra : U32), last), D.huf_rdec(br, dst, True{}), UP(D.Hd, Wg.hA, D.huf_rdec(br, dst, True{}), Wg.bA(br), A, Wg.Q.huf_rdec(br, dst, True{}), hA0), s4 => k4 => Ln_dist_sym.v(A, s4, lit, out, cap, pos, (lbase + extra : U32), last, k4))

def Ln_sym_run.v(-A: Array<U32>, lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.sym_run(lit_, eob, br, lit, dst, out, cap, pos, sym, last)):
  match lit_, eob:
    case True{}, +k:
      Lb.RET(D.Cd, v => {dA(v) == A : Array<U32>}, D.Cd{D.Inf{br, Ln.put(out, pos, sym), cap, (pos + 1 : U32), last}, D.Hs{lit, dst}, False{}}, hA0)
    case False{}, True{}:
      Lb.RET(D.Cd, v => {dA(v) == A : Array<U32>}, D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{lit, dst}, True{}}, hA0)
    case False{}, False{}:
      Lb.BIND(D.Br & U32, D.Cd, v => {Wg.pA(v) == A : Array<U32>}, v => {dA(v) == A : Array<U32>}, s5 => Ln.len_fin(s5, lit, dst, out, cap, pos, (sym .&. 511 : U32), last), D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), UP(D.Br & U32, Wg.pA, D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), Wg.bA(br), A, Wg.Q.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), hA0), s5 => k5 => Ln_len_fin.v(A, s5, lit, dst, out, cap, pos, (sym .&. 511 : U32), last, k5))

def Ln_sym_step.v(-A: Array<U32>, d: D.Hd, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +hA0: {Wg.hA(d) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.sym_step(d, dst, out, cap, pos, last)):
  match d:
    case D.Hd{br, lit, +sym}:
      +v = sym
      Ln_sym_run.v(A, U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, out, cap, pos, v, last, hA0)

def Ln_code_step.v(-A: Array<U32>, st: D.Inf, hs: D.Hs, +hA0: {nA(st) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.code_step(st, hs)):
  match st, hs:
    case D.Inf{br, out, +cap, +pos, +last}, D.Hs{lit, dst}:
      Lb.BIND(D.Hd, D.Cd, v => {Wg.hA(v) == A : Array<U32>}, v => {dA(v) == A : Array<U32>}, s6 => Ln.sym_step(s6, dst, out, cap, pos, last), D.huf_rdec(br, lit, False{}), UP(D.Hd, Wg.hA, D.huf_rdec(br, lit, False{}), Wg.bA(br), A, Wg.Q.huf_rdec(br, lit, False{}), hA0), s6 => k6 => Ln_sym_step.v(A, s6, dst, out, cap, pos, last, k6))

def Ln_fl_stop.v(-A: Array<U32>, +stop: U32, br: D.Br, lc: Array<U32>, ls: Array<U32>, lt: Array<U32>, dc: Array<U32>, ds: Array<U32>, dt: Array<U32>, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, +left: Nat, +h: {Wg.bA(br) == A : Array<U32>}, s: S4<stop>) -> Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(stop, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left)):
  match s:
    case S0{+e}:
      %e : Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      Lb.RET(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(0, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left), h)
    case S1{+e}:
      %e : Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      Lb.RET(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(1, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left), h)
    case S2{+e}:
      %e : Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      Lb.BIND(D.Cd, Fa.Fl, v => {dA(v) == A : Array<U32>}, v => {lA(v) == A : Array<U32>}, c => Fa.Fl{c, left}, Ln.code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}),
        Ln_code_step.v(A, D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, h), c => k => Lb.RET(Fa.Fl, v => {lA(v) == A : Array<U32>}, Fa.Fl{c, left}, k))
    case S3{+e}:
      %e : Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      Lb.BIND(D.Hd, Fa.Fl, v => {Wg.hA(v) == A : Array<U32>}, v => {lA(v) == A : Array<U32>}, d => Fa.Fl{Ln.dist_sym(d, D.Huf{lc, ls, lt}, out, cap, pos, len, last), left}, D.huf_rdec(br, D.Huf{dc, ds, dt}, True{}),
        UP(D.Hd, Wg.hA, D.huf_rdec(br, D.Huf{dc, ds, dt}, True{}), Wg.bA(br), A, Wg.Q.huf_rdec(br, D.Huf{dc, ds, dt}, True{}), h),
        d => k => Lb.BIND(D.Cd, Fa.Fl, v => {dA(v) == A : Array<U32>}, v => {lA(v) == A : Array<U32>}, c => Fa.Fl{c, left}, Ln.dist_sym(d, D.Huf{lc, ls, lt}, out, cap, pos, len, last), Ln_dist_sym.v(A, d, D.Huf{lc, ls, lt}, out, cap, pos, len, last, k),
          c => k2 => Lb.RET(Fa.Fl, v => {lA(v) == A : Array<U32>}, Fa.Fl{c, left}, k2)))

def Ln_fl_out.v(-A: Array<U32>, r: Fa.Fe, lc: Array<U32>, ls: Array<U32>, dc: Array<U32>, ds: Array<U32>, +n: U32, +cap: U32, +last: Bool, h: FP(A, r)) -> Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_out(r, lc, ls, dc, ds, n, cap, last)):
  match r, h:
    case Fa.Fe{Fa.Fz{a, +ip, +lo, +hi, +c, lt, dt, out, +at, +stop, +len}, +left}, (+ha, +hs):
      +k = D.pick(U32.is_lt(c, 32), 0, ((c - 24) >> 3n : U32))
      +r = (c - (k << 3n) : U32)
      Ln_fl_stop.v(A, stop, D.Br{a, ((ip << 2n) - k : U32), n, (lo .&. (U32.shln(1, U32.to_nat(r)) - 1) : U32), r}, lc, ls, lt, dc, ds, dt, out, cap, at, len, last, left, ha, s4.of(stop, hs))


def Ln_fl_in.v(-A: Array<U32>, r: Array<U32> & U32, +left: Nat, +ip: U32, +n: U32, +buf: U32, +cnt: U32, hs: D.Hs, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_in(r, left, ip, n, buf, cnt, hs, out, cap, pos, last)):
  match r, hs:
    case (a, +w), D.Hs{lit, dst}:
      match lit, dst:
        case D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}:
          +s = ((ip .&. 3) << 3n : U32)
          +v = U32.shrn(w, U32.to_nat(s))
          Lb.BIND(Fa.Fe, Fa.Fl, v => FP(A, v), v => {lA(v) == A : Array<U32>}, s7 => Ln.fl_out(s7, lc, ls, dc, ds, n, cap, last), Ln.fz_loop(left, Fa.Fz{a, ((ip >> 2n) + 1 : U32), (buf .|. U32.shln(v, U32.to_nat(cnt)) : U32), U32.shrn((v >> 1n : U32), U32.to_nat((31 - cnt : U32))), (cnt + 32 - s : U32), lt, dt, out, pos, 0, 0}), Ln_fz_loop.v(A, left, Fa.Fz{a, ((ip >> 2n) + 1 : U32), (buf .|. U32.shln(v, U32.to_nat(cnt)) : U32), U32.shrn((v >> 1n : U32), U32.to_nat((31 - cnt : U32))), (cnt + 32 - s : U32), lt, dt, out, pos, 0, 0}, (hA0, {==})), s7 => k7 => Ln_fl_out.v(A, s7, lc, ls, dc, ds, n, cap, last, k7))

def Ln_fl_try.v(-A: Array<U32>, few: Bool, +left: Nat, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, hs: D.Hs, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +hA0: {a == A : Array<U32>}) -> Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_try(few, left, a, bp, n, buf, cnt, hs, out, cap, pos, last)):
  match few:
    case True{}:
      Lb.BIND(Array<U32> & U32, Fa.Fl, v => {Wg.rA(v) == A : Array<U32>}, v => {lA(v) == A : Array<U32>}, s8 => Ln.fl_in(s8, left, bp, n, buf, cnt, hs, out, cap, pos, last), Array.get(U32, a, (bp >> 2n : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, (bp >> 2n : U32)), a, A, Wg.Q.get(a, (bp >> 2n : U32)), hA0), s8 => k8 => Ln_fl_in.v(A, s8, left, bp, n, buf, cnt, hs, out, cap, pos, last, k8))
    case False{}:
      Lb.BIND(D.Cd, Fa.Fl, v => {dA(v) == A : Array<U32>}, v => {lA(v) == A : Array<U32>}, s9 => Fa.Fl{s9, Fa.pred(left)}, Ln.code_step(D.Inf{D.Br{a, bp, n, buf, cnt}, out, cap, pos, last}, hs), Ln_code_step.v(A, D.Inf{D.Br{a, bp, n, buf, cnt}, out, cap, pos, last}, hs, hA0), s9 => k9 => Lb.RET(Fa.Fl, v => {lA(v) == A : Array<U32>}, Fa.Fl{s9, Fa.pred(left)}, k9))

def Ln_fl_inf.v(-A: Array<U32>, +left: Nat, st: D.Inf, hs: D.Hs, +hA0: {nA(st) == A : Array<U32>}) -> Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_inf(left, st, hs)):
  match st:
    case D.Inf{br, out, +cap, +pos, +last}:
      match br:
        case D.Br{a, +bp, +n, +buf, +cnt}:
          +c = cnt
          Ln_fl_try.v(A, U32.is_lt(c, 32), left, a, bp, n, buf, c, hs, out, cap, pos, last, hA0)

def Ln_fl_run.v(-A: Array<U32>, cd: D.Cd, +left: Nat, +hA0: {dA(cd) == A : Array<U32>}) -> Lb.VP(Fa.Fl, v => {lA(v) == A : Array<U32>}, Ln.fl_run(cd, left)):
  match cd:
    case D.Cd{inf, hs, done}:
      match done:
        case True{}:
          Lb.RET(Fa.Fl, v => {lA(v) == A : Array<U32>}, Fa.Fl{D.Cd{inf, hs, True{}}, 0n}, hA0)
        case False{}:
          Ln_fl_inf.v(A, left, inf, hs, hA0)

def Ln_fl_loop.v(-A: Array<U32>, fuel: Nat, st: Fa.Fl, +hA0: {lA(st) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.fl_loop(fuel, st)):
  match fuel, st:
    case 0n, Fa.Fl{cd, left}:
      Lb.RET(D.Cd, v => {dA(v) == A : Array<U32>}, cd, hA0)
    case 1n+(+p), Fa.Fl{cd, left}:
      match left:
        case 0n:
          Lb.RET(D.Cd, v => {dA(v) == A : Array<U32>}, cd, hA0)
        case 1n+(+q):
          Lb.BIND(Fa.Fl, D.Cd, v => {lA(v) == A : Array<U32>}, v => {dA(v) == A : Array<U32>}, s10 => Ln.fl_loop(p, s10), Ln.fl_run(cd, 1n+q), Ln_fl_run.v(A, cd, 1n+q, hA0), s10 => k10 => Ln_fl_loop.v(A, p, s10, k10))

def Ln_codes.v(-A: Array<U32>, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Cd, v => {dA(v) == A : Array<U32>}, Ln.codes(k, br, out, pos, hs, last)):
  Ln_fl_loop.v(A, 1n+U32.to_nat(k), Fa.Fl{D.Cd{D.Inf{br, out, k, pos, last}, hs, False{}}, U32.to_nat(k)}, hA0)

def P_st_put.v(-A: Array<U32>, r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, +last: Bool, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(D.Inf, v => {nA(v) == A : Array<U32>}, P.st_put(r, pos, n, out, cap, at, last)):
  match r:
    case (a, +b):
      Lb.RET(D.Inf, v => {nA(v) == A : Array<U32>}, D.Inf{D.Br{a, (pos + 1 : U32), n, 0, 0}, Ln.put(out, at, b), cap, (at + 1 : U32), last}, hA0)

def P_st_byte.v(-A: Array<U32>, br: D.Br, out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Inf, v => {nA(v) == A : Array<U32>}, P.st_byte(br, out, cap, pos, last)):
  match br:
    case D.Br{a, +p, +n, +buf, +cnt}:
      +pp = p
      Lb.BIND(Array<U32> & U32, D.Inf, v => {Wg.rA(v) == A : Array<U32>}, v => {nA(v) == A : Array<U32>}, s11 => P.st_put(s11, pp, n, out, cap, pos, last), Words.byte_at(a, pp), UP(Array<U32> & U32, Wg.rA, Words.byte_at(a, pp), a, A, Wg.Q.byte(a, pp), hA0), s11 => k11 => P_st_put.v(A, s11, pp, n, out, cap, pos, last, k11))

def P_st_copy.v(-A: Array<U32>, n: Nat, st: D.Inf, +hA0: {nA(st) == A : Array<U32>}) -> Lb.VP(D.Inf, v => {nA(v) == A : Array<U32>}, P.st_copy(n, st)):
  match n, st:
    case 0n, r:
      Lb.RET(D.Inf, v => {nA(v) == A : Array<U32>}, r, hA0)
    case 1n+(+p), D.Inf{br, out, +cap, +pos, +last}:
      Lb.BIND(D.Inf, D.Inf, v => {nA(v) == A : Array<U32>}, v => {nA(v) == A : Array<U32>}, s12 => P.st_copy(p, s12), P.st_byte(br, out, cap, pos, last), P_st_byte.v(A, br, out, cap, pos, last, hA0), s12 => k12 => P_st_copy.v(A, p, s12, k12))

def P_st_word.v(-A: Array<U32>, r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, +last: Bool, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(D.Inf, v => {nA(v) == A : Array<U32>}, P.st_word(r, pos, n, out, cap, at, last)):
  match r:
    case (a, +b):
      +v = b
      Lb.RET(D.Inf, v => {nA(v) == A : Array<U32>}, D.Inf{D.Br{a, (pos + 4 : U32), n, 0, 0}, P.put2(P.put2(out, at, ((v .&. 255) .|. ((v .&. 65280) << 8n) : U32)), (at + 2 : U32), (((v >> 16n) .&. 255) .|. ((v >> 8n) .&. 16711680) : U32)), cap, (at + 4 : U32), last}, hA0)

def P_st_word_at.v(-A: Array<U32>, br: D.Br, out: Array<U32>, +cap: U32, +at: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Inf, v => {nA(v) == A : Array<U32>}, P.st_word_at(br, out, cap, at, last)):
  match br:
    case D.Br{a, +pos, +n, +buf, +cnt}:
      +p = pos
      Lb.BIND(Array<U32> & U32, D.Inf, v => {Wg.rA(v) == A : Array<U32>}, v => {nA(v) == A : Array<U32>}, s13 => P.st_word(s13, p, n, out, cap, at, last), Words.le32_at(a, p), UP(Array<U32> & U32, Wg.rA, Words.le32_at(a, p), a, A, Wg.Q.le32(a, p), hA0), s13 => k13 => P_st_word.v(A, s13, p, n, out, cap, at, last, k13))

def P_st_words.v(-A: Array<U32>, n: Nat, st: D.Inf, +hA0: {nA(st) == A : Array<U32>}) -> Lb.VP(D.Inf, v => {nA(v) == A : Array<U32>}, P.st_words(n, st)):
  match n, st:
    case 0n, r:
      Lb.RET(D.Inf, v => {nA(v) == A : Array<U32>}, r, hA0)
    case 1n+(+p), D.Inf{br, out, +cap, +pos, +last}:
      Lb.BIND(D.Inf, D.Inf, v => {nA(v) == A : Array<U32>}, v => {nA(v) == A : Array<U32>}, s14 => P.st_words(p, s14), P.st_word_at(br, out, cap, pos, last), P_st_word_at.v(A, br, out, cap, pos, last, hA0), s14 => k14 => P_st_words.v(A, p, s14, k14))

def W_avail.v(-A: Array<U32>, br: D.Br, +eof: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Br & U32, v => {Wg.pA(v) == A : Array<U32>}, W.avail(br, eof)):
  match br:
    case D.Br{a, +bp, +n, +buf, +cnt}:
      +p = bp
      +nn = n
      +av = D.pick(U32.is_lt(p, nn), (nn - p : U32), 0)
      Lb.RET(D.Br & U32, v => {Wg.pA(v) == A : Array<U32>}, (D.Br{a, p, nn, buf, cnt}, D.pick(eof, D.pick(U32.is_lt((nn + 8 : U32), p), 0, (av + 64 : U32)), av)), hA0)

def W_bad.v(-A: Array<U32>, br: D.Br, out: Array<U32>, +pos: U32, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.bad(br, out, pos)):
  Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PEnd{}, False{}}, hA0)

def W_wh_go.v(-A: Array<U32>, empty: Bool, br: D.Br, out: Array<U32>, +pos: U32, +len: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_go(empty, br, out, pos, len, last)):
  match empty:
    case True{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PHead{}, last}, hA0)
    case False{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PSto{len}, last}, hA0)

def W_wh_nlen.v(-A: Array<U32>, ok: Bool, br: D.Br, out: Array<U32>, +pos: U32, +len: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_nlen(ok, br, out, pos, len, last)):
  match ok:
    case True{}:
      W_wh_go.v(A, U32.is_eq(len, 0), br, out, pos, len, last, hA0)
    case False{}:
      W_bad.v(A, br, out, pos, hA0)

def W_wh_left.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, +len: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_left(r, out, pos, len, last)):
  match r:
    case (br, +nlen):
      +nl = nlen
      W_wh_nlen.v(A, U32.is_eq(nl, U32.xor(len, 65535)), br, out, pos, len, last, hA0)

def W_wh_stored.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_stored(r, out, pos, last)):
  match r:
    case (br, +len):
      +l = len
      Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s15 => W.wh_left(s15, out, pos, l, last), D.br_bitsx(16n, br), UP(D.Br & U32, Wg.pA, D.br_bitsx(16n, br), Wg.bA(br), A, Wg.Q.br_bitsx(16n, br), hA0), s15 => k15 => W_wh_left.v(A, s15, out, pos, l, last, k15))

def W_wd_kk.v(-A: Array<U32>, ok: Bool, lit_lens: Array<U32>, dist_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_kk(ok, lit_lens, dist_lens, br, nlit, ndist, out, pos, last)):
  match ok:
    case True{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PHuf{D.Hs{D.rich_build(lit_lens, nlit, False{}), D.rich_build(dist_lens, ndist, True{})}}, last}, hA0)
    case False{}:
      W_bad.v(A, br, out, pos, hA0)

def W_wd_kl.v(-A: Array<U32>, a: Array<U32> & Bool, b: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_kl(a, b, br, nlit, ndist, out, pos, last)):
  match a:
    case (lit_lens, +okl):
      match b:
        case (dist_lens, +okd):
          W_wd_kk.v(A, okl && okd, lit_lens, dist_lens, br, nlit, ndist, out, pos, last, hA0)

def W_wd_dist.v(-A: Array<U32>, r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_dist(r, br, nlit, ndist, out, pos, last)):
  match r:
    case (lit_lens, dist_lens):
      W_wd_kl.v(A, D.code_ok(lit_lens, nlit), D.code_ok(dist_lens, ndist), br, nlit, ndist, out, pos, last, hA0)

def W_wd_tables.v(-A: Array<U32>, r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.qA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_tables(r, nlit, ndist, out, pos, last)):
  match r:
    case (br, lens):
      W_wd_dist.v(A, D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, pos, last, hA0)

def W_wd_endc.v(-A: Array<U32>, ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_endc(ok, br, lens, nlit, ndist, out, pos, last)):
  match ok:
    case True{}:
      W_wd_tables.v(A, (br, lens), nlit, ndist, out, pos, last, hA0)
    case False{}:
      W_bad.v(A, br, out, pos, hA0)

def W_wd_end.v(-A: Array<U32>, st: D.Dl, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.lA(st) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_end(st, nlit, ndist, out, pos, last)):
  match st:
    case D.Dl{dy, h, +more}:
      match dy:
        case D.Dy{br, lens, +i, +n, +prev}:
          +ii = i
          +nn = n
          W_wd_endc.v(A, U32.is_eq(ii, nn), br, lens, nlit, ndist, out, pos, last, hA0)

def W_wd_clk.v(-A: Array<U32>, ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_clk(ok, cl_lens, br, nlit, ndist, out, pos, last)):
  match ok:
    case True{}:
      +total = (nlit + ndist : U32)
      Lb.BIND(D.Dl, W.Wz, v => {Wg.lA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s16 => W.wd_end(s16, nlit, ndist, out, pos, last), D.rl_loopc(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), UP(D.Dl, Wg.lA, D.rl_loopc(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), Wg.lA(D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), A, Wg.Q.rl_loopc(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), hA0), s16 => k16 => W_wd_end.v(A, s16, nlit, ndist, out, pos, last, k16))
    case False{}:
      W_bad.v(A, br, out, pos, hA0)

def W_wd_cl.v(-A: Array<U32>, r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_cl(r, br, nlit, ndist, out, pos, last)):
  match r:
    case (cl_lens, +ok):
      W_wd_clk.v(A, ok, cl_lens, br, nlit, ndist, out, pos, last, hA0)

def W_wd_body.v(-A: Array<U32>, cl: D.Dy, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.yA(cl) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_body(cl, nlit, ndist, out, pos, last)):
  match cl:
    case D.Dy{br, cl_lens, +i, +k, +prev}:
      W_wd_cl.v(A, D.code_ok(cl_lens, 19), br, nlit, ndist, out, pos, last, hA0)

def W_wd_hclen.v(-A: Array<U32>, r: D.Br & U32, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_hclen(r, nlit, ndist, out, pos, last)):
  match r:
    case (br, +hclen):
      Lb.BIND(D.Dy, W.Wz, v => {Wg.yA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s17 => W.wd_body(s17, nlit, ndist, out, pos, last), D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), UP(D.Dy, Wg.yA, D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), Wg.yA(D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), A, Wg.Q.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), hA0), s17 => k17 => W_wd_body.v(A, s17, nlit, ndist, out, pos, last, k17))

def W_wd_hdist.v(-A: Array<U32>, r: D.Br & U32, +nlit: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_hdist(r, nlit, out, pos, last)):
  match r:
    case (br, +hdist):
      Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s18 => W.wd_hclen(s18, nlit, (hdist + 1 : U32), out, pos, last), D.br_bits(4n, br), UP(D.Br & U32, Wg.pA, D.br_bits(4n, br), Wg.bA(br), A, Wg.Q.br_bits(4n, br), hA0), s18 => k18 => W_wd_hclen.v(A, s18, nlit, (hdist + 1 : U32), out, pos, last, k18))

def W_wd_nlit.v(-A: Array<U32>, ok: Bool, br: D.Br, +hlit: U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_nlit(ok, br, hlit, out, pos, last)):
  match ok:
    case True{}:
      Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s19 => W.wd_hdist(s19, (hlit + 257 : U32), out, pos, last), D.br_bits(5n, br), UP(D.Br & U32, Wg.pA, D.br_bits(5n, br), Wg.bA(br), A, Wg.Q.br_bits(5n, br), hA0), s19 => k19 => W_wd_hdist.v(A, s19, (hlit + 257 : U32), out, pos, last, k19))
    case False{}:
      W_bad.v(A, br, out, pos, hA0)

def W_wd_hlit.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wd_hlit(r, out, pos, last)):
  match r:
    case (br, +hlit):
      +h = hlit
      W_wd_nlit.v(A, U32.is_lt(h, 30), br, h, out, pos, last, hA0)

def W_wh_run.v(-A: Array<U32>, stored: Bool, fixed: Bool, br: D.Br, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_run(stored, fixed, br, out, pos, last)):
  match stored, fixed:
    case True{}, +k:
      Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s20 => W.wh_stored(s20, out, pos, last), D.br_bitsx(16n, D.br_align(br)), Lb.BIND(D.Br, D.Br & U32, v => {Wg.bA(v) == A : Array<U32>}, v => {Wg.pA(v) == A : Array<U32>}, s21 => D.br_bitsx(16n, s21), D.br_align(br), UP(D.Br, Wg.bA, D.br_align(br), Wg.bA(br), A, Wg.Q.br_align(br), hA0), s21 => k21 => UP(D.Br & U32, Wg.pA, D.br_bitsx(16n, s21), Wg.bA(s21), A, Wg.Q.br_bitsx(16n, s21), k21)), s20 => k20 => W_wh_stored.v(A, s20, out, pos, last, k20))
    case False{}, True{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PHuf{D.fixed_rich()}, last}, hA0)
    case False{}, False{}:
      Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s22 => W.wd_hlit(s22, out, pos, last), D.br_bits(5n, br), UP(D.Br & U32, Wg.pA, D.br_bits(5n, br), Wg.bA(br), A, Wg.Q.br_bits(5n, br), hA0), s22 => k22 => W_wd_hlit.v(A, s22, out, pos, last, k22))

def W_wh_type.v(-A: Array<U32>, ok: Bool, br: D.Br, out: Array<U32>, +pos: U32, +h: U32, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_type(ok, br, out, pos, h)):
  match ok:
    case True{}:
      W_wh_run.v(A, U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), br, out, pos, U32.is_eq((h .&. 1 : U32), 1), hA0)
    case False{}:
      W_bad.v(A, br, out, pos, hA0)

def W_wh_head.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wh_head(r, out, pos)):
  match r:
    case (br, +hd):
      +h = hd
      W_wh_type.v(A, U32.is_lt(h, 6), br, out, pos, h, hA0)

def W_wc_of.v(-A: Array<U32>, cd: D.Cd, +hA0: {dA(cd) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.wc_of(cd)):
  match cd:
    case D.Cd{st, hs, done}:
      match st:
        case D.Inf{br, out, +cap, +pos, +last}:
          match done:
            case True{}:
              Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PHead{}, last}, hA0)
            case False{}:
              Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PHuf{hs}, last}, hA0)

def W_ws_of.v(-A: Array<U32>, st: D.Inf, +rest: U32, +hA0: {nA(st) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.ws_of(st, rest)):
  match st:
    case D.Inf{br, out, +cap, +pos, +last}:
      W_wh_go.v(A, U32.is_eq(rest, 0), br, out, pos, rest, last, hA0)

def W_sl_head.v(-A: Array<U32>, ok: Bool, br: D.Br, out: Array<U32>, +pos: U32, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.sl_head(ok, br, out, pos)):
  match ok:
    case True{}:
      Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s23 => W.wh_head(s23, out, pos), D.br_bits(3n, br), UP(D.Br & U32, Wg.pA, D.br_bits(3n, br), Wg.bA(br), A, Wg.Q.br_bits(3n, br), hA0), s23 => k23 => W_wh_head.v(A, s23, out, pos, k23))
    case False{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PIn{W.PHead{}}, False{}}, hA0)

def W_sl_keep.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.sl_keep(r, out, pos, ph, last)):
  match r:
    case (br, +bud):
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, ph, last}, hA0)

def W_sl_hd.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, +eof: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.sl_hd(r, out, pos, eof)):
  match r:
    case (br, +bud):
      +b = bud
      W_sl_head.v(A, U32.is_le(D.pick(eof, 1, 1024), b), br, out, pos, hA0)

def W_sl_last.v(-A: Array<U32>, last: Bool, +eof: Bool, r: D.Br & U32, out: Array<U32>, +pos: U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, W.sl_last(last, eof, r, out, pos)):
  match last:
    case True{}:
      W_sl_keep.v(A, r, out, pos, W.PEnd{}, True{}, hA0)
    case False{}:
      W_sl_hd.v(A, r, out, pos, eof, hA0)

def P_wc_run.v(-A: Array<U32>, full: Bool, short: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, P.wc_run(full, short, k, br, out, pos, hs, last)):
  match full, short:
    case True{}, +x:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PFull{W.PHuf{hs}}, last}, hA0)
    case False{}, True{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PIn{W.PHuf{hs}}, last}, hA0)
    case False{}, False{}:
      Lb.BIND(D.Cd, W.Wz, v => {dA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s24 => W.wc_of(s24), Ln.codes(k, br, out, pos, hs, last), Ln_codes.v(A, k, br, out, pos, hs, last, hA0), s24 => k24 => W_wc_of.v(A, s24, k24))

def P_sl_huf.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +lim: U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, P.sl_huf(r, out, pos, hs, last, lim)):
  match r:
    case (br, +bud):
      +b = bud
      +kr = (W.room(pos, lim) / 258 : U32)
      +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
      +k = W.min(kr, ki)
      P_wc_run.v(A, U32.is_eq(kr, 0), U32.is_eq(k, 0), k, br, out, pos, hs, last, hA0)

def P_ws_run.v(-A: Array<U32>, full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, out: Array<U32>, +pos: U32, +last: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, P.ws_run(full, short, m, left, br, out, pos, last)):
  match full, short:
    case True{}, +x:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PFull{W.PSto{left}}, last}, hA0)
    case False{}, True{}:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PIn{W.PSto{left}}, last}, hA0)
    case False{}, False{}:
      Lb.BIND(D.Inf, W.Wz, v => {nA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s25 => W.ws_of(s25, (left - m : U32)), P.st_copy(U32.to_nat((m .&. 3 : U32)), P.st_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last})), Lb.BIND(D.Inf, D.Inf, v => {nA(v) == A : Array<U32>}, v => {nA(v) == A : Array<U32>}, s26 => P.st_copy(U32.to_nat((m .&. 3 : U32)), s26), P.st_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last}), P_st_words.v(A, U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last}, hA0), s26 => k26 => P_st_copy.v(A, U32.to_nat((m .&. 3 : U32)), s26, k26)), s25 => k25 => W_ws_of.v(A, s25, (left - m : U32), k25))

def P_sl_sto.v(-A: Array<U32>, r: D.Br & U32, out: Array<U32>, +pos: U32, +left: U32, +last: Bool, +lim: U32, +eof: Bool, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, P.sl_sto(r, out, pos, left, last, lim, eof)):
  match r:
    case (br, +bud):
      +bb = bud
      +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
      +rr = W.room(pos, lim)
      +m = W.min(W.min(left, rr), a)
      P_ws_run.v(A, U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, out, pos, last, hA0)

def SG_at_stop.v(-A: Array<U32>, br: D.Br, +last: Bool, +stop: U32, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(D.Br & Bool, v => {jA(v) == A : Array<U32>}, SG.at_stop(br, last, stop)):
  match br:
    case D.Br{a, +bp, +n, +buf, +cnt}:
      +p = bp
      +c = cnt
      Lb.RET(D.Br & Bool, v => {jA(v) == A : Array<U32>}, (D.Br{a, p, n, buf, c}, Bool.and(Bool.not(last), U32.is_le(stop, ((p << 3n) - c : U32)))), hA0)

def SG_seg_pre.v(-A: Array<U32>, r: D.Br & Bool, out: Array<U32>, +pos: U32, +last: Bool, +lim: U32, +eof: Bool, +flo: U32, +hA0: {jA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, SG.seg_pre(r, out, pos, last, lim, eof, flo)):
  match r:
    case (br, s):
      match s:
        case True{}:
          Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PFull{W.PHead{}}, last}, hA0)
        case False{}:
          Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s27 => W.sl_last(last, eof, s27, out, pos), W.avail(br, eof), W_avail.v(A, br, eof, hA0), s27 => k27 => W_sl_last.v(A, last, eof, s27, out, pos, k27))

def SG_st_go.v(-A: Array<U32>, r: Array<U32> & U32, +b: U32, +j: U32, +n: U32, out: Array<U32>, +pos: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, SG.st_go(r, b, j, n, out, pos)):
  match r:
    case (a, +x):
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{D.Br{a, (b + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}, out, pos, W.PHead{}, False{}}, hA0)

def SG_start_at.v(-A: Array<U32>, a: Array<U32>, +b: U32, +j: U32, +n: U32, out: Array<U32>, +pos: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, SG.start_at(a, b, j, n, out, pos)):
  Lb.BIND(Array<U32> & U32, W.Wz, v => {Wg.rA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s28 => SG.st_go(s28, b, j, n, out, pos), Words.byte_at(a, b), UP(Array<U32> & U32, Wg.rA, Words.byte_at(a, b), a, A, Wg.Q.byte(a, b), hA0), s28 => k28 => SG_st_go.v(A, s28, b, j, n, out, pos, k28))

def P_seg.v(-A: Array<U32>, fuel: Nat, z: W.Wz, +lim: U32, +eof: Bool, +stop: U32, +hA0: {wA(z) == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, P.seg(fuel, z, lim, eof, stop)):
  match fuel, z:
    case 0n, r:
      Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, r, hA0)
    case 1n+(+p), W.Wz{br, out, +pos, ph, +last}:
      match ph:
        case W.PEnd{}:
          Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PEnd{}, last}, hA0)
        case W.PFull{q}:
          Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PFull{q}, last}, hA0)
        case W.PIn{q}:
          Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{br, out, pos, W.PIn{q}, last}, hA0)
        case W.PHead{}:
          +l = last
          Lb.BIND(W.Wz, W.Wz, v => {wA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s29 => P.seg(p, s29, lim, eof, stop), SG.seg_pre(SG.at_stop(br, l, stop), out, pos, l, lim, eof, 0), Lb.BIND(D.Br & Bool, W.Wz, v => {jA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s30 => SG.seg_pre(s30, out, pos, l, lim, eof, 0), SG.at_stop(br, l, stop), SG_at_stop.v(A, br, l, stop, hA0), s30 => k30 => SG_seg_pre.v(A, s30, out, pos, l, lim, eof, 0, k30)), s29 => k29 => P_seg.v(A, p, s29, lim, eof, stop, k29))
        case W.PHuf{hs}:
          Lb.BIND(W.Wz, W.Wz, v => {wA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s31 => P.seg(p, s31, lim, eof, stop), P.sl_huf(W.avail(br, eof), out, pos, hs, last, lim), Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s32 => P.sl_huf(s32, out, pos, hs, last, lim), W.avail(br, eof), W_avail.v(A, br, eof, hA0), s32 => k32 => P_sl_huf.v(A, s32, out, pos, hs, last, lim, k32)), s31 => k31 => P_seg.v(A, p, s31, lim, eof, stop, k31))
        case W.PSto{+left}:
          Lb.BIND(W.Wz, W.Wz, v => {wA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s33 => P.seg(p, s33, lim, eof, stop), P.sl_sto(W.avail(br, eof), out, pos, left, last, lim, eof), Lb.BIND(D.Br & U32, W.Wz, v => {Wg.pA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, s34 => P.sl_sto(s34, out, pos, left, last, lim, eof), W.avail(br, eof), W_avail.v(A, br, eof, hA0), s34 => k34 => P_sl_sto.v(A, s34, out, pos, left, last, lim, eof, k34)), s33 => k33 => P_seg.v(A, p, s33, lim, eof, stop, k33))

def Rr_at_byte.v(-A: Array<U32>, a: Array<U32>, +p: U32, +n: U32, out: Array<U32>, +pos: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(W.Wz, v => {wA(v) == A : Array<U32>}, Rr.at_byte(a, p, n, out, pos)):
  Lb.RET(W.Wz, v => {wA(v) == A : Array<U32>}, W.Wz{D.Br{a, p, n, 0, 0}, out, pos, W.PEnd{}, True{}}, hA0)

def Rr_hd_scan.v(-A: Array<U32>, r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.hd_scan(r, out, p, pos, n, total, eof)):
  match r:
    case (a, +flg):
      Lb.BIND(W.Wz, Rr.Rd, v => {wA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s35 => Rr.Rd{s35, 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, eof, Rr.RGo{}}, Rr.at_byte(a, p, n, out, pos), Rr_at_byte.v(A, a, p, n, out, pos, hA0), s35 => k35 => Lb.RET(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.Rd{s35, 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, eof, Rr.RGo{}}, k35))

def Rr_hd_hc.v(-A: Array<U32>, r: Array<U32> & Bool, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +hA0: {Wg.mA(r) == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.hd_hc(r, out, p, q, pos, n, total, eof, at)):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          Lb.RET(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, eof, Rr.RGo{}}, hA0)
        case False{}:
          Lb.BIND(W.Wz, Rr.Rd, v => {wA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s36 => Rr.Rd{s36, 0, 0, total, pos, at, eof, Rr.RBadData{}}, Rr.at_byte(a, p, n, out, pos), Rr_at_byte.v(A, a, p, n, out, pos, hA0), s36 => k36 => Lb.RET(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.Rd{s36, 0, 0, total, pos, at, eof, Rr.RBadData{}}, k36))

def Rr_hd_ok.v(-A: Array<U32>, ok: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +hA0: {a == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.hd_ok(ok, a, out, p, q, pos, n, total, eof, at)):
  match ok:
    case True{}:
      Lb.BIND(Array<U32> & Bool, Rr.Rd, v => {Wg.mA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s37 => Rr.hd_hc(s37, out, p, q, pos, n, total, eof, at), Gzh.hcrc_at(a, p, q), UP(Array<U32> & Bool, Wg.mA, Gzh.hcrc_at(a, p, q), a, A, Wg.Q.hcrc_at(a, p, q), hA0), s37 => k37 => Rr_hd_hc.v(A, s37, out, p, q, pos, n, total, eof, at, k37))
    case False{}:
      Lb.BIND(Array<U32> & U32, Rr.Rd, v => {Wg.rA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s38 => Rr.hd_scan(s38, out, p, pos, n, total, eof), Words.byte_at(a, (p + 3 : U32)), UP(Array<U32> & U32, Wg.rA, Words.byte_at(a, (p + 3 : U32)), a, A, Wg.Q.byte(a, (p + 3 : U32)), hA0), s38 => k38 => Rr_hd_scan.v(A, s38, out, p, pos, n, total, eof, k38))

def Rr_hd_fits.v(-A: Array<U32>, r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.hd_fits(r, out, p, pos, n, total, eof, at)):
  match r:
    case (a, +q):
      +qq = q
      Rr_hd_ok.v(A, eof || U32.is_le((qq + 1024 : U32), n) && U32.is_le(p, qq), a, out, p, qq, pos, n, total, eof, at, hA0)

def Rr_hd_magic.v(-A: Array<U32>, r: Array<U32> & Bool, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, +hA0: {Wg.mA(r) == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.hd_magic(r, out, p, pos, n, total, eof, at)):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          Lb.BIND(Array<U32> & U32, Rr.Rd, v => {Wg.rA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s39 => Rr.hd_fits(s39, out, p, pos, n, total, eof, at), Gzh.gz_body_at(a, p, n), UP(Array<U32> & U32, Wg.rA, Gzh.gz_body_at(a, p, n), a, A, Wg.Q.gz_body_at(a, p, n), hA0), s39 => k39 => Rr_hd_fits.v(A, s39, out, p, pos, n, total, eof, at, k39))
        case False{}:
          Lb.BIND(W.Wz, Rr.Rd, v => {wA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s40 => Rr.Rd{s40, 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RBadData{}}, Rr.at_byte(a, p, n, out, pos), Rr_at_byte.v(A, a, p, n, out, pos, hA0), s40 => k40 => Lb.RET(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.Rd{s40, 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RBadData{}}, k40))

def Rr_hd_at.v(-A: Array<U32>, end: Bool, room: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs, +hA0: {a == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.hd_at(end, room, a, out, p, pos, n, total, eof, at, ok)):
  match end, room:
    case True{}, +k:
      Lb.BIND(W.Wz, Rr.Rd, v => {wA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s41 => Rr.Rd{s41, 0, 0, total, pos, at, eof, ok}, Rr.at_byte(a, p, n, out, pos), Rr_at_byte.v(A, a, p, n, out, pos, hA0), s41 => k41 => Lb.RET(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.Rd{s41, 0, 0, total, pos, at, eof, ok}, k41))
    case False{}, True{}:
      Lb.BIND(Array<U32> & Bool, Rr.Rd, v => {Wg.mA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s42 => Rr.hd_magic(s42, out, p, pos, n, total, eof, at), Gzh.magic_at(a, p), UP(Array<U32> & Bool, Wg.mA, Gzh.magic_at(a, p), a, A, Wg.Q.magic_at(a, p), hA0), s42 => k42 => Rr_hd_magic.v(A, s42, out, p, pos, n, total, eof, at, k42))
    case False{}, False{}:
      Lb.BIND(W.Wz, Rr.Rd, v => {wA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s43 => Rr.Rd{s43, 0, 0, total, pos, at, eof, Rr.RIn{}}, Rr.at_byte(a, p, n, out, pos), Rr_at_byte.v(A, a, p, n, out, pos, hA0), s43 => k43 => Lb.RET(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.Rd{s43, 0, 0, total, pos, at, eof, Rr.RIn{}}, k43))

def Rr_st_hdr.v(-A: Array<U32>, z: W.Wz, +total: U32, +eof: Bool, at: Rr.At, ok: Rr.Rs, +hA0: {wA(z) == A : Array<U32>}) -> Lb.VP(Rr.Rd, v => {rA(v) == A : Array<U32>}, Rr.st_hdr(z, total, eof, at, ok)):
  match z:
    case W.Wz{br, out, +pos, ph, +last}:
      match br:
        case D.Br{a, +bp, +n, +buf, +bc}:
          +p = bp
          +nn = n
          Rr_hd_at.v(A, eof && U32.is_eq(p, nn), eof || U32.is_le((p + 4 : U32), nn) && U32.is_le(p, (p + 4 : U32)), a, out, p, pos, nn, total, eof, at, ok, hA0)

def F_b32_hi.v(-A: Array<U32>, r: Array<U32> & U32, +lo: U32, +j: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & U32, v => {Wg.rA(v) == A : Array<U32>}, F.b32_hi(r, lo, j)):
  match r:
    case (a, +hi):
      Lb.RET(Array<U32> & U32, v => {Wg.rA(v) == A : Array<U32>}, (a, (U32.shrn(lo, U32.to_nat(j)) .|. U32.shln((hi << 1n : U32), U32.to_nat((31 - j : U32))) : U32)), hA0)

def F_b32_lo.v(-A: Array<U32>, r: Array<U32> & U32, +q: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & U32, v => {Wg.rA(v) == A : Array<U32>}, F.b32_lo(r, q)):
  match r:
    case (a, +lo):
      Lb.BIND(Array<U32> & U32, Array<U32> & U32, v => {Wg.rA(v) == A : Array<U32>}, v => {Wg.rA(v) == A : Array<U32>}, s44 => F.b32_hi(s44, lo, (q .&. 31 : U32)), Array.get(U32, a, ((q >> 5n) + 1 : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, ((q >> 5n) + 1 : U32)), a, A, Wg.Q.get(a, ((q >> 5n) + 1 : U32)), hA0), s44 => k44 => F_b32_hi.v(A, s44, lo, (q .&. 31 : U32), k44))

def F_bits32.v(-A: Array<U32>, a: Array<U32>, +q: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Array<U32> & U32, v => {Wg.rA(v) == A : Array<U32>}, F.bits32(a, q)):
  Lb.BIND(Array<U32> & U32, Array<U32> & U32, v => {Wg.rA(v) == A : Array<U32>}, v => {Wg.rA(v) == A : Array<U32>}, s45 => F.b32_lo(s45, q), Array.get(U32, a, (q >> 5n : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, (q >> 5n : U32)), a, A, Wg.Q.get(a, (q >> 5n : U32)), hA0), s45 => k45 => F_b32_lo.v(A, s45, q, k45))

def C_sl_put.v(-A: Array<U32>, c: C.Cpy, br: D.Br, +pos: U32, ph: W.Ph, +last: Bool, +bp: U32, +act: U32, +q: U32, +done: Bool, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.sl_put(c, br, pos, ph, last, bp, act, q, done, cs, ms)):
  match c:
    case C.Cpy{src, dst}:
      Lb.RET(C.Gw, v => {gA(v) == A : Array<U32>}, C.Gw{W.Wz{br, dst, C.hist(), ph, last}, act, q, done, Con{C.Ck{src, Rw.blank(), pos, bp, ms}, cs}, []}, hA0)

def C_gr_go.v(-A: Array<U32>, full: Bool, ph: W.Ph, +act: U32, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +q: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.gr_go(full, ph, act, br, o, pos, last, q, cs, ms, l, e)):
  match full:
    case True{}:
      C_sl_put.v(A, C.Cpy{o, Ml.mk_arr(l, e)}, br, pos, ph, last, (q >> 3n : U32), act, q, False{}, cs, ms, hA0)
    case False{}:
      Lb.RET(C.Gw, v => {gA(v) == A : Array<U32>}, C.Gw{W.Wz{br, o, pos, ph, last}, act, q, U32.is_eq(act, 0), cs, ms}, hA0)

def C_gr_go0.v(-A: Array<U32>, r: W.Ph & U32, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +q: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.gr_go0(r, br, o, pos, last, q, cs, ms, l, e)):
  match r:
    case (ph, +act):
      C_gr_go.v(A, U32.is_eq(act, 1), ph, act, br, o, pos, last, q, cs, ms, l, e, hA0)

def C_gr_bits.v(-A: Array<U32>, r: Array<U32> & U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +q: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.gr_bits(r, bp, n, buf, cnt, o, pos, ph, last, q, cs, ms, l, e)):
  match r:
    case (a, +v):
      C_gr_go0.v(A, C.gr_ph(ph, U32.is_ne((v .&. 7 : U32), 4)), D.Br{a, bp, n, buf, cnt}, o, pos, last, q, cs, ms, l, e, hA0)

def C_mb_no.v(-A: Array<U32>, a: Array<U32>, +e: U32, +n: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +hA0: {a == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.mb_no(a, e, n, o, pos, cs, ms)):
  Lb.RET(C.Gw, v => {gA(v) == A : Array<U32>}, C.Gw{W.Wz{D.Br{a, e, n, 0, 0}, o, pos, W.PEnd{}, True{}}, 0, (e << 3n : U32), True{}, cs, ms}, hA0)

def C_mb_ok.v(-A: Array<U32>, ok: Bool, a: Array<U32>, +e: U32, +q: U32, +n: U32, +end: Bool, +crc: U32, +size: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +hA0: {a == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.mb_ok(ok, a, e, q, n, end, crc, size, o, pos, cs, ms)):
  match ok:
    case True{}:
      Lb.RET(C.Gw, v => {gA(v) == A : Array<U32>}, C.Gw{W.Wz{D.Br{a, q, n, 0, 0}, o, pos, C.mb_ph(end), False{}}, 3, (q << 3n : U32), end, cs, Con{C.Mk{pos, crc, size}, ms}}, hA0)
    case False{}:
      C_mb_no.v(A, a, e, n, o, pos, cs, ms, hA0)

def C_mb_rd.v(-A: Array<U32>, r: Rr.Rd, +e: U32, +stop: U32, +crc: U32, +size: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +hA0: {rA(r) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.mb_rd(r, e, stop, crc, size, cs, ms)):
  match r:
    case Rr.Rd{W.Wz{D.Br{a, +q, +n, +buf, +cnt}, o, +pos, ph, +last}, +c, +k, +total, +from, at, +eof, st}:
      C_mb_ok.v(A, C.in_data(at), a, e, q, n, U32.is_le(stop, ((e + 8) << 3n : U32)), crc, size, o, pos, cs, ms, hA0)

def C_mb_size.v(-A: Array<U32>, r: Array<U32> & U32, +e: U32, +n: U32, +stop: U32, +crc: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.mb_size(r, e, n, stop, crc, o, pos, cs, ms)):
  match r:
    case (a, +size):
      Lb.BIND(Rr.Rd, C.Gw, v => {rA(v) == A : Array<U32>}, v => {gA(v) == A : Array<U32>}, s46 => C.mb_rd(s46, e, stop, crc, size, cs, ms), Rr.st_hdr(Rr.at_byte(a, (e + 8 : U32), n, o, pos), 0, False{}, Rr.AHdr{}, Rr.RDone{}), Lb.BIND(W.Wz, Rr.Rd, v => {wA(v) == A : Array<U32>}, v => {rA(v) == A : Array<U32>}, s47 => Rr.st_hdr(s47, 0, False{}, Rr.AHdr{}, Rr.RDone{}), Rr.at_byte(a, (e + 8 : U32), n, o, pos), Rr_at_byte.v(A, a, (e + 8 : U32), n, o, pos, hA0), s47 => k47 => Rr_st_hdr.v(A, s47, 0, False{}, Rr.AHdr{}, Rr.RDone{}, k47)), s46 => k46 => C_mb_rd.v(A, s46, e, stop, crc, size, cs, ms, k46))

def C_mb_crc.v(-A: Array<U32>, r: Array<U32> & U32, +e: U32, +n: U32, +stop: U32, o: Array<U32>, +pos: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.mb_crc(r, e, n, stop, o, pos, cs, ms)):
  match r:
    case (a, +crc):
      Lb.BIND(Array<U32> & U32, C.Gw, v => {Wg.rA(v) == A : Array<U32>}, v => {gA(v) == A : Array<U32>}, s48 => C.mb_size(s48, e, n, stop, crc, o, pos, cs, ms), Words.le32_at(a, (e + 4 : U32)), UP(Array<U32> & U32, Wg.rA, Words.le32_at(a, (e + 4 : U32)), a, A, Wg.Q.le32(a, (e + 4 : U32)), hA0), s48 => k48 => C_mb_size.v(A, s48, e, n, stop, crc, o, pos, cs, ms, k48))

def C_gr_at.v(-A: Array<U32>, r: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +stop: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.gr_at(r, br, o, pos, last, stop, cs, ms, l, e)):
  match r:
    case (ph, end):
      match end, br:
        case True{}, D.Br{a, +bp, +n, +buf, +cnt}:
          +p = (bp - (cnt >> 3n) : U32)
          Lb.BIND(Array<U32> & U32, C.Gw, v => {Wg.rA(v) == A : Array<U32>}, v => {gA(v) == A : Array<U32>}, s49 => C.mb_crc(s49, p, n, stop, o, pos, cs, ms), Words.le32_at(a, p), UP(Array<U32> & U32, Wg.rA, Words.le32_at(a, p), a, A, Wg.Q.le32(a, p), hA0), s49 => k49 => C_mb_crc.v(A, s49, p, n, stop, o, pos, cs, ms, k49))
        case False{}, D.Br{a, +bp, +n, +buf, +cnt}:
          +q = ((bp << 3n) - cnt : U32)
          Lb.BIND(Array<U32> & U32, C.Gw, v => {Wg.rA(v) == A : Array<U32>}, v => {gA(v) == A : Array<U32>}, s50 => C.gr_bits(s50, bp, n, buf, cnt, o, pos, ph, last, q, cs, ms, l, e), F.bits32(a, q), F_bits32.v(A, a, q, hA0), s50 => k50 => C_gr_bits.v(A, s50, bp, n, buf, cnt, o, pos, ph, last, q, cs, ms, l, e, k50))

def C_gr_of.v(-A: Array<U32>, x: W.Wz, +stop: U32, cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +l: Nat, +e: Nat, +hA0: {wA(x) == A : Array<U32>}) -> Lb.VP(C.Gw, v => {gA(v) == A : Array<U32>}, C.gr_of(x, stop, cs, ms, l, e)):
  match x:
    case W.Wz{br, o, +pos, ph, +last}:
      C_gr_at.v(A, C.is_end(ph), br, o, pos, last, stop, cs, ms, l, e, hA0)

def C_seg_gr.v(-A: Array<U32>, g: Nat, +n: U32, x: C.Gw, +stop: U32, +room: U32, full: Bool, +l: Nat, +e: Nat, +hA0: {gA(x) == A : Array<U32>}) -> Lb.VP(C.Ge, v => {eA(v) == A : Array<U32>}, C.seg_gr(g, n, x, stop, room, full, l, e)):
  match g, x:
    case 0n, C.Gw{x, +act, +q, done, cs, ms}:
      Lb.RET(C.Ge, v => {eA(v) == A : Array<U32>}, C.Ge{x, cs, ms}, hA0)
    case 1n+(+p), C.Gw{x, +act, +q, done, cs, ms}:
      match done, full:
        case True{}, +f:
          Lb.RET(C.Ge, v => {eA(v) == A : Array<U32>}, C.Ge{x, cs, ms}, hA0)
        case False{}, True{}:
          Lb.RET(C.Ge, v => {eA(v) == A : Array<U32>}, C.Ge{x, cs, ms}, hA0)
        case False{}, False{}:
          +s = D.pick(U32.is_eq(act, 2), (q + 1 : U32), stop)
          +m = (room - D.pick(U32.is_eq(act, 1), 1, 0) : U32)
          Lb.BIND(C.Gw, C.Ge, v => {gA(v) == A : Array<U32>}, v => {eA(v) == A : Array<U32>}, s51 => C.seg_gr(p, n, s51, stop, m, U32.is_eq(m, 0), l, e), C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), x, C.pl_lim(e), False{}, s), stop, cs, ms, l, e), Lb.BIND(W.Wz, C.Gw, v => {wA(v) == A : Array<U32>}, v => {gA(v) == A : Array<U32>}, s52 => C.gr_of(s52, stop, cs, ms, l, e), P.seg(Rr.fuel(n, C.pl_lim(e)), x, C.pl_lim(e), False{}, s), P_seg.v(A, Rr.fuel(n, C.pl_lim(e)), x, C.pl_lim(e), False{}, s, hA0), s52 => k52 => C_gr_of.v(A, s52, stop, cs, ms, l, e, k52)), s51 => k51 => C_seg_gr.v(A, p, n, s51, stop, m, U32.is_eq(m, 0), l, e, k51))

def C_unview.v(-A: Array<U32>, x: C.Ge, +hA0: {eA(x) == A : Array<U32>}) -> Lb.VP(Array<U32> & C.Xs, v => {uA(v) == A : Array<U32>}, C.unview(x)):
  match x:
    case C.Ge{W.Wz{D.Br{a, +bp, +n, +buf, +cnt}, o, +pos, ph, +last}, cs, ms}:
      Lb.RET(Array<U32> & C.Xs, v => {uA(v) == A : Array<U32>}, (a, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), cs, ms}), hA0)

def F_pr_of.v(-A: Array<U32>, r: Array<U32> & U32, a: Array<U32>, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Pr, v => {pA(v) == A : Array<U32>}, F.pr_of(r, a)):
  match r:
    case (t, +s):
      Lb.RET(F.Pr, v => {pA(v) == A : Array<U32>}, F.Pr{a, t, U32.is_eq(s, 128)}, hA0)

def F_pre_go.v(-A: Array<U32>, r: Array<U32> & U32, t: Array<U32>, +k: U32, +w: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Pr, v => {pA(v) == A : Array<U32>}, F.pre_go(r, t, k, w)):
  match r:
    case (a, +y):
      +k1 = D.pick(U32.is_lt(10, k), 10, k)
      +w1 = F.low3(w, k1)
      +w2 = F.low3(y, (k - k1 : U32))
      F_pr_of.v(A, F.kr_at(F.kr_at(F.kr_at(F.kr_at(F.kr_at(F.kr_at((t, 0), w1), (w1 >> 12n : U32)), (w1 >> 24n : U32)), w2), (w2 >> 12n : U32)), (w2 >> 24n : U32)), a, hA0)

def F_pre_w.v(-A: Array<U32>, r: Array<U32> & U32, t: Array<U32>, +q: U32, +k: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Pr, v => {pA(v) == A : Array<U32>}, F.pre_w(r, t, q, k)):
  match r:
    case (a, +w):
      Lb.BIND(Array<U32> & U32, F.Pr, v => {Wg.rA(v) == A : Array<U32>}, v => {pA(v) == A : Array<U32>}, s53 => F.pre_go(s53, t, k, w), F.bits32(a, (q + 47 : U32)), F_bits32.v(A, a, (q + 47 : U32), hA0), s53 => k53 => F_pre_go.v(A, s53, t, k, w, k53))

def F_pre_k.v(-A: Array<U32>, r: Array<U32> & U32, t: Array<U32>, +q: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Pr, v => {pA(v) == A : Array<U32>}, F.pre_k(r, t, q)):
  match r:
    case (a, +v):
      Lb.BIND(Array<U32> & U32, F.Pr, v => {Wg.rA(v) == A : Array<U32>}, v => {pA(v) == A : Array<U32>}, s54 => F.pre_w(s54, t, q, (((v >> 13n) .&. 15) + 4 : U32)), F.bits32(a, (q + 17 : U32)), F_bits32.v(A, a, (q + 17 : U32), hA0), s54 => k54 => F_pre_w.v(A, s54, t, q, (((v >> 13n) .&. 15) + 4 : U32), k54))

def F_pre_ok.v(-A: Array<U32>, a: Array<U32>, t: Array<U32>, +q: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Pr, v => {pA(v) == A : Array<U32>}, F.pre_ok(a, t, q)):
  Lb.BIND(Array<U32> & U32, F.Pr, v => {Wg.rA(v) == A : Array<U32>}, v => {pA(v) == A : Array<U32>}, s55 => F.pre_k(s55, t, q), F.bits32(a, q), F_bits32.v(A, a, q, hA0), s55 => k55 => F_pre_k.v(A, s55, t, q, k55))

def F_ct_end.v(-A: Array<U32>, r: Array<U32> & U32, br: D.Br, +lit: Bool, +dst: Bool, +h: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_end(r, br, lit, dst)):
  match r, br:
    case (lens, +eob), D.Br{a, +pos, +n, +buf, +cnt}:
      Lb.RET(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_end((lens, eob), D.Br{a, pos, n, buf, cnt}, lit, dst), h)


def F_ct_dst.v(-A: Array<U32>, s: F.Ks, br: D.Br, +lit: Bool, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_dst(s, br, lit)):
  match s:
    case F.Ks{lens, +sum, +some}:
      F_ct_end.v(A, Array.get(U32, lens, 256), br, lit, U32.is_eq(sum, 32768) || U32.is_lt(some, 2), hA0)

def F_ct_lit.v(-A: Array<U32>, s: F.Ks, br: D.Br, +nlit: U32, +ndist: U32, +hA0: {Wg.bA(br) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_lit(s, br, nlit, ndist)):
  match s:
    case F.Ks{lens, +sum, +some}:
      F_ct_dst.v(A, F.ks_loop(U32.to_nat(ndist), F.Ks{lens, 0, 0}, nlit), br, U32.is_eq(sum, 32768), hA0)

def F_ct_lens.v(-A: Array<U32>, dy: D.Dl, +nlit: U32, +ndist: U32, +hA0: {Wg.lA(dy) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_lens(dy, nlit, ndist)):
  match dy:
    case D.Dl{y, h, +more}:
      match y:
        case D.Dy{br, lens, +i, +n, +prev}:
          F_ct_lit.v(A, F.ks_loop(U32.to_nat(nlit), F.Ks{lens, 0, 0}, 0), br, nlit, ndist, hA0)

def F_ct_body.v(-A: Array<U32>, cl: D.Dy, +nlit: U32, +ndist: U32, +hA0: {Wg.yA(cl) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_body(cl, nlit, ndist)):
  match cl:
    case D.Dy{br, cl_lens, +i, +k, +prev}:
      +total = (nlit + ndist : U32)
      Lb.BIND(D.Dl, Array<U32> & Bool, v => {Wg.lA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s56 => F.ct_lens(s56, nlit, ndist), D.rl_loop(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), UP(D.Dl, Wg.lA, D.rl_loop(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), Wg.lA(D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), A, Wg.Q.rl_loop(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), hA0), s56 => k56 => F_ct_lens.v(A, s56, nlit, ndist, k56))

def F_ct_hclen.v(-A: Array<U32>, r: D.Br & U32, +nlit: U32, +ndist: U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_hclen(r, nlit, ndist)):
  match r:
    case (br, +hclen):
      Lb.BIND(D.Dy, Array<U32> & Bool, v => {Wg.yA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s57 => F.ct_body(s57, nlit, ndist), D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), UP(D.Dy, Wg.yA, D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), Wg.yA(D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), A, Wg.Q.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), hA0), s57 => k57 => F_ct_body.v(A, s57, nlit, ndist, k57))

def F_ct_hdist.v(-A: Array<U32>, r: D.Br & U32, +nlit: U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_hdist(r, nlit)):
  match r:
    case (br, +hdist):
      Lb.BIND(D.Br & U32, Array<U32> & Bool, v => {Wg.pA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s58 => F.ct_hclen(s58, nlit, (hdist + 1 : U32)), D.br_bits(4n, br), UP(D.Br & U32, Wg.pA, D.br_bits(4n, br), Wg.bA(br), A, Wg.Q.br_bits(4n, br), hA0), s58 => k58 => F_ct_hclen.v(A, s58, nlit, (hdist + 1 : U32), k58))

def F_ct_hlit.v(-A: Array<U32>, r: D.Br & U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_hlit(r)):
  match r:
    case (br, +hlit):
      Lb.BIND(D.Br & U32, Array<U32> & Bool, v => {Wg.pA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s59 => F.ct_hdist(s59, (hlit + 257 : U32)), D.br_bits(5n, br), UP(D.Br & U32, Wg.pA, D.br_bits(5n, br), Wg.bA(br), A, Wg.Q.br_bits(5n, br), hA0), s59 => k59 => F_ct_hdist.v(A, s59, (hlit + 257 : U32), k59))

def F_ct_hd.v(-A: Array<U32>, r: D.Br & U32, +hA0: {Wg.pA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_hd(r)):
  match r:
    case (br, +hd):
      Lb.BIND(D.Br & U32, Array<U32> & Bool, v => {Wg.pA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s60 => F.ct_hlit(s60), D.br_bits(5n, br), UP(D.Br & U32, Wg.pA, D.br_bits(5n, br), Wg.bA(br), A, Wg.Q.br_bits(5n, br), hA0), s60 => k60 => F_ct_hlit.v(A, s60, k60))

def F_ct_at.v(-A: Array<U32>, r: Array<U32> & U32, +q: U32, +n: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.ct_at(r, q, n)):
  match r:
    case (a, +x):
      +j = (q .&. 7 : U32)
      Lb.BIND(D.Br & U32, Array<U32> & Bool, v => {Wg.pA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s61 => F.ct_hd(s61), D.br_bits(3n, D.Br{a, ((q >> 3n) + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}), UP(D.Br & U32, Wg.pA, D.br_bits(3n, D.Br{a, ((q >> 3n) + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}), Wg.bA(D.Br{a, ((q >> 3n) + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}), A, Wg.Q.br_bits(3n, D.Br{a, ((q >> 3n) + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}), hA0), s61 => k61 => F_ct_hd.v(A, s61, k61))

def F_codes_ok.v(-A: Array<U32>, a: Array<U32>, +q: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(Array<U32> & Bool, v => {Wg.mA(v) == A : Array<U32>}, F.codes_ok(a, q, n)):
  Lb.BIND(Array<U32> & U32, Array<U32> & Bool, v => {Wg.rA(v) == A : Array<U32>}, v => {Wg.mA(v) == A : Array<U32>}, s62 => F.ct_at(s62, q, n), Words.byte_at(a, (q >> 3n : U32)), UP(Array<U32> & U32, Wg.rA, Words.byte_at(a, (q >> 3n : U32)), a, A, Wg.Q.byte(a, (q >> 3n : U32)), hA0), s62 => k62 => F_ct_at.v(A, s62, q, n, k62))

def F_sc_full.v(-A: Array<U32>, r: Array<U32> & Bool, t: Array<U32>, +q: U32, +m: U32, +hA0: {Wg.mA(r) == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_full(r, t, q, m)):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, F.Sc{a, t, q, m, q, True{}}, hA0)
        case False{}:
          Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, F.Sc{a, t, (q + 1 : U32), (m >> 1n : U32), F.none(), False{}}, hA0)

def F_sc_ok.v(-A: Array<U32>, ok: Bool, a: Array<U32>, t: Array<U32>, +q: U32, +m: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_ok(ok, a, t, q, m, n)):
  match ok:
    case True{}:
      Lb.BIND(Array<U32> & Bool, F.Sc, v => {Wg.mA(v) == A : Array<U32>}, v => {cA(v) == A : Array<U32>}, s63 => F.sc_full(s63, t, q, m), F.codes_ok(a, q, n), F_codes_ok.v(A, a, q, n, hA0), s63 => k63 => F_sc_full.v(A, s63, t, q, m, k63))
    case False{}:
      Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, F.Sc{a, t, (q + 1 : U32), (m >> 1n : U32), F.none(), False{}}, hA0)

def F_sc_pre.v(-A: Array<U32>, r: F.Pr, +q: U32, +m: U32, +n: U32, +hA0: {pA(r) == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_pre(r, q, m, n)):
  match r:
    case F.Pr{a, t, +ok}:
      F_sc_ok.v(A, ok, a, t, q, m, n, hA0)

def F_sc_w2.v(-A: Array<U32>, r: Array<U32> & U32, t: Array<U32>, +q: U32, +v: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_w2(r, t, q, v)):
  match r:
    case (a, +w):
      +m = F.mask(v, w)
      Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, F.Sc{a, t, D.pick(U32.is_eq(m, 0), (q + 32 : U32), q), m, F.none(), False{}}, hA0)

def F_sc_w1.v(-A: Array<U32>, r: Array<U32> & U32, t: Array<U32>, +q: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_w1(r, t, q)):
  match r:
    case (a, +v):
      Lb.BIND(Array<U32> & U32, F.Sc, v => {Wg.rA(v) == A : Array<U32>}, v => {cA(v) == A : Array<U32>}, s64 => F.sc_w2(s64, t, q, v), Array.get(U32, a, ((q >> 5n) + 1 : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, ((q >> 5n) + 1 : U32)), a, A, Wg.Q.get(a, ((q >> 5n) + 1 : U32)), hA0), s64 => k64 => F_sc_w2.v(A, s64, t, q, v, k64))

def F_sc_word.v(-A: Array<U32>, end: Bool, a: Array<U32>, t: Array<U32>, +q: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_word(end, a, t, q)):
  match end:
    case True{}:
      Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, F.Sc{a, t, q, 0, F.none(), True{}}, hA0)
    case False{}:
      Lb.BIND(Array<U32> & U32, F.Sc, v => {Wg.rA(v) == A : Array<U32>}, v => {cA(v) == A : Array<U32>}, s65 => F.sc_w1(s65, t, q), Array.get(U32, a, (q >> 5n : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, (q >> 5n : U32)), a, A, Wg.Q.get(a, (q >> 5n : U32)), hA0), s65 => k65 => F_sc_w1.v(A, s65, t, q, k65))

def F_sc_cand.v(-A: Array<U32>, +z: Nat, a: Array<U32>, t: Array<U32>, +q: U32, +m: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_cand(z, a, t, q, m, n)):
  +p = (q + U32.from_nat(z) : U32)
  Lb.BIND(F.Pr, F.Sc, v => {pA(v) == A : Array<U32>}, v => {cA(v) == A : Array<U32>}, s66 => F.sc_pre(s66, p, U32.shrn(m, z), n), F.pre_ok(a, t, p), F_pre_ok.v(A, a, t, p, hA0), s66 => k66 => F_sc_pre.v(A, s66, p, U32.shrn(m, z), n, k66))

def F_sc_step.v(-A: Array<U32>, zero: Bool, a: Array<U32>, t: Array<U32>, +q: U32, +m: U32, +end: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_step(zero, a, t, q, m, end, n)):
  match zero:
    case True{}:
      +q2 = (((q + 31) >> 5n) << 5n : U32)
      F_sc_word.v(A, U32.is_le(end, q2), a, t, q2, hA0)
    case False{}:
      F_sc_cand.v(A, U32.ctz(m), a, t, q, m, n, hA0)

def F_sc_loop.v(-A: Array<U32>, fuel: Nat, st: F.Sc, +end: U32, +n: U32, +hA0: {cA(st) == A : Array<U32>}) -> Lb.VP(F.Sc, v => {cA(v) == A : Array<U32>}, F.sc_loop(fuel, st, end, n)):
  match fuel, st:
    case 0n, r:
      Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, r, hA0)
    case 1n+(+p), F.Sc{a, t, +q, +m, +key, done}:
      match done:
        case True{}:
          Lb.RET(F.Sc, v => {cA(v) == A : Array<U32>}, F.Sc{a, t, q, m, key, True{}}, hA0)
        case False{}:
          Lb.BIND(F.Sc, F.Sc, v => {cA(v) == A : Array<U32>}, v => {cA(v) == A : Array<U32>}, s67 => F.sc_loop(p, s67, end, n), F.sc_step(U32.is_eq(m, 0), a, t, q, m, end, n), F_sc_step.v(A, U32.is_eq(m, 0), a, t, q, m, end, n, hA0), s67 => k67 => F_sc_loop.v(A, p, s67, end, n, k67))

def F_sc_fin.v(-A: Array<U32>, st: F.Sc, +hA0: {cA(st) == A : Array<U32>}) -> Lb.VP(F.Fd, v => {kA(v) == A : Array<U32>}, F.sc_fin(st)):
  match st:
    case F.Sc{a, t, +q, +m, +key, +done}:
      Lb.RET(F.Fd, v => {kA(v) == A : Array<U32>}, F.Fd{a, key}, hA0)

def F_hd_ok.v(-A: Array<U32>, r: Array<U32> & Bool, +w: U32, +q: U32, +n: U32, +hA0: {Wg.mA(r) == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_ok(r, w, q, n)):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, F.Hd{a, w, (q << 3n : U32), True{}}, hA0)
        case False{}:
          Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, F.Hd{a, w, F.none(), False{}}, hA0)

def F_hd_fit.v(-A: Array<U32>, fit: Bool, a: Array<U32>, +w: U32, +p: U32, +q: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_fit(fit, a, w, p, q, n)):
  match fit:
    case True{}:
      Lb.BIND(Array<U32> & Bool, F.Hd, v => {Wg.mA(v) == A : Array<U32>}, v => {hA(v) == A : Array<U32>}, s68 => F.hd_ok(s68, w, q, n), Gzh.hcrc_at(a, p, q), UP(Array<U32> & Bool, Wg.mA, Gzh.hcrc_at(a, p, q), a, A, Wg.Q.hcrc_at(a, p, q), hA0), s68 => k68 => F_hd_ok.v(A, s68, w, q, n, k68))
    case False{}:
      Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, F.Hd{a, w, F.none(), False{}}, hA0)

def F_hd_body.v(-A: Array<U32>, r: Array<U32> & U32, +w: U32, +p: U32, +n: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_body(r, w, p, n)):
  match r:
    case (a, +q):
      F_hd_fit.v(A, U32.is_le((q + 1024 : U32), n) && U32.is_lt(p, q), a, w, p, q, n, hA0)

def F_hd_magic.v(-A: Array<U32>, r: Array<U32> & Bool, +w: U32, +p: U32, +n: U32, +hA0: {Wg.mA(r) == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_magic(r, w, p, n)):
  match r:
    case (a, ok):
      match ok:
        case True{}:
          Lb.BIND(Array<U32> & U32, F.Hd, v => {Wg.rA(v) == A : Array<U32>}, v => {hA(v) == A : Array<U32>}, s69 => F.hd_body(s69, w, p, n), Gzh.gz_body_at(a, p, n), UP(Array<U32> & U32, Wg.rA, Gzh.gz_body_at(a, p, n), a, A, Wg.Q.gz_body_at(a, p, n), hA0), s69 => k69 => F_hd_body.v(A, s69, w, p, n, k69))
        case False{}:
          Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, F.Hd{a, w, F.none(), False{}}, hA0)

def F_hd_try.v(-A: Array<U32>, some: Bool, a: Array<U32>, +w: U32, +i: U32, +h: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_try(some, a, w, i, h, n)):
  match some:
    case True{}:
      +p = ((i << 2n) + (U32.from_nat(U32.ctz(h)) >> 3n) : U32)
      Lb.BIND(Array<U32> & Bool, F.Hd, v => {Wg.mA(v) == A : Array<U32>}, v => {hA(v) == A : Array<U32>}, s70 => F.hd_magic(s70, w, p, n), Gzh.magic_at(a, p), UP(Array<U32> & Bool, Wg.mA, Gzh.magic_at(a, p), a, A, Wg.Q.magic_at(a, p), hA0), s70 => k70 => F_hd_magic.v(A, s70, w, p, n, k70))
    case False{}:
      Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, F.Hd{a, w, F.none(), False{}}, hA0)

def F_hd_step.v(-A: Array<U32>, r: Array<U32> & U32, +v: U32, +i: U32, +n: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_step(r, v, i, n)):
  match r:
    case (a, +w):
      +h = F.hdrs(v, w)
      F_hd_try.v(A, U32.is_ne(h, 0), a, w, i, h, n, hA0)

def F_hd_loop.v(-A: Array<U32>, k: Nat, st: F.Hd, +i: U32, +n: U32, +hA0: {hA(st) == A : Array<U32>}) -> Lb.VP(F.Hd, v => {hA(v) == A : Array<U32>}, F.hd_loop(k, st, i, n)):
  match k, st:
    case 0n, r:
      Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, r, hA0)
    case 1n+(+p), F.Hd{a, +v, +key, done}:
      match done:
        case True{}:
          Lb.RET(F.Hd, v => {hA(v) == A : Array<U32>}, F.Hd{a, v, key, True{}}, hA0)
        case False{}:
          Lb.BIND(F.Hd, F.Hd, v => {hA(v) == A : Array<U32>}, v => {hA(v) == A : Array<U32>}, s71 => F.hd_loop(p, s71, (i + 1 : U32), n), F.hd_step(Array.get(U32, a, (i + 1 : U32)), v, i, n), Lb.BIND(Array<U32> & U32, F.Hd, v => {Wg.rA(v) == A : Array<U32>}, v => {hA(v) == A : Array<U32>}, s72 => F.hd_step(s72, v, i, n), Array.get(U32, a, (i + 1 : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, (i + 1 : U32)), a, A, Wg.Q.get(a, (i + 1 : U32)), hA0), s72 => k72 => F_hd_step.v(A, s72, v, i, n, k72)), s71 => k71 => F_hd_loop.v(A, p, s71, (i + 1 : U32), n, k71))

def F_hd_fin.v(-A: Array<U32>, h: F.Hd, +key: U32, +hA0: {hA(h) == A : Array<U32>}) -> Lb.VP(F.Fd, v => {kA(v) == A : Array<U32>}, F.hd_fin(h, key)):
  match h:
    case F.Hd{a, +v, +k, +done}:
      Lb.RET(F.Fd, v => {kA(v) == A : Array<U32>}, F.Fd{a, D.pick(done, k, key)}, hA0)

def F_hd_first.v(-A: Array<U32>, r: Array<U32> & U32, +from: U32, +to: U32, +n: U32, +key: U32, +hA0: {Wg.rA(r) == A : Array<U32>}) -> Lb.VP(F.Fd, v => {kA(v) == A : Array<U32>}, F.hd_first(r, from, to, n, key)):
  match r:
    case (a, +v):
      Lb.BIND(F.Hd, F.Fd, v => {hA(v) == A : Array<U32>}, v => {kA(v) == A : Array<U32>}, s73 => F.hd_fin(s73, key), F.hd_loop(U32.to_nat((((to + 31) >> 5n) - (from >> 5n) : U32)), F.Hd{a, v, F.none(), False{}}, (from >> 5n : U32), n), F_hd_loop.v(A, U32.to_nat((((to + 31) >> 5n) - (from >> 5n) : U32)), F.Hd{a, v, F.none(), False{}}, (from >> 5n : U32), n, hA0), s73 => k73 => F_hd_fin.v(A, s73, key, k73))

def F_with_hd.v(-A: Array<U32>, f: F.Fd, +from: U32, +end: U32, +n: U32, +hA0: {kA(f) == A : Array<U32>}) -> Lb.VP(F.Fd, v => {kA(v) == A : Array<U32>}, F.with_hd(f, from, end, n)):
  match f:
    case F.Fd{a, +key}:
      Lb.BIND(Array<U32> & U32, F.Fd, v => {Wg.rA(v) == A : Array<U32>}, v => {kA(v) == A : Array<U32>}, s74 => F.hd_first(s74, from, D.pick(U32.is_lt(key, end), key, end), n, key), Array.get(U32, a, (from >> 5n : U32)), UP(Array<U32> & U32, Wg.rA, Array.get(U32, a, (from >> 5n : U32)), a, A, Wg.Q.get(a, (from >> 5n : U32)), hA0), s74 => k74 => F_hd_first.v(A, s74, from, D.pick(U32.is_lt(key, end), key, end), n, key, k74))

def F_find.v(-A: Array<U32>, a: Array<U32>, +from: U32, +end: U32, +n: U32, +hA0: {a == A : Array<U32>}) -> Lb.VP(F.Fd, v => {kA(v) == A : Array<U32>}, F.find(a, from, end, n)):
  Lb.BIND(F.Fd, F.Fd, v => {kA(v) == A : Array<U32>}, v => {kA(v) == A : Array<U32>}, s75 => F.with_hd(s75, from, end, n), F.sc_fin(F.sc_loop(U32.to_nat((2 * (end - from) + 64 : U32)), F.sc_word(U32.is_le(end, from), a, F.kr_tab(), from), end, n)), Lb.BIND(F.Sc, F.Fd, v => {cA(v) == A : Array<U32>}, v => {kA(v) == A : Array<U32>}, s76 => F.sc_fin(s76), F.sc_loop(U32.to_nat((2 * (end - from) + 64 : U32)), F.sc_word(U32.is_le(end, from), a, F.kr_tab(), from), end, n), Lb.BIND(F.Sc, F.Sc, v => {cA(v) == A : Array<U32>}, v => {cA(v) == A : Array<U32>}, s77 => F.sc_loop(U32.to_nat((2 * (end - from) + 64 : U32)), s77, end, n), F.sc_word(U32.is_le(end, from), a, F.kr_tab(), from), F_sc_word.v(A, U32.is_le(end, from), a, F.kr_tab(), from, hA0), s77 => k77 => F_sc_loop.v(A, U32.to_nat((2 * (end - from) + 64 : U32)), s77, end, n, k77)), s76 => k76 => F_sc_fin.v(A, s76, k76)), s75 => k75 => F_with_hd.v(A, s75, from, end, n, k75))

# A region's view
# ---------------

# a view's fields
type VQ<-A: Array<U32>, -n: U32, -inb: U32, -eof: Bool, -stop: U32, -a: Array<U32>, -n2: U32, -inb2: U32, -eof2: Bool, -stop2: U32> is Data:
  VQ{qa: {a == A : Array<U32>}, qn: {n2 == n : U32}, qi: {inb2 == inb : U32}, qe: {eof2 == eof : Bool}, qs: {stop2 == stop : U32}}

# a region over that view
def SV(-A: Array<U32>, -n: U32, -inb: U32, -eof: Bool, -stop: U32, s: C.Sx) -> Data:
  match s:
    case C.SNone{C.Vw{a, n2, inb2, eof2, stop2}}:
      VQ<A, n, inb, eof, stop, a, n2, inb2, eof2, stop2>
    case C.SOn{stop2}:
      {True{} == False{} : Bool}
    case C.SGot{C.Vw{a, n2, inb2, eof2, stop2}, x, key}:
      VQ<A, n, inb, eof, stop, a, n2, inb2, eof2, stop2>

def sxif(-A: Array<U32>, ok: Bool, a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +stop: U32, x: C.Xs, +key: U32, +h: {a == A : Array<U32>}) -> Lb.VP(C.Sx, s => SV(A, n, inb, eof, stop, s), C.sx_if(ok, C.Vw{a, n, inb, eof, stop}, x, key)):
  match ok:
    case True{}:
      Lb.RET(C.Sx, s => SV(A, n, inb, eof, stop, s), C.SGot{C.Vw{a, n, inb, eof, stop}, x, key}, VQ{h, {==}, {==}, {==}, {==}})
    case False{}:
      Lb.RET(C.Sx, s => SV(A, n, inb, eof, stop, s), C.SNone{C.Vw{a, n, inb, eof, stop}}, VQ{h, {==}, {==}, {==}, {==}})

def sxfit(-A: Array<U32>, r: List<&1, C.Ck> & Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, t: Array<U32>, +ms: List<&2, C.Mk>, a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +stop: U32, +key: U32, +lim: U32, +h: {a == A : Array<U32>}) -> Lb.VP(C.Sx, s => SV(A, n, inb, eof, stop, s), C.sx_fit(r, br, o, pos, ph, last, t, ms, C.Vw{a, n, inb, eof, stop}, key, lim)):
  match r:
    case (cs, +ok):
      sxif(A, Bool.and(U32.is_le(pos, lim), ok), a, n, inb, eof, stop, C.Xs{W.Wz{br, o, pos, ph, last}, t, cs, ms}, key, h)

def sxof(-A: Array<U32>, r: Array<U32> & C.Xs, +n: U32, +inb: U32, +eof: Bool, +stop: U32, +key: U32, +lim: U32, +h: {uA(r) == A : Array<U32>}) -> Lb.VP(C.Sx, s => SV(A, n, inb, eof, stop, s), C.sx_of(r, n, inb, eof, stop, key, lim)):
  match r:
    case (a, C.Xs{W.Wz{br, o, +pos, ph, +last}, t, cs, +ms}):
      sxfit(A, C.fit_cs(cs, lim), br, o, pos, ph, last, t, ms, a, n, inb, eof, stop, key, lim, h)

# Exported: what spec_go gives holds its view, whatever the key k
def SPGV(-A: Array<U32>, ok: Bool, a: Array<U32>, +k: U32, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, +h: {a == A : Array<U32>}) -> Lb.VP(C.Sx, s => SV(A, n, inb, eof, vs, s), C.spec_go(ok, a, k, n, inb, eof, vs, stop, l, e)):
  match ok:
    case True{}:
      Lb.BIND(Array<U32> & C.Xs, C.Sx, v => {uA(v) == A : Array<U32>}, s => SV(A, n, inb, eof, vs, s), r => C.sx_of(r, n, inb, eof, vs, ((inb << 3n) + k : U32), C.pl_lim(e)), C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e), stop, C.CMAX(), False{}, l, e)),
        Lb.BIND(C.Ge, Array<U32> & C.Xs, v => {eA(v) == A : Array<U32>}, v => {uA(v) == A : Array<U32>}, g => C.unview(g), C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e), stop, C.CMAX(), False{}, l, e),
          Lb.BIND(C.Gw, C.Ge, v => {gA(v) == A : Array<U32>}, v => {eA(v) == A : Array<U32>}, g => C.seg_gr(U32.to_nat(n), n, g, stop, C.CMAX(), False{}, l, e), C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e),
            Lb.BIND(W.Wz, C.Gw, v => {wA(v) == A : Array<U32>}, v => {gA(v) == A : Array<U32>}, x => C.gr_of(x, stop, [], [], l, e), P.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop),
              Lb.BIND(W.Wz, W.Wz, v => {wA(v) == A : Array<U32>}, v => {wA(v) == A : Array<U32>}, x => P.seg(Rr.fuel(n, C.pl_lim(e)), x, C.pl_lim(e), False{}, stop), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), SG_start_at.v(A, a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist(), h),
                x => q => P_seg.v(A, Rr.fuel(n, C.pl_lim(e)), x, C.pl_lim(e), False{}, stop, q)),
              x => q => C_gr_of.v(A, x, stop, [], [], l, e, q)),
            g => q => C_seg_gr.v(A, U32.to_nat(n), n, g, stop, C.CMAX(), False{}, l, e, q)),
          g => q => C_unview.v(A, g, q)),
        r => q => sxof(A, r, n, inb, eof, vs, ((inb << 3n) + k : U32), C.pl_lim(e), q))
    case False{}:
      Lb.RET(C.Sx, s => SV(A, n, inb, eof, vs, s), C.SNone{C.Vw{a, n, inb, eof, vs}}, VQ{h, {==}, {==}, {==}, {==}})

def tkf(-P: C.Sx -> Data, x: C.Sx, n: Nat, h: P(x)) -> Lb.VP(C.Sx, P, C.tk_fst(x, n)):
  match n:
    case 0n:
      Lb.RET(C.Sx, P, x, h)
    case 1n+p:
      Lb.RET(C.Sx, P, x, h)

def spat(-A: Array<U32>, f: F.Fd, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, +h: {kA(f) == A : Array<U32>}) -> Lb.VP(C.Sx, s => SV(A, n, inb, eof, vs, s), C.spec_at(f, n, inb, eof, vs, stop, l, e)):
  match f:
    case F.Fd{a, +key}:
      Lb.BIND(C.Sx, C.Sx, s => SV(A, n, inb, eof, vs, s), s => SV(A, n, inb, eof, vs, s), x => C.tk_fst(x, C.tick(1n)), C.spec_go(U32.is_lt((key >> 3n : U32), n), a, key, n, inb, eof, vs, stop, l, e),
        SPGV(A, U32.is_lt((key >> 3n : U32), n), a, key, n, inb, eof, vs, stop, l, e, h), x => k => tkf(s => SV(A, n, inb, eof, vs, s), x, C.tick(1n), k))

# Exported: spec unfolds to spec_at at the key find gives (every argument
# a variable). The only place that unfolds spec: the checker evaluates
# find's table on both sides (~23 s); SPECV rewrites by it and lvwr's
# SPQ0 is it
def SPU(-a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +from: U32, +stop: U32, +l: Nat, +e: Nat)
    -> {C.spec(C.Rg{C.Vw{a, n, inb, eof, vs}, from, stop}, l, e) == C.spec_at(F.find(a, from, stop, n), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e) : C.Sx}:
  {==}

# Exported: a region's work gives its view back
def SPECV(a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +from: U32, +stop: U32, +l: Nat, +e: Nat) -> Lb.VP(C.Sx, s => SV(a, n, inb, eof, vs, s), C.spec(C.Rg{C.Vw{a, n, inb, eof, vs}, from, stop}, l, e)):
  %Equal.sym(C.Sx, C.spec(C.Rg{C.Vw{a, n, inb, eof, vs}, from, stop}, l, e), C.spec_at(F.find(a, from, stop, n), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e), SPU(a, n, inb, eof, vs, from, stop, l, e)) : Lb.VP(C.Sx, s => SV(a, n, inb, eof, vs, s), _)
  Lb.BIND(F.Fd, C.Sx, v => {kA(v) == a : Array<U32>}, s => SV(a, n, inb, eof, vs, s), f => C.spec_at(f, n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e), F.find(a, from, stop, n), F_find.v(a, a, from, stop, n, {==}),
    f => k => spat(a, f, n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e, k))

