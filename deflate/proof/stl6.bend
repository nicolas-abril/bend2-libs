# The stream law, part 6 (PROOF-PLAN.md, "Gzip law"): stl4's two closed
# bounds hC and h1023 at e = 13, d = 29, Cb = Bd(13), proven generic in e
# (e = 3 + k, d = 3 + 2e by equations) and instantiated by {==} on small
# Nats only, so that no power of two is ever computed; then STREAM.t, the
# stream law with every closed hypothesis discharged.
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ./link.bend as Lk
import ./chunks2.bend as C2
import ./stl1.bend as F
import ./stl2.bend as B2
import ./stl3.bend as B3
import ./stl4.bend as B4
import ./stl5.bend as B5
import ./sink.bend as Sk
import ../roundtrip.bend as R

def d3(+x: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(x)))

# up(k, 2v) = 2 up(k, v)
def UD(k: Nat, +v: Nat) -> {Arr.C4.Nat.up(k, Nat.double(v)) == Nat.double(Arr.C4.Nat.up(k, v)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Nat.double(v)), Nat.double(Arr.C4.Nat.up(p, v)), UD(p, v))

# v <= up(k, v)
def UL(k: Nat, +v: Nat) -> {Nat.is_lt(v, 1n+Arr.C4.Nat.up(k, v)) == True{} : Bool}:
  match k:
    case 0n:
      C2.le.refl(v)
    case 1n+(+p):
      C2.le.trans(v, Arr.C4.Nat.up(p, v), Nat.double(Arr.C4.Nat.up(p, v)), UL(p, v), B5.LE2(Arr.C4.Nat.up(p, v)))

def DM3(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(d3(a), 1n+d3(b)) == True{} : Bool}:
  B3.DM(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)), B3.DM(Nat.double(a), Nat.double(b), B3.DM(a, b, h)))

# 512 <= 8 up(e, 2^e) for e = 3 + k
def Y512(+k: Nat) -> {Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(3n+k, Arr.AR.P2(3n+k)))) == True{} : Bool}:
  +z = Arr.C4.Nat.up(k, Arr.AR.P2(3n+k))
  +q2 = C2.le.trans(d3(1n), Arr.AR.P2(3n+k), z, DM3(1n, Arr.AR.P2(k), Arr.AR.p2.pos(k)), UL(k, Arr.AR.P2(3n+k)))
  DM3(d3(d3(1n)), d3(z), DM3(d3(1n), z, q2))

def Y512e(+e: Nat, +k: Nat, +he: {3n+k == e : Nat}) -> {Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(e, Arr.AR.P2(e)))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(e, Arr.AR.P2(e)))), Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(3n+k, Arr.AR.P2(3n+k)))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(z, Arr.AR.P2(z)))), e, 3n+k, Equal.sym(Nat, 3n+k, e, he)), Y512(k))

# hC's core: 4 P + 4 Y + 76 <= 16 Y (P = 2^e, Y = up(e, P) = 2^(2e))
def HC0(+e: Nat, +h76: {Nat.is_lt(76n, 1n+d3(Arr.C4.Nat.up(e, Arr.AR.P2(e)))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(Nat.add(3n, Nat.add(e, e))))) == True{} : Bool}:
  +P = Arr.AR.P2(e)
  +Y = Arr.C4.Nat.up(e, P)
  +P4 = Nat.double(Nat.double(P))
  +Y4 = Nat.double(Nat.double(Y))
  +Y8 = Nat.double(Y4)
  +Y16 = Nat.double(Y8)
  +R16 = Nat.double(Arr.AR.P2(Nat.add(3n, Nat.add(e, e))))
  +e1 = Equal.trans(Nat, B2.CB(P, Lk.Bd(e)), Arr.C4.Nat.up(e, P4), Y4, B5.CBU(e, Lk.Bd(e)),
    Equal.trans(Nat, Arr.C4.Nat.up(e, P4), Nat.double(Arr.C4.Nat.up(e, Nat.double(P))), Y4, UD(e, Nat.double(P)),
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(e, Nat.double(P)), Nat.double(Y), UD(e, P))))
  +eL = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(P4, z), 76n), B2.CB(P, Lk.Bd(e)), Y4, e1)
  +eR = Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Nat.double(Nat.double(z)))), Arr.AR.P2(Nat.add(e, e)), Y, Equal.sym(Nat, Y, Arr.AR.P2(Nat.add(e, e)), B5.UPA(e, e, 1n)))
  +a1 = B3.DM(Nat.double(P), Nat.double(Y), B3.DM(P, Y, UL(e, P)))
  +a2 = C2.add.le(P4, Y4, Y4, Y4, a1, C2.le.refl(Y4))
  +a3 = C2.add.le(Nat.add(P4, Y4), 76n, Nat.add(Y4, Y4), Y8, a2, h76)
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(Y4, Y4), Y8), Nat.add(Y8, Y8), Y16,
    Equal.cong(Nat, Nat, z => Nat.add(z, Y8), Nat.add(Y4, Y4), Y8, Equal.sym(Nat, Y8, Nat.add(Y4, Y4), B3.DA(Y4))),
    Equal.sym(Nat, Y16, Nat.add(Y8, Y8), B3.DA(Y8)))
  +a4 = C2.le.rwb(Nat.add(Nat.add(P4, Y4), 76n), Nat.add(Nat.add(Y4, Y4), Y8), Y16, e2, a3)
  +a5 = C2.le.rwb(Nat.add(Nat.add(P4, Y4), 76n), Y16, R16, Equal.sym(Nat, R16, Y16, eR), a4)
  C2.le.rw(Nat.add(B2.CB(1n+P, Lk.Bd(e)), 76n), Nat.add(Nat.add(P4, Y4), 76n), R16, eL, a5)

def H76(+e: Nat, +k: Nat, +he: {3n+k == e : Nat}) -> {Nat.is_lt(76n, 1n+d3(Arr.C4.Nat.up(e, Arr.AR.P2(e)))) == True{} : Bool}:
  C2.le.trans(76n, d3(d3(d3(1n))), d3(Arr.C4.Nat.up(e, Arr.AR.P2(e))), {==}, Y512e(e, k, he))

def HC1(+e: Nat, +k: Nat, +he: {3n+k == e : Nat}) -> {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(Nat.add(3n, Nat.add(e, e))))) == True{} : Bool}:
  HC0(e, H76(e, k, he))

def HCd(+e: Nat, +d: Nat, +hd: {Nat.add(3n, Nat.add(e, e)) == d : Nat}) -> {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(d))) == Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(Nat.add(3n, Nat.add(e, e))))) : Bool}:
  Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(z))), d, Nat.add(3n, Nat.add(e, e)), Equal.sym(Nat, Nat.add(3n, Nat.add(e, e)), d, hd))

# Exported: hC for e = 3 + k, d = 3 + 2e
def HC(+e: Nat, +d: Nat, +k: Nat, +he: {3n+k == e : Nat}, +hd: {Nat.add(3n, Nat.add(e, e)) == d : Nat}) -> {Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(d))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(d))), Nat.is_lt(Nat.add(B2.CB(1n+Arr.AR.P2(e), Lk.Bd(e)), 76n), 1n+Nat.double(Arr.AR.P2(Nat.add(3n, Nat.add(e, e))))), True{}, HCd(e, d, hd), HC1(e, k, he))

def l1024(+X: Nat, +h: {Nat.is_lt(Nat.double(d3(d3(d3(1n)))), 1n+X) == True{} : Bool}) -> {Nat.is_lt(1024n, 1n+X) == True{} : Bool}:
  h

def l1023(+X: Nat, +h: {Nat.is_lt(Nat.double(d3(d3(d3(1n)))), 1n+X) == True{} : Bool}) -> {Nat.is_lt(1023n, X) == True{} : Bool}:
  Sk.lt.le(1023n, 1024n, X, {==}, l1024(X, h))

# Exported: h1023 for e = 3 + k, d = 3 + 2e
def H1023(+e: Nat, +d: Nat, +k: Nat, +he: {3n+k == e : Nat}, +hd: {Nat.add(3n, Nat.add(e, e)) == d : Nat}) -> {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}:
  +Y = Arr.C4.Nat.up(e, Arr.AR.P2(e))
  +q = B3.DM(d3(d3(d3(1n))), d3(Y), Y512e(e, k, he))
  Equal.trans(Bool, Nat.is_lt(1023n, Arr.AR.P2(1n+d)), Nat.is_lt(1023n, Nat.double(Nat.double(Nat.double(Nat.double(Arr.AR.P2(Nat.add(e, e))))))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(1023n, Arr.AR.P2(1n+z)), d, Nat.add(3n, Nat.add(e, e)), Equal.sym(Nat, Nat.add(3n, Nat.add(e, e)), d, hd)),
    Equal.trans(Bool, Nat.is_lt(1023n, Nat.double(Nat.double(Nat.double(Nat.double(Arr.AR.P2(Nat.add(e, e))))))), Nat.is_lt(1023n, Nat.double(d3(Y))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(1023n, Nat.double(Nat.double(Nat.double(Nat.double(z))))), Arr.AR.P2(Nat.add(e, e)), Y, Equal.sym(Nat, Y, Arr.AR.P2(Nat.add(e, e)), B5.UPA(e, e, 1n))),
      l1023(Nat.double(d3(Y)), q)))

# Exported: LAWS.bend's stream law given the per-batch list (stl1's BL at
# Q = 2^15, Cb = Bd(13))
def STREAM.t(+level: U32, bs: List<&1, List<&2, U32>>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}, bl: F.BL(level, bs, [], Sp.p2(15n), Lk.Bd(13n))) -> {R.inflate_stream(R.stream_bytes(level, bs), R.len(R.all_bytes(bs))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  B4.STREAM(level, bs, ok, big, Sp.p2(15n), {==}, Lk.Bd(13n), 29n, {==}, {==}, {==}, 13n, {==}, {==}, {==}, HC(13n, 29n, 10n, {==}, {==}), H1023(13n, 29n, 10n, {==}, {==}), bl)

# For the final assembly (PROOF.bend's Laws.stream): bs is a List<&1, ..>
# and can be used once, so the per-batch list is to be built for a Data copy
# c of it (stl4's DUP); OKc and BIGc move ok and big to up(c), and STREAM.c
# moves the law back to bs
def OKc(-bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {B4.up(c) == bs : List<&1, List<&2, U32>>}, +ok: {R.batches_ok(bs) == True{} : Bool}) -> {R.batches_ok(B4.up(c)) == True{} : Bool}:
  Equal.trans(Bool, R.batches_ok(B4.up(c)), R.batches_ok(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.batches_ok(l), B4.up(c), bs, ec), ok)

def BIGc(-bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {B4.up(c) == bs : List<&1, List<&2, U32>>}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}) -> {R.large(R.all_bytes(B4.up(c))) == True{} : Bool}:
  Equal.trans(Bool, R.large(R.all_bytes(B4.up(c))), R.large(R.all_bytes(bs)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => R.large(R.all_bytes(l)), B4.up(c), bs, ec), big)

def STREAM.c(+level: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {B4.up(c) == bs : List<&1, List<&2, U32>>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}, bl: F.BL(level, B4.up(c), [], Sp.p2(15n), Lk.Bd(13n))) -> {R.inflate_stream(R.stream_bytes(level, bs), R.len(R.all_bytes(bs))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  +res = STREAM.t(level, B4.up(c), OKc(bs, c, ec, ok), BIGc(bs, c, ec, big), bl)
  Equal.trans(List<&2, U32>, R.inflate_stream(R.stream_bytes(level, bs), R.len(R.all_bytes(bs))), R.inflate_stream(R.stream_bytes(level, B4.up(c)), R.len(R.all_bytes(B4.up(c)))), R.bytes(R.all_bytes(bs)),
    Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => R.inflate_stream(R.stream_bytes(level, l), R.len(R.all_bytes(l))), bs, B4.up(c), Equal.sym(List<&1, List<&2, U32>>, B4.up(c), bs, ec)),
    Equal.trans(List<&2, U32>, R.inflate_stream(R.stream_bytes(level, B4.up(c)), R.len(R.all_bytes(B4.up(c)))), R.bytes(R.all_bytes(B4.up(c))), R.bytes(R.all_bytes(bs)), res, Equal.cong(List<&1, List<&2, U32>>, List<&2, U32>, l => R.bytes(R.all_bytes(l)), B4.up(c), bs, ec)))
