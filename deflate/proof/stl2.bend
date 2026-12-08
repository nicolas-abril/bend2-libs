# The stream law, part 2: the bounds (PROOF-PLAN.md, "Top laws 2"). large
# bounds the bytes (SML), batches_ok bounds the count (CNT: MB, the
# batches' doubled output bound, is 3 N + J Cb for N bytes and J <= 2^13
# + 1 batches), and FIN turns them into the decoder's room. Everything is
# generic in the exponents; closed powers of two in a type overflow.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ./topa.bend as Ta
import ./chunks2.bend as C2
import ./gzc.bend as Gc
import ./stl1.bend as F
import ../roundtrip.bend as R

# The bytes
# ---------

# large_go counts the bytes below 2^(1 + d) (link's SM for large)
def SML(+d: Nat, +he: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +acc: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(acc) : Nat}, +h: {R.large_go(xs, n) == True{} : Bool}, +ha: {Nat.is_lt(Pk.lenn(acc), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, acc)), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +hl0 = Arr.BP.and.l(U32.is_lt(n, R.pow2(30n)), R.large_go(t, (n + 1 : U32)), h)
      +hr = Arr.BP.and.r(U32.is_lt(n, R.pow2(30n)), R.large_go(t, (n + 1 : U32)), h)
      +hl = Equal.trans(Bool, U32.is_lt(n, R.pow2(1n+d)), U32.is_lt(n, R.pow2(30n)), True{}, Equal.cong(U32, Bool, w => U32.is_lt(n, w), R.pow2(1n+d), R.pow2(30n), Equal.sym(U32, R.pow2(30n), R.pow2(1n+d), hq)), hl0)
      +b = Lk.below(1n+d, he, n, hl)
      +lt = Equal.trans(Bool, Nat.is_lt(Pk.lenn(acc), Arr.AR.P2(1n+d)), Nat.is_lt(U32.to_nat(n), Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+d)), Pk.lenn(acc), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(acc), hn)), b)
      +hn1 = Lk.succ.ok(d, h2, n, Pk.lenn(acc), hn, Lk.lt.bd(d, 1n+Pk.lenn(acc), lt))
      SML(d, he, hq, h2, t, Con{x, acc}, (n + 1 : U32), hn1, hr, lt)

# large(xs): at most 2^(1 + d) bytes
def large.bd(+d: Nat, +he: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+d) : U32}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +ok: {R.large(xs) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(xs), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(xs), 1n+Arr.AR.P2(1n+d)), Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), 1n+Arr.AR.P2(1n+d)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(1n+d)), Pk.lenn(xs), Pk.lenn(Lk.rev_onto(xs, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Ta.ro.len0(xs))),
    SML(d, he, hq, h2, xs, [], 0, {==}, ok, {==}))

# cat_bytes is append, with the tail erased
def PBR(+xs: List<&2, U32>, -h: List<&2, U32>) -> {R.push_bytes(xs, h) == Lk.rev_onto(xs, h) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      PBR(t, Con{x, h})

def RRA(+a: List<&2, U32>, +t: List<&2, U32>, -acc: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(a, t), acc) == Lk.rev_onto(t, Gc.uapp(a, acc)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +b}:
      RRA(b, Con{x, t}, acc)

def CAT(+w: List<&2, U32>, -t: List<&2, U32>) -> {R.cat_bytes(w, t) == Gc.uapp(w, t) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.push_bytes(R.push_bytes(w, []), t), R.push_bytes(Lk.rev_onto(w, []), t), Gc.uapp(w, t),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => R.push_bytes(l, t), R.push_bytes(w, []), Lk.rev_onto(w, []), PBR(w, [])),
    Equal.trans(List<&2, U32>, R.push_bytes(Lk.rev_onto(w, []), t), Lk.rev_onto(Lk.rev_onto(w, []), t), Gc.uapp(w, t), PBR(Lk.rev_onto(w, []), t), RRA(w, [], t)))

def LNU(+w: List<&2, U32>, -t: List<&2, U32>) -> {Pk.lenn(Gc.uapp(w, t)) == Nat.add(Pk.lenn(w), Pk.lenn(t)) : Nat}:
  match w:
    case Nil{}:
      {==}
    case Con{+x, +v}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Gc.uapp(v, t)), Nat.add(Pk.lenn(v), Pk.lenn(t)), LNU(v, t))

def LCB(+w: List<&2, U32>, -t: List<&2, U32>) -> {Pk.lenn(R.cat_bytes(w, t)) == Nat.add(Pk.lenn(w), Pk.lenn(t)) : Nat}:
  Equal.trans(Nat, Pk.lenn(R.cat_bytes(w, t)), Pk.lenn(Gc.uapp(w, t)), Nat.add(Pk.lenn(w), Pk.lenn(t)),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), R.cat_bytes(w, t), Gc.uapp(w, t), CAT(w, t)), LNU(w, t))

# The count
# ---------

def tri(+x: Nat) -> Nat:
  Nat.add(x, Nat.double(x))

# n batches' overhead
def CB(n: Nat, +Cb: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Cb, CB(p, Cb))

def TRD(+a: Nat, +b: Nat) -> {Nat.add(tri(a), tri(b)) == tri(Nat.add(a, b)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, Nat.double(a)), Nat.add(b, Nat.double(b))), Nat.add(Nat.add(a, b), Nat.add(Nat.double(a), Nat.double(b))), Nat.add(Nat.add(a, b), Nat.double(Nat.add(a, b))),
    Arr.C4.Nat.add_swap(a, Nat.double(a), b, Nat.double(b)),
    Equal.cong(Nat, Nat, k => Nat.add(Nat.add(a, b), k), Nat.add(Nat.double(a), Nat.double(b)), Nat.double(Nat.add(a, b)), Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Arr.C4.Nat.double_add(a, b))))

# the bytes, the count and the bound as Data
def CNO(-bs: List<&1, List<&2, U32>>, +K: Nat, +e: Nat, +Cb: Nat) -> Data:
  Sigma<&2, &2, Nat, N => Sigma<&2, &2, Nat, J =>
  Sigma<&2, &2, {Pk.lenn(R.all_bytes(bs)) == N : Nat}, _ =>
  Sigma<&2, &2, {F.MB(bs, Cb) == Nat.add(tri(N), CB(J, Cb)) : Nat}, _ =>
  {Nat.is_lt(Nat.add(J, K), 1n+1n+Arr.AR.P2(e)) == True{} : Bool}>>>>

def CNT1(+b: List<&2, U32>, +K: Nat, +e: Nat, +Cb: Nat, +hKY: {Nat.is_lt(K, 1n+Arr.AR.P2(e)) == True{} : Bool}) -> CNO([b], K, e, Cb):
  +eN = Equal.trans(Nat, Pk.lenn(R.cat_bytes(b, [])), Nat.add(Pk.lenn(b), 0n), Pk.lenn(b), LCB(b, []), Arr.C4.Nat.add_zero(Pk.lenn(b)))
  +eM = Equal.cong(Nat, Nat, k => Nat.add(tri(Pk.lenn(b)), k), Cb, Nat.add(Cb, 0n), Equal.sym(Nat, Nat.add(Cb, 0n), Cb, Arr.C4.Nat.add_zero(Cb)))
  (Pk.lenn(b), (1n, (eN, (eM, hKY))))

def CNT2(+b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +K: Nat, +e: Nat, +Cb: Nat, r: CNO(Con{c, u}, 1n+K, e, Cb)) -> CNO(Con{b, Con{c, u}}, K, e, Cb):
  match r:
    case (+N2, r1):
      match r1:
        case (+J2, r2):
          match r2:
            case (+eN2, r3):
              match r3:
                case (+eM2, +hJ2):
                  +eN = Equal.trans(Nat, Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, u}))), Nat.add(Pk.lenn(b), Pk.lenn(R.all_bytes(Con{c, u}))), Nat.add(Pk.lenn(b), N2),
                    LCB(b, R.all_bytes(Con{c, u})), Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(b), k), Pk.lenn(R.all_bytes(Con{c, u})), N2, eN2))
                  +eM = Equal.trans(Nat, Nat.add(F.BG(b, Cb), F.MB(Con{c, u}, Cb)), Nat.add(Nat.add(tri(Pk.lenn(b)), Cb), Nat.add(tri(N2), CB(J2, Cb))), Nat.add(tri(Nat.add(Pk.lenn(b), N2)), CB(1n+J2, Cb)),
                    Equal.cong(Nat, Nat, k => Nat.add(F.BG(b, Cb), k), F.MB(Con{c, u}, Cb), Nat.add(tri(N2), CB(J2, Cb)), eM2),
                    Equal.trans(Nat, Nat.add(Nat.add(tri(Pk.lenn(b)), Cb), Nat.add(tri(N2), CB(J2, Cb))), Nat.add(Nat.add(tri(Pk.lenn(b)), tri(N2)), Nat.add(Cb, CB(J2, Cb))), Nat.add(tri(Nat.add(Pk.lenn(b), N2)), CB(1n+J2, Cb)),
                      Arr.C4.Nat.add_swap(tri(Pk.lenn(b)), Cb, tri(N2), CB(J2, Cb)),
                      Equal.cong(Nat, Nat, k => Nat.add(k, Nat.add(Cb, CB(J2, Cb))), Nat.add(tri(Pk.lenn(b)), tri(N2)), tri(Nat.add(Pk.lenn(b), N2)), TRD(Pk.lenn(b), N2))))
                  +hJ = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(J2, K), 1n+1n+Arr.AR.P2(e)), Nat.is_lt(Nat.add(J2, 1n+K), 1n+1n+Arr.AR.P2(e)), True{},
                    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+1n+Arr.AR.P2(e)), 1n+Nat.add(J2, K), Nat.add(J2, 1n+K), Equal.sym(Nat, Nat.add(J2, 1n+K), 1n+Nat.add(J2, K), Arr.C4.Nat.add_succ(J2, K))), hJ2)
                  (Nat.add(Pk.lenn(b), N2), (1n+J2, (eN, (eM, hJ))))

# k + 1 is K + 1 below 2^e
def ksucc(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +hk: {Nat.is_lt(K, Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat((k + 1 : U32)) == 1n+K : Nat}:
  +a1 = Lk.lt.s.dbl(1n+K, Arr.AR.P2(e), hk, Arr.AR.p2.pos(e))
  +a2 = Lk.lt.s.dbl(1n+K, Arr.AR.P2(1n+e), Pk.lt.pred(K, Arr.AR.P2(1n+e), a1), Arr.AR.p2.pos(1n+e))
  Lk.succ.ok(e, h2, k, K, hK, a2)

# a conjunction's parts (q erased)
def ANDL(p: Bool, -q: Bool, h: {Bool.and(p, q) == True{} : Bool}) -> {p == True{} : Bool}:
  match p:
    case True{}:
      {==}
    case False{}:
      h

def ANDR(p: Bool, -q: Bool, h: {Bool.and(p, q) == True{} : Bool}) -> {q == True{} : Bool}:
  match p:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({q == True{} : Bool}, h)

# batches_go(bs, k): bs's bytes, count and bound, k = K batches before
def CNT(bs: List<&1, List<&2, U32>>, +k: U32, +K: Nat, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hq: {R.pow2(13n) == R.pow2(e) : U32}, +Cb: Nat,
    +hK: {U32.to_nat(k) == K : Nat}, +hKY: {Nat.is_lt(K, 1n+Arr.AR.P2(e)) == True{} : Bool}, +h: {R.batches_go(bs, k) == True{} : Bool}) -> CNO(bs, K, e, Cb):
  match bs:
    case Nil{}:
      Arr.C1.Bool.clash.ft(CNO([], K, e, Cb), h)
    case Con{+b, Nil{}}:
      CNT1(b, K, e, Cb, hKY)
    case Con{+b, Con{+c, u}}:
      +hr = ANDR(R.batch_ok(b), Bool.and(U32.is_lt(k, R.pow2(13n)), R.batches_go(Con{c, u}, (k + 1 : U32))), h)
      +hk0 = ANDL(U32.is_lt(k, R.pow2(13n)), R.batches_go(Con{c, u}, (k + 1 : U32)), hr)
      +hr2 = ANDR(U32.is_lt(k, R.pow2(13n)), R.batches_go(Con{c, u}, (k + 1 : U32)), hr)
      +hk1 = Equal.trans(Bool, U32.is_lt(k, R.pow2(e)), U32.is_lt(k, R.pow2(13n)), True{}, Equal.cong(U32, Bool, w => U32.is_lt(k, w), R.pow2(e), R.pow2(13n), Equal.sym(U32, R.pow2(13n), R.pow2(e), hq)), hk0)
      +hk2 = Equal.trans(Bool, Nat.is_lt(K, Arr.AR.P2(e)), Nat.is_lt(U32.to_nat(k), Arr.AR.P2(e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(e)), K, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), K, hK)), Lk.below(e, he, k, hk1))
      CNT2(b, c, u, K, e, Cb, CNT(Con{c, u}, (k + 1 : U32), 1n+K, e, he, h2, hq, Cb, ksucc(e, h2, k, K, hK, hk2), hk2, hr2))

