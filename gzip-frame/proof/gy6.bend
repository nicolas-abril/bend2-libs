# decode_verified sizes its output array by the file's last 4 bytes, the
# last member's ISIZE: for a gzip file (SPEC.bend's Gzip) that is the last
# member's output length, at most the whole output's (ISZ).
import Base
import ../SPEC.bend as G
import ../../deflate/SPEC.bend as Sp
import ./gy0.bend as Y0
import ./gch2.bend as H2
import ./gzt.bend as Gt
import ./gzf.bend as Gf
import ../../u64/u64.bend as U64
import ../../u64/proof/word.bend as Uw
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/bytes.bend as By

# List.append is BL.app
def LA(xs: List<&2, U32>, +ys: List<&2, U32>) -> {List.append(&2, U32, xs, ys) == BL.app(xs, ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.append(&2, U32, t, ys), BL.app(t, ys), LA(t, ys))

def LA2(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, a, List.append(&2, U32, b, c)) == BL.app(a, BL.app(b, c)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.append(&2, U32, a, List.append(&2, U32, b, c)), BL.app(a, List.append(&2, U32, b, c)), BL.app(a, BL.app(b, c)),
    LA(a, List.append(&2, U32, b, c)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(a, l), List.append(&2, U32, b, c), BL.app(b, c), LA(b, c)))

# a list is its take then its drop
def TDr(xs: List<&2, U32>, +n: Nat) -> {BL.app(List.take(&2, U32, xs, n), List.drop(&2, U32, xs, n)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match n:
        case 0n:
          {==}
        case 1n+(+p):
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, BL.app(List.take(&2, U32, t, p), List.drop(&2, U32, t, p)), t, TDr(t, p))

# a ++ (b ++ (c ++ (w ++ q))) is (a ++ (b ++ (c ++ w))) ++ q
def A4(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +w: List<&2, U32>, +q: List<&2, U32>) -> {BL.app(a, BL.app(b, BL.app(c, BL.app(w, q)))) == BL.app(BL.app(a, BL.app(b, BL.app(c, w))), q) : List<&2, U32>}:
  +e1 = Equal.trans(List<&2, U32>, BL.app(BL.app(b, BL.app(c, w)), q), BL.app(b, BL.app(BL.app(c, w), q)), BL.app(b, BL.app(c, BL.app(w, q))),
    Lk.app.assoc(b, BL.app(c, w), q),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(b, l), BL.app(BL.app(c, w), q), BL.app(c, BL.app(w, q)), Lk.app.assoc(c, w, q)))
  Equal.sym(List<&2, U32>, BL.app(BL.app(a, BL.app(b, BL.app(c, w))), q), BL.app(a, BL.app(b, BL.app(c, BL.app(w, q)))),
    Equal.trans(List<&2, U32>, BL.app(BL.app(a, BL.app(b, BL.app(c, w))), q), BL.app(a, BL.app(BL.app(b, BL.app(c, w)), q)), BL.app(a, BL.app(b, BL.app(c, BL.app(w, q)))),
      Lk.app.assoc(a, BL.app(b, BL.app(c, w)), q),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(a, l), BL.app(BL.app(b, BL.app(c, w)), q), BL.app(b, BL.app(c, BL.app(w, q))), e1)))

# a member's bytes: W, then its trailer, then tl
type MW<-Y: List<&2, U32>, -o: List<&2, U32>, -tl: List<&2, U32>> is Data:
  MW{W: List<&2, U32>, hz: {Y == BL.app(W, BL.app(G.le32(G.crc32(o)), BL.app(G.le32(U32.from_nat(List.length(&2, U32, o))), tl))) : List<&2, U32>}}

def MWi(+H: List<&2, U32>, +c16: List<&2, U32>, +rest: List<&2, U32>, +Y: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +after: List<&2, U32>, +hb: {Y == List.append(&2, U32, H, List.append(&2, U32, c16, rest)) : List<&2, U32>}, +ht: {after == List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, o))), tl)) : List<&2, U32>}, inf: Sp.Inflate<rest, o, after>) -> MW<Y, o, tl>:
  match inf:
    case Sp.Inflate{+n, +hbi, +pad, +bl, +hp, +hti}:
      +X = BL.app(G.le32(G.crc32(o)), BL.app(G.le32(U32.from_nat(List.length(&2, U32, o))), tl))
      +T = List.take(&2, U32, rest, n)
      +hX = Equal.trans(List<&2, U32>, List.drop(&2, U32, rest, n), after, X, Equal.sym(List<&2, U32>, after, List.drop(&2, U32, rest, n), hti),
        Equal.trans(List<&2, U32>, after, List.append(&2, U32, G.le32(G.crc32(o)), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, o))), tl)), X, ht, LA2(G.le32(G.crc32(o)), G.le32(U32.from_nat(List.length(&2, U32, o))), tl)))
      +hR = Equal.trans(List<&2, U32>, rest, BL.app(T, List.drop(&2, U32, rest, n)), BL.app(T, X), Equal.sym(List<&2, U32>, BL.app(T, List.drop(&2, U32, rest, n)), rest, TDr(rest, n)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(T, l), List.drop(&2, U32, rest, n), X, hX))
      +hY = Equal.trans(List<&2, U32>, Y, List.append(&2, U32, H, List.append(&2, U32, c16, rest)), BL.app(H, BL.app(c16, rest)), hb, LA2(H, c16, rest))
      +hY2 = Equal.trans(List<&2, U32>, Y, BL.app(H, BL.app(c16, rest)), BL.app(H, BL.app(c16, BL.app(T, X))), hY,
        Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(H, BL.app(c16, l)), rest, BL.app(T, X), hR))
      +e1 = Equal.trans(List<&2, U32>, BL.app(BL.app(H, BL.app(c16, T)), X), BL.app(H, BL.app(BL.app(c16, T), X)), BL.app(H, BL.app(c16, BL.app(T, X))),
        Lk.app.assoc(H, BL.app(c16, T), X),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(H, l), BL.app(BL.app(c16, T), X), BL.app(c16, BL.app(T, X)), Lk.app.assoc(c16, T, X)))
      MW{BL.app(H, BL.app(c16, T)), Equal.trans(List<&2, U32>, Y, BL.app(H, BL.app(c16, BL.app(T, X))), BL.app(BL.app(H, BL.app(c16, T)), X), hY2, Equal.sym(List<&2, U32>, BL.app(BL.app(H, BL.app(c16, T)), X), BL.app(H, BL.app(c16, BL.app(T, X))), e1))}

def MWm(+Y: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, m: G.Member<Y, o, tl>) -> MW<Y, o, tl>:
  match m:
    case G.Member{+flg, +hf, +mtime, +hm, +xfl, +os, +ex, +hx, +nm, +hn, +cm, +hc, +hby, +c16, +h16, +rest, +hb, +after, inf, +ht}:
      MWi(G.header(flg, mtime, xfl, os, ex, nm, cm), c16, rest, Y, o, tl, after, hb, ht, inf)

# a gzip file: W, then its last member's trailer; that member's output mo
# at most out
type Tr<-z: List<&2, U32>, -out: List<&2, U32>> is Data:
  Tr{W: List<&2, U32>, c: U32, mo: List<&2, U32>, hz: {z == BL.app(W, BL.app(G.le32(c), BL.app(G.le32(U32.from_nat(List.length(&2, U32, mo))), []))) : List<&2, U32>}, hm: {Nat.is_lt(Pk.lenn(out), Pk.lenn(mo)) == False{} : Bool}}

def TRZ.m(+z: List<&2, U32>, +out: List<&2, U32>, +o1: List<&2, U32>, +rest: List<&2, U32>, +o2: List<&2, U32>, +ho: {out == List.append(&2, U32, o1, o2) : List<&2, U32>}, w: MW<z, o1, rest>, t: Tr<rest, o2>) -> Tr<z, out>:
  match w, t:
    case MW{+W1, +hz1}, Tr{+W, +c, +mo, +hz, +hm}:
      +L1 = G.le32(G.crc32(o1))
      +L2 = G.le32(U32.from_nat(List.length(&2, U32, o1)))
      +Q = BL.app(G.le32(c), BL.app(G.le32(U32.from_nat(List.length(&2, U32, mo))), []))
      +hz2 = Equal.trans(List<&2, U32>, z, BL.app(W1, BL.app(L1, BL.app(L2, rest))), BL.app(BL.app(W1, BL.app(L1, BL.app(L2, W))), Q), hz1,
        Equal.trans(List<&2, U32>, BL.app(W1, BL.app(L1, BL.app(L2, rest))), BL.app(W1, BL.app(L1, BL.app(L2, BL.app(W, Q)))), BL.app(BL.app(W1, BL.app(L1, BL.app(L2, W))), Q),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W1, BL.app(L1, BL.app(L2, l))), rest, BL.app(W, Q), hz),
          A4(W1, L1, L2, W, Q)))
      +M = Pk.lenn(mo)
      +ho2 = Equal.trans(List<&2, U32>, out, List.append(&2, U32, o1, o2), BL.app(o1, o2), ho, LA(o1, o2))
      +hm2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), M), Nat.is_lt(Pk.lenn(BL.app(o1, o2)), M), False{},
        Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), M), out, BL.app(o1, o2), ho2),
        Equal.trans(Bool, Nat.is_lt(Pk.lenn(BL.app(o1, o2)), M), Nat.is_lt(Nat.add(Pk.lenn(o1), Pk.lenn(o2)), M), False{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(x, M), Pk.lenn(BL.app(o1, o2)), Nat.add(Pk.lenn(o1), Pk.lenn(o2)), Lk.lenn.app(o1, o2)),
          Lk.ge.addl(Pk.lenn(o1), Pk.lenn(o2), M, hm)))
      Tr{BL.app(W1, BL.app(L1, BL.app(L2, W))), c, mo, hz2, hm2}

def TRZ.o(+z: List<&2, U32>, +out: List<&2, U32>, w: MW<z, out, []>) -> Tr<z, out>:
  match w:
    case MW{+W, +hz}:
      Tr{W, G.crc32(out), out, hz, Pk.lt.irrefl(Pk.lenn(out))}

# a member's tail is shorter than its bytes
def MWl(+Y: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, w: MW<Y, o, tl>) -> {Nat.is_lt(Pk.lenn(tl), Pk.lenn(Y)) == True{} : Bool}:
  match w:
    case MW{+W, +hz}:
      +T = Pk.lenn(tl)
      +X = BL.app(G.le32(G.crc32(o)), BL.app(G.le32(U32.from_nat(List.length(&2, U32, o))), tl))
      +Q = Nat.add(Pk.lenn(W), 8n+T)
      +hQ = Equal.trans(Nat, Pk.lenn(Y), Pk.lenn(BL.app(W, X)), Q,
        Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Y, BL.app(W, X), hz),
        Lk.lenn.app(W, X))
      +g = Lk.ge.addl(Pk.lenn(W), 8n+T, 1n+T, Lk.ge.addl(7n, T, T, Pk.lt.irrefl(T)))
      Equal.trans(Bool, Nat.is_lt(T, Pk.lenn(Y)), Nat.is_lt(T, Q), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(T, x), Pk.lenn(Y), Q, hQ),
        Nt.nlt.le(1n+T, Q, g))

def TRZ.f(f: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +hf: {Nat.is_lt(Pk.lenn(z), f) == True{} : Bool}, v: G.Gzip<z, out>) -> Tr<z, out>:
  match f:
    case 0n:
      Nt.lt0.no(Tr<z, out>, Pk.lenn(z), hf)
    case 1n+(+g):
      match v:
        case G.One{m}:
          TRZ.o(z, out, MWm(z, out, [], m))
        case G.Many{+o1, +rest, m, +o2, k, +ho}:
          +w = MWm(z, o1, rest, m)
          TRZ.m(z, out, o1, rest, o2, ho, w, TRZ.f(g, rest, o2, Nt.lt.le2(Pk.lenn(rest), Pk.lenn(z), g, MWl(z, o1, rest, w), hf), k))

def TRZ(+z: List<&2, U32>, +out: List<&2, U32>, v: G.Gzip<z, out>) -> Tr<z, out>:
  TRZ.f(1n+Pk.lenn(z), z, out, Nt.le.refl(Pk.lenn(z)), v)

# a le32 as gch2's LE reads it (each byte masked again) is the value
def LE4(+v: U32) -> {By.b4(By.byte0(U32.and(U32.and(v, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(v, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(v, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(v, 24n), 255))) == v : U32}:
  Equal.trans(U32, By.b4(By.byte0(U32.and(U32.and(v, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(v, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(v, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(v, 24n), 255))), By.b4(By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n))), v, Gt.b4c(By.byte0(U32.and(U32.and(v, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(v, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(v, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(v, 24n), 255)), By.byte0(U32.and(v, 255)), By.byte0(U32.and(U32.shrn(v, 8n), 255)), By.byte0(U32.and(U32.shrn(v, 16n), 255)), By.byte0(U32.shrn(v, 24n)), Gt.b0m(U32.and(v, 255)), Gt.b0m(U32.and(U32.shrn(v, 8n), 255)), Gt.b0m(U32.and(U32.shrn(v, 16n), 255)), Gt.b0m(U32.shrn(v, 24n))), Gf.le4(v))

def ISZ.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, t: Tr<z, out>) -> Y0.Isz<H2.AZ(d, z), n, out>:
  match t:
    case Tr{+W, +c, +mo, +hz, +hm}:
      +s = U32.from_nat(List.length(&2, U32, mo))
      +K = G.le32(c)
      +zs = BL.app(G.le32(s), [])
      +pre = BL.app(W, K)
      +L = Pk.lenn(W)
      +hzp = Equal.trans(List<&2, U32>, z, BL.app(W, BL.app(K, zs)), BL.app(pre, zs), hz, Equal.sym(List<&2, U32>, BL.app(pre, zs), BL.app(W, BL.app(K, zs)), Lk.app.assoc(W, K, zs)))
      +hlz = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(W, BL.app(K, zs))), Nat.add(L, 8n),
        Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(W, BL.app(K, zs)), hz),
        Lk.lenn.app(W, BL.app(K, zs)))
      +E1 = Equal.trans(Nat, U32.to_nat(n), Nat.add(L, 8n), 8n+L, Equal.trans(Nat, U32.to_nat(n), Pk.lenn(z), Nat.add(L, 8n), hn, hlz), Arr.C4.Nat.add_comm(L, 8n))
      +hsub = Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(4)), U32.to_nat(n), 8n+L, E1)
      +hp = Equal.trans(Nat, U32.to_nat((n - 4 : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(4)), Pk.lenn(pre),
        Arr.BP.U.sub(n, 4, hsub),
        Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(4)), 4n+L, Pk.lenn(pre),
          Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(4)), U32.to_nat(n), 8n+L, E1),
          Equal.trans(Nat, 4n+L, Nat.add(L, 4n), Pk.lenn(pre), Equal.sym(Nat, Nat.add(L, 4n), 4n+L, Arr.C4.Nat.add_comm(L, 4n)), Equal.sym(Nat, Pk.lenn(pre), Nat.add(L, 4n), Lk.lenn.app(W, K)))))
      +he = Equal.trans(Array<U32> & U32, Words.le32_at(H2.AZ(d, z), (n - 4 : U32)), (H2.AZ(d, z), By.b4(By.byte0(U32.and(U32.and(s, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(s, 24n), 255)))), (H2.AZ(d, z), s),
        H2.LE(d, hd, h2, z, hL, pre, zs, hzp, (n - 4 : U32), hp),
        Equal.cong(U32, Array<U32> & U32, u => (H2.AZ(d, z), u), By.b4(By.byte0(U32.and(U32.and(s, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(s, 24n), 255))), s, LE4(s)))
      +U = U64.up(32n, 1n)
      +hout = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U), Nat.is_lt(U32.to_nat(BL.len(out)), U), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, U), Pk.lenn(out), U32.to_nat(BL.len(out)), Equal.sym(Nat, U32.to_nat(BL.len(out)), Pk.lenn(out), Lk.OUT.n(out, ok))),
        Uw.uval(BL.len(out)))
      +hmo = Nt.lelt(Pk.lenn(mo), Pk.lenn(out), U, Nt.nlt.le(Pk.lenn(mo), Pk.lenn(out), hm), hout)
      +hs1 = Equal.trans(Nat, U32.to_nat(s), U32.to_nat(U32.from_nat(Pk.lenn(mo))), Pk.lenn(mo),
        Equal.cong(Nat, Nat, m => U32.to_nat(U32.from_nat(m)), List.length(&2, U32, mo), Pk.lenn(mo), H2.lenL(mo)),
        Uw.TNFN(Pk.lenn(mo), U, {==}, hmo))
      +hs = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U32.to_nat(s)), Nat.is_lt(Pk.lenn(out), Pk.lenn(mo)), False{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(Pk.lenn(out), x), U32.to_nat(s), Pk.lenn(mo), hs1), hm)
      Y0.Isz{s, he, hs}

# Exported: the file's last 4 bytes, read at n - 4, are at most |out|
def ISZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +v: G.Gzip<z, out>) -> Y0.Isz<H2.AZ(d, z), n, out>:
  ISZ.t(d, hd, h2, z, hL, n, hn, out, ok, TRZ(z, out, v))
