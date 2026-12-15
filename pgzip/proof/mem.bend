# Members (PAR-PLAN.md, lemma 7): a member's blocks start from an empty
# history, so they decode the same after any history and write bytes
# (reset: no window, no marker, crosses a member start); and a gzip
# file's members split at every member boundary (split, join), each part
# decoding to its share of the output.
import Base
import ../../deflate/SPEC.bend as S
import ../../gzip-frame/SPEC.bend as G
import ../specx.bend as X
import ./lst.bend as Ls
import ./run.bend as Rn
import ./pext.bend as Pe
import ./valid.bend as Va
import ./sz.bend as Z
import ../../proof-kit/array.bend as Arr

def msz(-bytes: List<&2, U32>, -out: List<&2, U32>, -tail: List<&2, U32>, k: G.Members<bytes, out, tail>) -> Nat:
  X.mlen(bytes, out, tail, k)

def gsz(-bytes: List<&2, U32>, -out: List<&2, U32>, k: G.Gzip<bytes, out>) -> Nat:
  match k:
    case G.One{+m}:
      0n
    case G.Many{+o1, +rest, +m, +o2, +k2, +ho}:
      1n+gsz(rest, o2, k2)

def cast.mem(+a: List<&2, U32>, +b: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +e: {b == a : List<&2, U32>}, +k: G.Members<b, out, tail>) -> G.Members<a, out, tail>:
  %e : G.Members<_, out, tail>
  k

def cast.memo(+bytes: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +tail: List<&2, U32>, +e: {b == a : List<&2, U32>}, +k: G.Members<bytes, b, tail>) -> G.Members<bytes, a, tail>:
  %e : G.Members<bytes, _, tail>
  k

# members, then members
def join(fu: Nat, +b: List<&2, U32>, +o1: List<&2, U32>, +r: List<&2, U32>, +o2: List<&2, U32>, +t: List<&2, U32>, +k1: G.Members<b, o1, r>, +hf: {Nat.is_lt(msz(b, o1, r, k1), fu) == True{} : Bool}, +k2: G.Members<r, o2, t>) -> G.Members<b, List.append(&2, U32, o1, o2), t>:
  match fu k1:
    case 0n k1:
      Rn.lt0.no(G.Members<b, List.append(&2, U32, o1, o2), t>, msz(b, o1, r, k1), hf)
    case 1n+(+u) G.Nomore{+hb, +ho}:
      +eo = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, o2), o1, [], ho)
      cast.mem(b, r, List.append(&2, U32, o1, o2), t, Equal.sym(List<&2, U32>, b, r, hb), cast.memo(r, List.append(&2, U32, o1, o2), o2, t, Equal.sym(List<&2, U32>, List.append(&2, U32, o1, o2), o2, eo), k2))
    case 1n+(+u) G.More{+p1, +rest, +m, +p2, +k, +ho}:
      +eo = Equal.trans(List<&2, U32>, List.append(&2, U32, o1, o2), List.append(&2, U32, List.append(&2, U32, p1, p2), o2), List.append(&2, U32, p1, List.append(&2, U32, p2, o2)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, o2), o1, List.append(&2, U32, p1, p2), ho),
        Ls.app.assoc(p1, p2, o2))
      G.More{p1, rest, m, List.append(&2, U32, p2, o2), join(u, rest, p2, r, o2, t, k, hf, k2), eo}

def join0(+b: List<&2, U32>, +o1: List<&2, U32>, +r: List<&2, U32>, +o2: List<&2, U32>, +t: List<&2, U32>, +k1: G.Members<b, o1, r>, +k2: G.Members<r, o2, t>) -> G.Members<b, List.append(&2, U32, o1, o2), t>:
  join(1n+msz(b, o1, r, k1), b, o1, r, o2, t, k1, Rn.lt.self(msz(b, o1, r, k1)), k2)

def split.cons(+p: Nat, +b: List<&2, U32>, +out: List<&2, U32>, +t: List<&2, U32>, +p1: List<&2, U32>, +rest: List<&2, U32>, +m: G.Member<b, p1, rest>, +p2: List<&2, U32>, +ho: {out == List.append(&2, U32, p1, p2) : List<&2, U32>}, s: X.MSplit<rest, p2, t, p>) -> X.MSplit<b, out, t, 1n+p>:
  match s:
    case X.MSplit{+q1, +r, +k1, +hn, +q2, +k2, +e}:
      +eo = Equal.trans(List<&2, U32>, out, List.append(&2, U32, p1, p2), List.append(&2, U32, List.append(&2, U32, p1, q1), q2), ho,
        Equal.trans(List<&2, U32>, List.append(&2, U32, p1, p2), List.append(&2, U32, p1, List.append(&2, U32, q1, q2)), List.append(&2, U32, List.append(&2, U32, p1, q1), q2),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, p1, z), p2, List.append(&2, U32, q1, q2), e),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, p1, q1), q2), List.append(&2, U32, p1, List.append(&2, U32, q1, q2)), Ls.app.assoc(p1, q1, q2))))
      X.MSplit{List.append(&2, U32, p1, q1), r, G.More{p1, rest, m, q1, k1, {==}}, Equal.cong(Nat, Nat, z => 1n+z, X.mlen(rest, q1, r, k1), p, hn), q2, k2, eo}

# members, cut after the first n
def split(n: Nat, +b: List<&2, U32>, +out: List<&2, U32>, +t: List<&2, U32>, +k: G.Members<b, out, t>, +hn: {Nat.is_le(n, X.mlen(b, out, t, k)) == True{} : Bool}) -> X.MSplit<b, out, t, n>:
  match n k:
    case 0n k:
      X.MSplit{[], b, G.Nomore{{==}, {==}}, {==}, out, k, {==}}
    case 1n+(+p) G.Nomore{+hb, +ho}:
      Arr.C1.Bool.clash.ft(X.MSplit<b, out, t, 1n+p>, hn)
    case 1n+(+p) G.More{+p1, +rest, +m, +p2, +k2, +ho}:
      split.cons(p, b, out, t, p1, rest, m, p2, ho, split(p, rest, p2, t, k2, hn))

# a gzip file is its members, then nothing
def gzip.members(fu: Nat, +b: List<&2, U32>, +out: List<&2, U32>, +g: G.Gzip<b, out>, +hf: {Nat.is_lt(gsz(b, out, g), fu) == True{} : Bool}) -> G.Members<b, out, []>:
  match fu g:
    case 0n g:
      Rn.lt0.no(G.Members<b, out, []>, gsz(b, out, g), hf)
    case 1n+(+u) G.One{+m}:
      G.More{out, [], m, [], G.Nomore{{==}, {==}}, Equal.sym(List<&2, U32>, List.append(&2, U32, out, []), out, Ls.app.nil(out))}
    case 1n+(+u) G.Many{+o1, +rest, +m, +o2, +k, +ho}:
      G.More{o1, rest, m, o2, gzip.members(u, rest, o2, k, hf), ho}

def gzip.members0(+b: List<&2, U32>, +out: List<&2, U32>, +g: G.Gzip<b, out>) -> G.Members<b, out, []>:
  gzip.members(1n+gsz(b, out, g), b, out, g, Rn.lt.self(gsz(b, out, g)))

# a stream decodes the same after any history, to bytes
def cast.blocks(+a: List<&2, U32>, +b: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +e: {b == a : List<&2, U32>}, +k: S.Blocks<b, bits, o2, rest>) -> S.Blocks<a, bits, o2, rest>:
  %e : S.Blocks<_, bits, o2, rest>
  k

def reset(+bytes: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +v: S.Inflate<bytes, out, tail>, +h: List<&2, U32>) -> X.Reset<bytes, h, out>:
  match v:
    case S.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +bits = S.bits_of(List.take(&2, U32, bytes, n))
      X.Reset{n, pad, cast.blocks(h, List.append(&2, U32, h, []), bits, List.append(&2, U32, h, out), pad, Ls.app.nil(h), Pe.blocks.ext0(h, [], bits, out, pad, bl)), Va.blocks.ib(1n+Z.bsz([], bits, out, pad, bl), [], bits, out, pad, bl, {==}, Rn.lt.self(Z.bsz([], bits, out, pad, bl)))}
