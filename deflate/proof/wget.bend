# The drive's window bytes: wdrive's get_bytes over an output window
# packr(d, os) reads os's bytes, masked, most recent first (GB); the
# window shown is their reverse (REV: List.reverse is Lk.rev_onto).
import Base
import ../wdrive.bend as Wd
import ../../byte-words/words.bend as Words
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# the list's packed bytes J .. J + k - 1, consed in turn onto acc
def GL(+rs: List<&2, U32>, k: Nat, +J: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      GL(rs, p, 1n+J, Con{Pk.Sp(rs, J), acc})

# the list's bytes masked, in order
def MM(rs: List<&2, U32>) -> List<&2, U32>:
  match rs:
    case Nil{}:
      []
    case Con{b, r}:
      Con{U32.and(b, 255), MM(r)}

# get_bytes over a packed list reads its bytes
def GU(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool},
    k: Nat, +J: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(k, J), Lk.Bd(d)) == True{} : Bool})
    -> {Wd.get_bytes(k, Wd.Gb{Arr.AR.toArr(Pk.packr(d, rs)), acc}, j) == Wd.Gb{Arr.AR.toArr(Pk.packr(d, rs)), GL(rs, k, J, acc)} : Wd.Gb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +t = Pk.packr(d, rs)
      +hJ = Nt.lelt(1n+J, 1n+Nat.add(p, J), Lk.Bd(d), Nt.le.addl(p, J), hb)
      +hJ0 = Pk.lt.pred(J, Lk.Bd(d), hJ)
      +b = Lk.bt(d, hd, t, Pk.packr.perf(d, rs), j, J, hj, hJ0)
      +rd = Pk.Read(d, rs, J, Pk.q4.lt(J, Arr.AR.P2(d), hJ0), hl)
      +c = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, J)), (Arr.AR.toArr(t), Pk.Sp(rs, J)), b,
        Equal.cong(U32, Array<U32> & U32, x => (Arr.AR.toArr(t), x), Pk.M.byte(d, t, J), Pk.Sp(rs, J), rd))
      +hb2 = Nt.lt.sub(Nat.add(p, 1n+J), 1n+Nat.add(p, J), Lk.Bd(d), Arr.C4.Nat.add_succ(p, J), hb)
      Equal.trans(Wd.Gb, Wd.get_bytes(p, Wd.gb_cons(Words.byte_at(Arr.AR.toArr(t), j), acc), (j + 1 : U32)), Wd.get_bytes(p, Wd.Gb{Arr.AR.toArr(t), Con{Pk.Sp(rs, J), acc}}, (j + 1 : U32)), Wd.Gb{Arr.AR.toArr(t), GL(rs, p, 1n+J, Con{Pk.Sp(rs, J), acc})},
        Equal.cong(Array<U32> & U32, Wd.Gb, r => Wd.get_bytes(p, Wd.gb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.Sp(rs, J)), c),
        GU(d, hd, h2, rs, hl, p, 1n+J, Con{Pk.Sp(rs, J), acc}, (j + 1 : U32), Lk.succ.ok(d, h2, j, J, hj, hJ), hb2))

# one more byte read is consed on top
def GL.s(+rs: List<&2, U32>, k: Nat, +J: Nat, +acc: List<&2, U32>) -> {GL(rs, 1n+k, J, acc) == Con{Pk.Sp(rs, Nat.add(k, J)), GL(rs, k, J, acc)} : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      +c : List<&2, U32> = Con{Pk.Sp(rs, J), acc}
      Equal.trans(List<&2, U32>, GL(rs, 1n+q, 1n+J, c), Con{Pk.Sp(rs, Nat.add(q, 1n+J)), GL(rs, q, 1n+J, c)}, Con{Pk.Sp(rs, 1n+Nat.add(q, J)), GL(rs, q, 1n+J, c)},
        GL.s(rs, q, 1n+J, c),
        Equal.cong(Nat, List<&2, U32>, x => Con{Pk.Sp(rs, x), GL(rs, q, 1n+J, c)}, Nat.add(q, 1n+J), 1n+Nat.add(q, J), Arr.C4.Nat.add_succ(q, J)))

# reads below |r| do not see the head
def GL.c(+b: U32, +r: List<&2, U32>, k: Nat, +J: Nat, +acc: List<&2, U32>, +h: {Nat.is_lt(Nat.add(k, J), 1n+Pk.lenn(r)) == True{} : Bool}) -> {GL(Con{b, r}, k, J, acc) == GL(r, k, J, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hJ = Nt.lelt(J, Nat.add(p, J), Pk.lenn(r), Nt.le.addl(p, J), h)
      +ne = Lk.lt.ne(J, Pk.lenn(r), hJ)
      +e = Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, J)), Nat.is_eq(J, Pk.lenn(r)), False{}, ne)
      +h2 = Nt.lt.sub(Nat.add(p, 1n+J), 1n+Nat.add(p, J), 1n+Pk.lenn(r), Arr.C4.Nat.add_succ(p, J), h)
      Equal.trans(List<&2, U32>, GL(Con{b, r}, p, 1n+J, Con{Pk.Sp(Con{b, r}, J), acc}), GL(Con{b, r}, p, 1n+J, Con{Pk.Sp(r, J), acc}), GL(r, p, 1n+J, Con{Pk.Sp(r, J), acc}),
        Equal.cong(U32, List<&2, U32>, x => GL(Con{b, r}, p, 1n+J, Con{x, acc}), Pk.Sp(Con{b, r}, J), Pk.Sp(r, J), e),
        GL.c(b, r, p, 1n+J, Con{Pk.Sp(r, J), acc}, h2))

# all of a list's bytes read from 0: the list masked
def GL.m(+rs: List<&2, U32>) -> {GL(rs, Pk.lenn(rs), 0n, []) == MM(rs) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +n = Pk.lenn(r)
      +z0 = Arr.C4.Nat.add_zero(n)
      +e1 = Equal.trans(U32, Pk.Sp(Con{b, r}, Nat.add(n, 0n)), Pk.Sp(Con{b, r}, n), U32.and(b, 255),
        Equal.cong(Nat, U32, x => Pk.Sp(Con{b, r}, x), Nat.add(n, 0n), n, z0),
        Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, n)), Nat.is_eq(n, n), True{}, Pk.eq.refl(n)))
      +hc = Nt.lt.sub(Nat.add(n, 0n), n, 1n+n, z0, Lk.lt.self(n))
      +e2 = Equal.trans(List<&2, U32>, GL(Con{b, r}, n, 0n, []), GL(r, n, 0n, []), MM(r), GL.c(b, r, n, 0n, [], hc), GL.m(r))
      Equal.trans(List<&2, U32>, GL(Con{b, r}, 1n+n, 0n, []), Con{Pk.Sp(Con{b, r}, Nat.add(n, 0n)), GL(Con{b, r}, n, 0n, [])}, Con{U32.and(b, 255), MM(r)},
        GL.s(Con{b, r}, n, 0n, []),
        Equal.trans(List<&2, U32>, Con{Pk.Sp(Con{b, r}, Nat.add(n, 0n)), GL(Con{b, r}, n, 0n, [])}, Con{U32.and(b, 255), GL(Con{b, r}, n, 0n, [])}, Con{U32.and(b, 255), MM(r)},
          Equal.cong(U32, List<&2, U32>, x => Con{x, GL(Con{b, r}, n, 0n, [])}, Pk.Sp(Con{b, r}, Nat.add(n, 0n)), U32.and(b, 255), e1),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(b, 255), l}, GL(Con{b, r}, n, 0n, []), MM(r), e2)))

# Exported: an output window's bytes, read as dw_after reads them
def GB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat},
    +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool})
    -> {Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), []}, 0) == Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), MM(os)} : Wd.Gb}:
  +n = Pk.lenn(os)
  Equal.trans(Wd.Gb, Wd.get_bytes(U32.to_nat(pos), Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), []}, 0), Wd.get_bytes(n, Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), []}, 0), Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), MM(os)},
    Equal.cong(Nat, Wd.Gb, k => Wd.get_bytes(k, Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), []}, 0), U32.to_nat(pos), n, hp),
    Equal.trans(Wd.Gb, Wd.get_bytes(n, Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), []}, 0), Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), GL(os, n, 0n, [])}, Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), MM(os)},
      GU(d, hd, h2, os, hl, n, 0n, [], 0, {==}, Nt.lt.sub(Nat.add(n, 0n), n, Lk.Bd(d), Arr.C4.Nat.add_zero(n), hl)),
      Equal.cong(List<&2, U32>, Wd.Gb, l => Wd.Gb{Arr.AR.toArr(Pk.packr(d, os)), l}, GL(os, n, 0n, []), MM(os), GL.m(os))))

# Exported: List.reverse is rev_onto
def REV(xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      REV(t, Con{h, acc})
