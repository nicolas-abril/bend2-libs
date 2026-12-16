# SPEC.bend's parses are unique (soundness plan S0, xsd 3), the stream: a
# byte string begins with at most one DEFLATE stream (the same output and
# the same tail: the blocks read the same bits whatever follows, and the
# padding after the last block is fixed by the byte boundary), and what
# follows a stream is not read (list facts: Inflate reads the first n
# bytes, which are the bytes before the tail).
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./decoder.bend as Dc
import ./su1.bend as U
import ./su3.bend as U3
import ./su4.bend as U4
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Lists of bytes
# --------------

def bo.app(+a: List<&2, U32>, +b: List<&2, U32>) -> {Sp.bits_of(List.append(&2, U32, a, b)) == List.append(&2, Bool, Sp.bits_of(a), Sp.bits_of(b)) : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(List<&2, Bool>, List.append(&2, Bool, Sp.byte_bits(8n, h), Sp.bits_of(List.append(&2, U32, t, b))), List.append(&2, Bool, Sp.byte_bits(8n, h), List.append(&2, Bool, Sp.bits_of(t), Sp.bits_of(b))), List.append(&2, Bool, List.append(&2, Bool, Sp.byte_bits(8n, h), Sp.bits_of(t)), Sp.bits_of(b)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, w => List.append(&2, Bool, Sp.byte_bits(8n, h), w), Sp.bits_of(List.append(&2, U32, t, b)), List.append(&2, Bool, Sp.bits_of(t), Sp.bits_of(b)), bo.app(t, b)),
        Equal.sym(List<&2, Bool>, List.append(&2, Bool, List.append(&2, Bool, Sp.byte_bits(8n, h), Sp.bits_of(t)), Sp.bits_of(b)), List.append(&2, Bool, Sp.byte_bits(8n, h), List.append(&2, Bool, Sp.bits_of(t), Sp.bits_of(b))), U.assoc(Bool, Sp.byte_bits(8n, h), Sp.bits_of(t), Sp.bits_of(b))))

def td(+z: List<&2, U32>, +n: Nat) -> {List.append(&2, U32, List.take(&2, U32, z, n), List.drop(&2, U32, z, n)) == z : List<&2, U32>}:
  match z n:
    case Nil{} n:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      U.con.eq(U32, h, h, List.append(&2, U32, List.take(&2, U32, t, p), List.drop(&2, U32, t, p)), t, {==}, td(t, p))

def tk.app(+s: List<&2, U32>, +u: List<&2, U32>) -> {List.take(&2, U32, List.append(&2, U32, s, u), List.length(&2, U32, s)) == s : List<&2, U32>}:
  match s:
    case Nil{}:
      match u:
        case Nil{}:
          {==}
        case Con{+h, +t}:
          {==}
    case Con{+h, +t}:
      U.con.eq(U32, h, h, List.take(&2, U32, List.append(&2, U32, t, u), List.length(&2, U32, t)), t, {==}, tk.app(t, u))

def dp.app(+s: List<&2, U32>, +u: List<&2, U32>) -> {List.drop(&2, U32, List.append(&2, U32, s, u), List.length(&2, U32, s)) == u : List<&2, U32>}:
  match s:
    case Nil{}:
      match u:
        case Nil{}:
          {==}
        case Con{+h, +t}:
          {==}
    case Con{+h, +t}:
      dp.app(t, u)

def bo.r8(+ys: List<&2, U32>) -> {Dc.r8(List.length(&2, Bool, Sp.bits_of(ys))) == 0n : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Dc.r8(List.length(&2, Bool, Sp.bits_of(Con{h, t}))), Dc.r8(Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t)))), 0n, Equal.cong(Nat, Nat, w => Dc.r8(w), List.length(&2, Bool, Sp.bits_of(Con{h, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), U4.bo.cons(h, t)), bo.r8(t))

def bo.len.inj(+a: List<&2, U32>, +b: List<&2, U32>, +e: {List.length(&2, Bool, Sp.bits_of(a)) == List.length(&2, Bool, Sp.bits_of(b)) : Nat}) -> {List.length(&2, U32, a) == List.length(&2, U32, b) : Nat}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+h, +t}:
      Nt.clash0({0n == 1n+List.length(&2, U32, t) : Nat}, Nat.add(7n, List.length(&2, Bool, Sp.bits_of(t))), Equal.trans(Nat, 0n, List.length(&2, Bool, Sp.bits_of(Con{h, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), e, U4.bo.cons(h, t)))
    case Con{+h, +t} Nil{}:
      Nt.clash0({1n+List.length(&2, U32, t) == 0n : Nat}, Nat.add(7n, List.length(&2, Bool, Sp.bits_of(t))), Equal.trans(Nat, 0n, List.length(&2, Bool, Sp.bits_of(Con{h, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), Equal.sym(Nat, List.length(&2, Bool, Sp.bits_of(Con{h, t})), 0n, e), U4.bo.cons(h, t)))
    case Con{+h, +t} Con{+g, +u}:
      +e2 = Equal.trans(Nat, Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), List.length(&2, Bool, Sp.bits_of(Con{h, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(u))), Equal.sym(Nat, List.length(&2, Bool, Sp.bits_of(Con{h, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), U4.bo.cons(h, t)),
        Equal.trans(Nat, List.length(&2, Bool, Sp.bits_of(Con{h, t})), List.length(&2, Bool, Sp.bits_of(Con{g, u})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(u))), e, U4.bo.cons(g, u)))
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, t), List.length(&2, U32, u), bo.len.inj(t, u, U.add.cancel(8n, List.length(&2, Bool, Sp.bits_of(t)), List.length(&2, Bool, Sp.bits_of(u)), e2)))

def lt.irr(+a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  Nt.le.flip(a, a, Nt.le.refl(a))

# two suffixes of one list, of one length, are one
def sfx(+z: List<&2, U32>, +n1: Nat, +n2: Nat, +e: {List.length(&2, U32, List.drop(&2, U32, z, n1)) == List.length(&2, U32, List.drop(&2, U32, z, n2)) : Nat}) -> {List.drop(&2, U32, z, n1) == List.drop(&2, U32, z, n2) : List<&2, U32>}:
  match z n1 n2:
    case Nil{} n1 n2:
      {==}
    case Con{+h, +t} 0n 0n:
      {==}
    case Con{+h, +t} 0n 1n+(+q):
      +x = Nt.le.rw(1n+List.length(&2, U32, t), List.length(&2, U32, List.drop(&2, U32, t, q)), List.length(&2, U32, t), e, U4.dp.le(t, q))
      Arr.C1.Bool.clash.ft({Con{h, t} == List.drop(&2, U32, t, q) : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(List.length(&2, U32, t), List.length(&2, U32, t)), True{}, Equal.sym(Bool, Nat.is_lt(List.length(&2, U32, t), List.length(&2, U32, t)), False{}, lt.irr(List.length(&2, U32, t))), x))
    case Con{+h, +t} 1n+(+p) 0n:
      +x = Nt.le.rw(1n+List.length(&2, U32, t), List.length(&2, U32, List.drop(&2, U32, t, p)), List.length(&2, U32, t), Equal.sym(Nat, List.length(&2, U32, List.drop(&2, U32, t, p)), 1n+List.length(&2, U32, t), e), U4.dp.le(t, p))
      Arr.C1.Bool.clash.ft({List.drop(&2, U32, t, p) == Con{h, t} : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(List.length(&2, U32, t), List.length(&2, U32, t)), True{}, Equal.sym(Bool, Nat.is_lt(List.length(&2, U32, t), List.length(&2, U32, t)), False{}, lt.irr(List.length(&2, U32, t))), x))
    case Con{+h, +t} 1n+(+p) 1n+(+q):
      sfx(t, p, q, e)

# The stream
# ----------

def pr.eq(+o1: List<&2, U32>, +t1: List<&2, U32>, +o2: List<&2, U32>, +t2: List<&2, U32>, +eo: {o1 == o2 : List<&2, U32>}, +et: {t1 == t2 : List<&2, U32>}) -> {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}:
  %eo : {(o1, t1) == (_, t2) : List<&2, U32> & List<&2, U32>}
  %et : {(o1, t1) == (o1, _) : List<&2, U32> & List<&2, U32>}
  {==}

def z.bits(+z: List<&2, U32>, +n: Nat) -> {List.append(&2, Bool, Sp.bits_of(List.take(&2, U32, z, n)), Sp.bits_of(List.drop(&2, U32, z, n))) == Sp.bits_of(z) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(List.take(&2, U32, z, n)), Sp.bits_of(List.drop(&2, U32, z, n))), Sp.bits_of(List.append(&2, U32, List.take(&2, U32, z, n), List.drop(&2, U32, z, n))), Sp.bits_of(z),
    Equal.sym(List<&2, Bool>, Sp.bits_of(List.append(&2, U32, List.take(&2, U32, z, n), List.drop(&2, U32, z, n))), List.append(&2, Bool, Sp.bits_of(List.take(&2, U32, z, n)), Sp.bits_of(List.drop(&2, U32, z, n))), bo.app(List.take(&2, U32, z, n), List.drop(&2, U32, z, n))),
    Equal.cong(List<&2, U32>, List<&2, Bool>, x => Sp.bits_of(x), List.append(&2, U32, List.take(&2, U32, z, n), List.drop(&2, U32, z, n)), z, td(z, n)))

def inflate.u(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +z: List<&2, U32>, +o1: List<&2, U32>, +t1: List<&2, U32>, +o2: List<&2, U32>, +t2: List<&2, U32>, +v1: Sp.Inflate<z, o1, t1>, +v2: Sp.Inflate<z, o2, t2>) -> {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}:
  match v1:
    case Sp.Inflate{+n1, +hb1, +pad1, +bl1, +hp1, +ht1}:
      match v2:
        case Sp.Inflate{+n2, +hb2, +pad2, +bl2, +hp2, +ht2}:
          +T1 = List.take(&2, U32, z, n1)
          +T2 = List.take(&2, U32, z, n2)
          +Y1 = Sp.bits_of(List.drop(&2, U32, z, n1))
          +Y2 = Sp.bits_of(List.drop(&2, U32, z, n2))
          +e = Equal.trans(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(T1), Y1), Sp.bits_of(z), List.append(&2, Bool, Sp.bits_of(T2), Y2), z.bits(z, n1), Equal.sym(List<&2, Bool>, List.append(&2, Bool, Sp.bits_of(T2), Y2), Sp.bits_of(z), z.bits(z, n2)))
          +hy1 = bo.r8(List.drop(&2, U32, z, n1))
          +hy2 = bo.r8(List.drop(&2, U32, z, n2))
          +u = U4.blocks.u(1n+U4.bsz([], Sp.bits_of(T1), o1, pad1, bl1), P, eP, [], Sp.bits_of(T1), o1, pad1, bl1, [], Sp.bits_of(T2), o2, pad2, bl2, {==}, Y1, Y2, hy1, hy2, e, Nt.lt.self2(U4.bsz([], Sp.bits_of(T1), o1, pad1, bl1)))
          +eo = U.fst({o1 == o2 : List<&2, U32>}, U4.T2(pad1, Y1, pad2, Y2), u)
          +E = U.snd({o1 == o2 : List<&2, U32>}, U4.T2(pad1, Y1, pad2, Y2), u)
          +epl = U4.pad.eq(pad1, Y1, pad2, Y2, hp1, hp2, hy1, hy2, E)
          +eY = U.snd({pad1 == pad2 : List<&2, Bool>}, {Y1 == Y2 : List<&2, Bool>}, U.cancel(Bool, pad1, Y1, pad2, Y2, epl, E))
          +eD = sfx(z, n1, n2, bo.len.inj(List.drop(&2, U32, z, n1), List.drop(&2, U32, z, n2), Equal.cong(List<&2, Bool>, Nat, x => List.length(&2, Bool, x), Y1, Y2, eY)))
          +et = Equal.trans(List<&2, U32>, t1, List.drop(&2, U32, z, n1), t2, ht1, Equal.trans(List<&2, U32>, List.drop(&2, U32, z, n1), List.drop(&2, U32, z, n2), t2, eD, Equal.sym(List<&2, U32>, t2, List.drop(&2, U32, z, n2), ht2)))
          pr.eq(o1, t1, o2, t2, eo, et)

# Self-delimiting
# ---------------

# the bytes before a stream's tail are the bytes it reads
def tk.tail(+s: List<&2, U32>, +t: List<&2, U32>, +n: Nat, +ht: {t == List.drop(&2, U32, List.append(&2, U32, s, t), n) : List<&2, U32>}) -> {List.take(&2, U32, List.append(&2, U32, s, t), n) == s : List<&2, U32>}:
  +x = List.append(&2, U32, s, t)
  +e = Equal.trans(List<&2, U32>, List.append(&2, U32, List.take(&2, U32, x, n), t), x, x,
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.take(&2, U32, x, n), t), List.append(&2, U32, List.take(&2, U32, x, n), List.drop(&2, U32, x, n)), x,
      Equal.cong(List<&2, U32>, List<&2, U32>, w => List.append(&2, U32, List.take(&2, U32, x, n), w), t, List.drop(&2, U32, x, n), ht), td(x, n)), {==})
  U.fst({List.take(&2, U32, x, n) == s : List<&2, U32>}, {t == t : List<&2, U32>}, U.cancel.r(U32, List.take(&2, U32, x, n), t, s, t, {==}, e))

def tr.bl(+x1: List<&2, U32>, +x2: List<&2, U32>, +e: {x2 == x1 : List<&2, U32>}, +o: List<&2, U32>, +p: List<&2, Bool>, +kd: Sp.Blocks<[], Sp.bits_of(x2), o, p>) -> Sp.Blocks<[], Sp.bits_of(x1), o, p>:
  %e : Sp.Blocks<[], Sp.bits_of(_), o, p>
  kd

def tr.ib(+x1: List<&2, U32>, +x2: List<&2, U32>, +e: {x2 == x1 : List<&2, U32>}, +h: {Sp.is_bytes(x2) == True{} : Bool}) -> {Sp.is_bytes(x1) == True{} : Bool}:
  %e : {Sp.is_bytes(_) == True{} : Bool}
  h

def inflate.tail(+s: List<&2, U32>, +t: List<&2, U32>, +u: List<&2, U32>, +o: List<&2, U32>, +v: Sp.Inflate<List.append(&2, U32, s, t), o, t>) -> Sp.Inflate<List.append(&2, U32, s, u), o, u>:
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +X = List.take(&2, U32, List.append(&2, U32, s, t), n)
      +X2 = List.take(&2, U32, List.append(&2, U32, s, u), List.length(&2, U32, s))
      +eX = Equal.trans(List<&2, U32>, X, s, X2, tk.tail(s, t, n, ht), Equal.sym(List<&2, U32>, X2, s, tk.app(s, u)))
      Sp.Inflate{List.length(&2, U32, s), tr.ib(X2, X, eX, hb), pad, tr.bl(X2, X, eX, o, pad, bl), hp, Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, s, u), List.length(&2, U32, s)), u, dp.app(s, u))}
