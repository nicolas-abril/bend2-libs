# List lemmas for decode_verified's window copy (gzip.bend's dv_put): a
# window's bytes from the copied end, the copied prefix grown, its length.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

def D0(+xs: List<&2, U32>) -> {List.drop(&2, U32, xs, 0n) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# a take of a take at least as long
def TTK(+ys: List<&2, U32>, +M: Nat, +K: Nat, +h: {Nat.is_lt(M, K) == False{} : Bool}) -> {List.take(&2, U32, List.take(&2, U32, ys, M), K) == List.take(&2, U32, ys, K) : List<&2, U32>}:
  match ys M K:
    case Nil{} _ _:
      {==}
    case Con{+x, +t} 0n 0n:
      {==}
    case Con{+x, +t} 0n 1n+(+k):
      Arr.C1.Bool.clash.tf({List.take(&2, U32, List.take(&2, U32, Con{x, t}, 0n), 1n+k) == List.take(&2, U32, Con{x, t}, 1n+k) : List<&2, U32>}, h)
    case Con{+x, +t} 1n+(+m) 0n:
      {==}
    case Con{+x, +t} 1n+(+m) 1n+(+k):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, List.take(&2, U32, t, m), k), List.take(&2, U32, t, k), TTK(t, m, k, h))

def LTI(+P: Nat) -> {Nat.is_lt(P, P) == False{} : Bool}:
  match P:
    case 0n:
      {==}
    case 1n+(+p):
      LTI(p)

def TT1(+xs: List<&2, U32>, +P: Nat) -> {List.take(&2, U32, List.take(&2, U32, xs, P), P) == List.take(&2, U32, xs, P) : List<&2, U32>}:
  TTK(xs, P, P, LTI(P))

def H0(+ys: List<&2, U32>, +M: Nat, +K: Nat, +hM: {Nat.is_lt(M, K) == False{} : Bool}) -> {List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, ys, M), 0n), K) == List.take(&2, U32, List.drop(&2, U32, ys, 0n), K) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, ys, M), 0n), K), List.take(&2, U32, List.take(&2, U32, ys, M), K), List.take(&2, U32, List.drop(&2, U32, ys, 0n), K),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, K), List.drop(&2, U32, List.take(&2, U32, ys, M), 0n), List.take(&2, U32, ys, M), D0(List.take(&2, U32, ys, M))),
    Equal.trans(List<&2, U32>, List.take(&2, U32, List.take(&2, U32, ys, M), K), List.take(&2, U32, ys, K), List.take(&2, U32, List.drop(&2, U32, ys, 0n), K), TTK(ys, M, K, hM),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, K), ys, List.drop(&2, U32, ys, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, ys, 0n), ys, D0(ys)))))

# drop P is drop B then drop P - B
def DD(+out: List<&2, U32>, +B: Nat, +P: Nat, +hBP: {Nat.is_lt(P, B) == False{} : Bool}) -> {List.drop(&2, U32, out, P) == List.drop(&2, U32, List.drop(&2, U32, out, B), Nat.sub(P, B)) : List<&2, U32>}:
  match out B P:
    case Nil{} _ _:
      {==}
    case Con{+x, +t} 0n 0n:
      {==}
    case Con{+x, +t} 0n 1n+(+p):
      {==}
    case Con{+x, +t} 1n+(+b) 0n:
      Arr.C1.Bool.clash.tf({List.drop(&2, U32, Con{x, t}, 0n) == List.drop(&2, U32, List.drop(&2, U32, Con{x, t}, 1n+b), Nat.sub(0n, 1n+b)) : List<&2, U32>}, hBP)
    case Con{+x, +t} 1n+(+b) 1n+(+p):
      DD(t, b, p, hBP)

# the K bytes from Q of a take of M, M >= Q + K, are ys's
def H(+ys: List<&2, U32>, +M: Nat, +Q: Nat, +K: Nat, +hM: {Nat.is_lt(M, Nat.add(Q, K)) == False{} : Bool}) -> {List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, ys, M), Q), K) == List.take(&2, U32, List.drop(&2, U32, ys, Q), K) : List<&2, U32>}:
  match ys M Q:
    case Nil{} _ _:
      {==}
    case Con{+x, +t} 0n 0n:
      H0(Con{x, t}, 0n, K, hM)
    case Con{+x, +t} 1n+(+m) 0n:
      H0(Con{x, t}, 1n+m, K, hM)
    case Con{+x, +t} 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, Con{x, t}, 0n), 1n+q), K) == List.take(&2, U32, List.drop(&2, U32, Con{x, t}, 1n+q), K) : List<&2, U32>}, hM)
    case Con{+x, +t} 1n+(+m) 1n+(+q):
      H(t, m, q, K, hM)

def TDT(+out: List<&2, U32>, +B: Nat, +M: Nat, +P: Nat, +K: Nat, +hBP: {Nat.is_lt(P, B) == False{} : Bool}, +hM: {Nat.is_lt(M, Nat.add(Nat.sub(P, B), K)) == False{} : Bool}) -> {List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, List.drop(&2, U32, out, B), M), Nat.sub(P, B)), K) == List.take(&2, U32, List.drop(&2, U32, out, P), K) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, List.drop(&2, U32, out, B), M), Nat.sub(P, B)), K), List.take(&2, U32, List.drop(&2, U32, List.drop(&2, U32, out, B), Nat.sub(P, B)), K), List.take(&2, U32, List.drop(&2, U32, out, P), K),
    H(List.drop(&2, U32, out, B), M, Nat.sub(P, B), K, hM),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, K), List.drop(&2, U32, List.drop(&2, U32, out, B), Nat.sub(P, B)), List.drop(&2, U32, out, P), Equal.sym(List<&2, U32>, List.drop(&2, U32, out, P), List.drop(&2, U32, List.drop(&2, U32, out, B), Nat.sub(P, B)), DD(out, B, P, hBP))))

# the copied prefix grown by the next K bytes
def ROG(+out: List<&2, U32>, +P: Nat, +K: Nat, +acc: List<&2, U32>) -> {Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, out, P), K), Lk.rev_onto(List.take(&2, U32, out, P), acc)) == Lk.rev_onto(List.take(&2, U32, out, Nat.add(P, K)), acc) : List<&2, U32>}:
  match out P:
    case Nil{} 0n:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Nil{} 1n+(+p):
      {==}
    case Con{+x, +t} 1n+(+p):
      ROG(t, p, K, Con{x, acc})

def ROA(+out: List<&2, U32>, +P: Nat, +K: Nat) -> {Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, out, P), K), Lk.rev_onto(List.take(&2, U32, out, P), [])) == Lk.rev_onto(List.take(&2, U32, out, Nat.add(P, K)), []) : List<&2, U32>}:
  ROG(out, P, K, [])

# a take no longer than the list
def TK(+xs: List<&2, U32>, +M: Nat, +h: {Nat.is_lt(Pk.lenn(xs), M) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, xs, M)) == M : Nat}:
  match xs M:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+m):
      Arr.C1.Bool.clash.tf({Pk.lenn(List.take(&2, U32, [], 1n+m)) == 1n+m : Nat}, h)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+m):
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(List.take(&2, U32, t, m)), m, TK(t, m, h))

def LTK(+out: List<&2, U32>, +P: Nat, +h: {Nat.is_lt(Pk.lenn(out), P) == False{} : Bool}) -> {Pk.lenn(Lk.rev_onto(List.take(&2, U32, out, P), [])) == P : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(List.take(&2, U32, out, P), [])), Pk.lenn(List.take(&2, U32, out, P)), P, Lk.ro.len0(List.take(&2, U32, out, P)), TK(out, P, h))

def TALL(+out: List<&2, U32>) -> {List.take(&2, U32, out, Pk.lenn(out)) == out : List<&2, U32>}:
  match out:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, t, Pk.lenn(t)), t, TALL(t))

def TKD(+out: List<&2, U32>, +B: Nat, +M: Nat, +h: {Nat.is_lt(Pk.lenn(out), Nat.add(B, M)) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, List.drop(&2, U32, out, B), M)) == M : Nat}:
  match out B:
    case Nil{} 0n:
      TK([], M, h)
    case Con{+x, +t} 0n:
      TK(Con{x, t}, M, h)
    case Nil{} 1n+(+b):
      Arr.C1.Bool.clash.tf({Pk.lenn(List.take(&2, U32, List.drop(&2, U32, [], 1n+b), M)) == M : Nat}, h)
    case Con{+x, +t} 1n+(+b):
      TKD(t, b, M, h)
