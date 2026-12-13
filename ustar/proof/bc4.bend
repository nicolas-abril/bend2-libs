# conforms, part 4: a block bsd_block.of(H) (the checksum filled in) of a
# 512-byte H is MArchive's Blk (BLKG), given H's magic, version, type flag
# and 8 spaces in the checksum field, every byte a byte: fields below the
# checksum are H's (BLO), fields past it too (BHI, BAT), the checksum field
# is odig(6, sum(H)) then NUL and space (BCK), and its octal is the
# checksum of the block (CKS: H's sum below 8^6, the 8 spaces counting 256).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./sl.bend as SL
import ./tar2.bend as T2
import ./bs1.bend as B1
import ./bs5.bend as B5
import ./bh1.bend as H1
import ./bc1.bend as C1

# Lists
# -----

def DRA(T: List<&2, U32>, +Z: List<&2, U32>, o: Nat, +h: {Nat.is_lt(o, 1n+List.length(&2, U32, T)) == True{} : Bool}) -> {List.drop(&2, U32, List.append(&2, U32, T, Z), o) == List.append(&2, U32, List.drop(&2, U32, T, o), Z) : List<&2, U32>}:
  match T o:
    case Nil{} 0n:
      SL.DR0(Z)
    case Nil{} 1n+p:
      Nt.nolt0({List.drop(&2, U32, Z, 1n+p) == List.append(&2, U32, List.drop(&2, U32, [], 1n+p), Z) : List<&2, U32>}, p, h)
    case b <> t 0n:
      {==}
    case b <> t 1n+(+p):
      DRA(t, Z, p, h)

def TKA(X: List<&2, U32>, +Z: List<&2, U32>, k: Nat, +h: {Nat.is_lt(k, 1n+List.length(&2, U32, X)) == True{} : Bool}) -> {List.take(&2, U32, List.append(&2, U32, X, Z), k) == List.take(&2, U32, X, k) : List<&2, U32>}:
  match X k:
    case Nil{} 0n:
      SL.TK0(Z)
    case Nil{} 1n+p:
      Nt.nolt0({List.take(&2, U32, Z, 1n+p) == List.take(&2, U32, [], 1n+p) : List<&2, U32>}, p, h)
    case b <> t 0n:
      {==}
    case +b <> +t 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => b <> z, List.take(&2, U32, List.append(&2, U32, t, Z), p), List.take(&2, U32, t, p), TKA(t, Z, p, h))

# a field within A, A before Z
def FAP(+A: List<&2, U32>, +Z: List<&2, U32>, +o: Nat, +k: Nat, +h1: {Nat.is_lt(o, 1n+List.length(&2, U32, A)) == True{} : Bool}, +h2: {Nat.is_lt(k, 1n+List.length(&2, U32, List.drop(&2, U32, A, o))) == True{} : Bool}) -> {U.field(List.append(&2, U32, A, Z), o, k) == U.field(A, o, k) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, List.append(&2, U32, A, Z), o), k), List.take(&2, U32, List.append(&2, U32, List.drop(&2, U32, A, o), Z), k), List.take(&2, U32, List.drop(&2, U32, A, o), k),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, k), List.drop(&2, U32, List.append(&2, U32, A, Z), o), List.append(&2, U32, List.drop(&2, U32, A, o), Z), DRA(A, Z, o, h1)),
    TKA(List.drop(&2, U32, A, o), Z, k, h2))

def TDH(H: List<&2, U32>, n: Nat) -> {List.append(&2, U32, List.take(&2, U32, H, n), List.drop(&2, U32, H, n)) == H : List<&2, U32>}:
  match H n:
    case Nil{} _:
      {==}
    case b <> t 0n:
      {==}
    case +b <> +t 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => b <> z, List.append(&2, U32, List.take(&2, U32, t, p), List.drop(&2, U32, t, p)), t, TDH(t, p))

def DRN(T: List<&2, U32>, +Y: List<&2, U32>, +j: Nat) -> {List.drop(&2, U32, List.append(&2, U32, T, Y), Nat.add(List.length(&2, U32, T), j)) == List.drop(&2, U32, Y, j) : List<&2, U32>}:
  match T:
    case Nil{}:
      {==}
    case b <> t:
      DRN(t, Y, j)

def GTN(T: List<&2, U32>, +Y: List<&2, U32>, +j: Nat) -> {List.get(&2, U32, List.append(&2, U32, T, Y), Nat.add(List.length(&2, U32, T), j)) == List.get(&2, U32, Y, j) : Maybe<&2, U32>}:
  match T:
    case Nil{}:
      {==}
    case b <> t:
      GTN(t, Y, j)

def TKN(T: List<&2, U32>, +Y: List<&2, U32>) -> {List.take(&2, U32, List.append(&2, U32, T, Y), List.length(&2, U32, T)) == T : List<&2, U32>}:
  match T:
    case Nil{}:
      SL.TK0(Y)
    case +b <> +t:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => b <> z, List.take(&2, U32, List.append(&2, U32, t, Y), List.length(&2, U32, t)), t, TKN(t, Y))

def DDR(H: List<&2, U32>, n: Nat, +i: Nat) -> {List.drop(&2, U32, List.drop(&2, U32, H, n), i) == List.drop(&2, U32, H, Nat.add(n, i)) : List<&2, U32>}:
  match H n:
    case Nil{} _:
      {==}
    case b <> t 0n:
      {==}
    case b <> t 1n+(+p):
      DDR(t, p, i)

def GDR(H: List<&2, U32>, n: Nat, +i: Nat) -> {List.get(&2, U32, List.drop(&2, U32, H, n), i) == List.get(&2, U32, H, Nat.add(n, i)) : Maybe<&2, U32>}:
  match H n:
    case Nil{} _:
      {==}
    case b <> t 0n:
      {==}
    case b <> t 1n+(+p):
      GDR(t, p, i)

# U32 sums
# --------

def SUMA(X: List<&2, U32>, +Y: List<&2, U32>) -> {U.sum(List.append(&2, U32, X, Y)) == (U.sum(X) + U.sum(Y) : U32) : U32}:
  match X:
    case Nil{}:
      Equal.sym(U32, (0 + U.sum(Y) : U32), U.sum(Y), Equal.trans(U32, (0 + U.sum(Y) : U32), (U.sum(Y) + 0 : U32), U.sum(Y), U32.add_comm(0, U.sum(Y)), B5.UZ(U.sum(Y))))
    case +b <> +t:
      Equal.trans(U32, (b + U.sum(List.append(&2, U32, t, Y)) : U32), (b + (U.sum(t) + U.sum(Y) : U32) : U32), ((b + U.sum(t) : U32) + U.sum(Y) : U32),
        Equal.cong(U32, U32, z => (b + z : U32), U.sum(List.append(&2, U32, t, Y)), (U.sum(t) + U.sum(Y) : U32), SUMA(t, Y)),
        Equal.sym(U32, ((b + U.sum(t) : U32) + U.sum(Y) : U32), (b + (U.sum(t) + U.sum(Y) : U32) : U32), B5.UA(b, U.sum(t), U.sum(Y))))

# a list of bytes sums to at most 255 per byte
def SNBb(bs: List<&2, U32>, +h: {U.is_bytes(bs) == True{} : Bool}) -> {Nat.is_lt(SL.sumN(bs), 1n+Nat.mul(List.length(&2, U32, bs), 255n)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case +b <> +t:
      +hb = Nt.u.lt(b, 256, Arr.BP.and.l(U32.is_lt(b, 256), U.is_bytes(t), h))
      Nt.add.le(U32.to_nat(b), SL.sumN(t), 255n, Nat.mul(List.length(&2, U32, t), 255n), hb, SNBb(t, Arr.BP.and.r(U32.is_lt(b, 256), U.is_bytes(t), h)))

# The block
# ---------

def LT(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}) -> {List.length(&2, U32, List.take(&2, U32, H, 148n)) == 148n : Nat}:
  H1.TKL(H, 148n, Nt.lt.sub2(148n, 1n+List.length(&2, U32, H), 513n, Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, H), 512n, hL), {==}))

# fields below the checksum: H's
def BLO(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}, +o: Nat, +k: Nat, +h1: {Nat.is_lt(o, 149n) == True{} : Bool}, +h2: {Nat.is_lt(k, 1n+Nat.sub(148n, o)) == True{} : Bool}) -> {U.field(U.bsd_block.of(H), o, k) == U.field(H, o, k) : List<&2, U32>}:
  +T = List.take(&2, U32, H, 148n)
  +Z = U.odig(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], List.drop(&2, U32, H, 156n)))
  +lT = LT(H, hL)
  +a1 = Nt.lt.sub2(o, 1n+List.length(&2, U32, T), 149n, Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, T), 148n, lT), h1)
  +eD = Equal.trans(Nat, List.length(&2, U32, List.drop(&2, U32, T, o)), Nat.sub(List.length(&2, U32, T), o), Nat.sub(148n, o), H1.DRL(T, o), Equal.cong(Nat, Nat, z => Nat.sub(z, o), List.length(&2, U32, T), 148n, lT))
  +a2 = Nt.lt.sub2(k, 1n+List.length(&2, U32, List.drop(&2, U32, T, o)), 1n+Nat.sub(148n, o), Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.drop(&2, U32, T, o)), Nat.sub(148n, o), eD), h2)
  +e1 = FAP(T, Z, o, k, a1, a2)
  +e2 = FAP(T, List.drop(&2, U32, H, 148n), o, k, a1, a2)
  %TDH(H, 148n) : {U.field(U.bsd_block.of(H), o, k) == U.field(_, o, k) : List<&2, U32>}
  Equal.trans(List<&2, U32>, U.field(List.append(&2, U32, T, Z), o, k), U.field(T, o, k), U.field(List.append(&2, U32, T, List.drop(&2, U32, H, 148n)), o, k), e1, Equal.sym(List<&2, U32>, U.field(List.append(&2, U32, T, List.drop(&2, U32, H, 148n)), o, k), U.field(T, o, k), e2))

# past the checksum: H's
def BHI(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}, +i: Nat, +k: Nat) -> {U.field(U.bsd_block.of(H), Nat.add(156n, i), k) == U.field(H, Nat.add(156n, i), k) : List<&2, U32>}:
  +T = List.take(&2, U32, H, 148n)
  +Y = U.odig(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], List.drop(&2, U32, H, 156n)))
  +lT = LT(H, hL)
  +e1 = DRN(T, Y, Nat.add(8n, i))
  %Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(8n, i)), List.length(&2, U32, T), 148n, lT) : {List.take(&2, U32, List.drop(&2, U32, List.append(&2, U32, T, Y), _), k) == U.field(H, Nat.add(156n, i), k) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, T, Y), Nat.add(List.length(&2, U32, T), Nat.add(8n, i))), List.drop(&2, U32, Y, Nat.add(8n, i)), e1) : {List.take(&2, U32, _, k) == U.field(H, Nat.add(156n, i), k) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, k), List.drop(&2, U32, List.drop(&2, U32, H, 156n), i), List.drop(&2, U32, H, Nat.add(156n, i)), DDR(H, 156n, i))

# the type flag
def BAT(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}) -> {U.at(U.bsd_block.of(H), 156n) == U.at(H, 156n) : U32}:
  +T = List.take(&2, U32, H, 148n)
  +Y = U.odig(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], List.drop(&2, U32, H, 156n)))
  +lT = LT(H, hL)
  %Equal.cong(Nat, Nat, z => Nat.add(z, 8n), List.length(&2, U32, T), 148n, lT) : {Maybe.default(&2, U32, List.get(&2, U32, List.append(&2, U32, T, Y), _), 0) == U.at(H, 156n) : U32}
  %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.append(&2, U32, T, Y), Nat.add(List.length(&2, U32, T), 8n)), List.get(&2, U32, Y, 8n), GTN(T, Y, 8n)) : {Maybe.default(&2, U32, _, 0) == U.at(H, 156n) : U32}
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, List.drop(&2, U32, H, 156n), 0n), List.get(&2, U32, H, 156n), GDR(H, 156n, 0n))

# the checksum field
def BCK(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}) -> {U.field(U.bsd_block.of(H), 148n, 8n) == U.odig(6n, U32.to_nat(U.sum(H)), [0, 32]) : List<&2, U32>}:
  +T = List.take(&2, U32, H, 148n)
  +Y = U.odig(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], List.drop(&2, U32, H, 156n)))
  +lT = LT(H, hL)
  %Equal.cong(Nat, Nat, z => Nat.add(z, 0n), List.length(&2, U32, T), 148n, lT) : {List.take(&2, U32, List.drop(&2, U32, List.append(&2, U32, T, Y), _), 8n) == U.odig(6n, U32.to_nat(U.sum(H)), [0, 32]) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, T, Y), Nat.add(List.length(&2, U32, T), 0n)), List.drop(&2, U32, Y, 0n), DRN(T, Y, 0n)) : {List.take(&2, U32, _, 8n) == U.odig(6n, U32.to_nat(U.sum(H)), [0, 32]) : List<&2, U32>}
  TKA(U.odig(6n, U32.to_nat(U.sum(H)), [0, 32]), List.drop(&2, U32, H, 156n), 8n, {==})

# the block's checksum is H's sum (its 8 spaces count 256)
def CKE(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}, +hc: {U.field(H, 148n, 8n) == List.replicate(U32, 8n, 32) : List<&2, U32>}) -> {U.checksum(U.bsd_block.of(H)) == U.sum(H) : U32}:
  +T = List.take(&2, U32, H, 148n)
  +Y = U.odig(6n, U32.to_nat(U.sum(H)), List.append(&2, U32, [0, 32], List.drop(&2, U32, H, 156n)))
  +D = List.drop(&2, U32, H, 156n)
  +D8 = List.drop(&2, U32, H, 148n)
  +lT = LT(H, hL)
  +eT = Equal.trans(List<&2, U32>, List.take(&2, U32, List.append(&2, U32, T, Y), 148n), List.take(&2, U32, List.append(&2, U32, T, Y), List.length(&2, U32, T)), T, Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, List.append(&2, U32, T, Y), z), 148n, List.length(&2, U32, T), Equal.sym(Nat, List.length(&2, U32, T), 148n, lT)), TKN(T, Y))
  +eD = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, T, Y), 156n), List.drop(&2, U32, List.append(&2, U32, T, Y), Nat.add(List.length(&2, U32, T), 8n)), List.drop(&2, U32, Y, 8n), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, T, Y), Nat.add(z, 8n)), 148n, List.length(&2, U32, T), Equal.sym(Nat, List.length(&2, U32, T), 148n, lT)), DRN(T, Y, 8n))
  +eH8 = Equal.trans(List<&2, U32>, D8, List.append(&2, U32, List.take(&2, U32, D8, 8n), List.drop(&2, U32, D8, 8n)), List.append(&2, U32, List.replicate(U32, 8n, 32), D), Equal.sym(List<&2, U32>, List.append(&2, U32, List.take(&2, U32, D8, 8n), List.drop(&2, U32, D8, 8n)), D8, TDH(D8, 8n)),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.take(&2, U32, D8, 8n), List.drop(&2, U32, D8, 8n)), List.append(&2, U32, List.replicate(U32, 8n, 32), List.drop(&2, U32, D8, 8n)), List.append(&2, U32, List.replicate(U32, 8n, 32), D),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.drop(&2, U32, D8, 8n)), List.take(&2, U32, D8, 8n), List.replicate(U32, 8n, 32), hc),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.replicate(U32, 8n, 32), z), List.drop(&2, U32, D8, 8n), D, DDR(H, 148n, 8n))))
  +eH = Equal.trans(List<&2, U32>, H, List.append(&2, U32, T, D8), List.append(&2, U32, T, List.append(&2, U32, List.replicate(U32, 8n, 32), D)), Equal.sym(List<&2, U32>, List.append(&2, U32, T, D8), H, TDH(H, 148n)), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, T, z), D8, List.append(&2, U32, List.replicate(U32, 8n, 32), D), eH8))
  +eS = Equal.trans(U32, U.sum(H), U.sum(List.append(&2, U32, T, List.append(&2, U32, List.replicate(U32, 8n, 32), D))), (U.sum(T) + (256 + U.sum(D) : U32) : U32), Equal.cong(List<&2, U32>, U32, z => U.sum(z), H, List.append(&2, U32, T, List.append(&2, U32, List.replicate(U32, 8n, 32), D)), eH),
    Equal.trans(U32, U.sum(List.append(&2, U32, T, List.append(&2, U32, List.replicate(U32, 8n, 32), D))), (U.sum(T) + U.sum(List.append(&2, U32, List.replicate(U32, 8n, 32), D)) : U32), (U.sum(T) + (256 + U.sum(D) : U32) : U32), SUMA(T, List.append(&2, U32, List.replicate(U32, 8n, 32), D)),
      Equal.cong(U32, U32, z => (U.sum(T) + z : U32), U.sum(List.append(&2, U32, List.replicate(U32, 8n, 32), D)), (256 + U.sum(D) : U32), SUMA(List.replicate(U32, 8n, 32), D))))
  %Equal.sym(List<&2, U32>, List.take(&2, U32, List.append(&2, U32, T, Y), 148n), T, eT) : {((U.sum(_) + 256 : U32) + U.sum(List.drop(&2, U32, List.append(&2, U32, T, Y), 156n)) : U32) == U.sum(H) : U32}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, T, Y), 156n), List.drop(&2, U32, Y, 8n), eD) : {((U.sum(T) + 256 : U32) + U.sum(_) : U32) == U.sum(H) : U32}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, D, 0n), D, SL.DR0(D)) : {((U.sum(T) + 256 : U32) + U.sum(_) : U32) == U.sum(H) : U32}
  Equal.trans(U32, ((U.sum(T) + 256 : U32) + U.sum(D) : U32), (U.sum(T) + (256 + U.sum(D) : U32) : U32), U.sum(H), B5.UA(U.sum(T), 256, U.sum(D)), Equal.sym(U32, U.sum(H), (U.sum(T) + (256 + U.sum(D) : U32) : U32), eS))

def SBN() -> {BL.str_bytes(SNil{}) == [] : List<&2, U32>}:
  {==}

# H's sum is below 8^6: its digits read back (the bounds as hypotheses:
# closed forms only at the call)
def CKSg(+H: List<&2, U32>, +L: Nat, +hL: {List.length(&2, U32, H) == L : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hQ: {Nat.is_lt(1n+Nat.mul(L, 255n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(Lk.Bd(D), T2.E8(6n)) == True{} : Bool}, +hb: {U.is_bytes(H) == True{} : Bool}) -> {U.oct32(U.odig(6n, U32.to_nat(U.sum(H)), [])) == U.sum(H) : U32}:
  +S = U.sum(H)
  +hN = Nt.lt.sub2(SL.sumN(H), 1n+Nat.mul(L, 255n), 1n+Nat.mul(List.length(&2, U32, H), 255n), Equal.cong(Nat, Nat, z => 1n+Nat.mul(z, 255n), L, List.length(&2, U32, H), Equal.sym(Nat, List.length(&2, U32, H), L, hL)), SNBb(H, hb))
  +hD = Arr.BP.lt.trans(SL.sumN(H), 1n+Nat.mul(L, 255n), Lk.Bd(D), hN, hQ)
  +eS = SL.SUMV(H, D, h2, hD)
  +h6 = Nt.lt.sub(U32.to_nat(S), SL.sumN(H), T2.E8(6n), eS, Arr.BP.lt.trans(SL.sumN(H), Lk.Bd(D), T2.E8(6n), hD, hE))
  +O = Ustar.octal(6n, S, SNil{})
  %SBN() : {U.oct32(U.odig(6n, U32.to_nat(S), _)) == S : U32}
  %B1.ODIG(6n, S, SNil{}) : {U.oct32(_) == S : U32}
  Equal.trans(U32, U.oct32(BL.str_bytes(O)), T2.uall(O, 0), S, SL.OU(O, 0), Nt.uinj(T2.uall(O, 0), S, T2.UVAL(6n, S, h6)))

def CKS(+H: List<&2, U32>, +hL: {List.length(&2, U32, H) == 512n : Nat}, +hb: {U.is_bytes(H) == True{} : Bool}) -> {U.oct32(U.odig(6n, U32.to_nat(U.sum(H)), [])) == U.sum(H) : U32}:
  CKSg(H, 512n, hL, 15n, {==}, {==}, {==}, hb)

def OCTT(+F: List<&2, U32>, +X: List<&2, U32>, +cd: List<&2, U32>, +e: {F == X : List<&2, U32>}, +o: U.Octal<X, cd>) -> U.Octal<F, cd>:
  %Equal.sym(List<&2, U32>, F, X, e) : U.Octal<_, cd>
  o

# a 512-byte H with the magic, a type flag and 8 spaces for the checksum:
# its block is a Blk
def BLKG(+H: List<&2, U32>, +kind: U32, +hL: {List.length(&2, U32, H) == 512n : Nat}, +hb: {U.is_bytes(H) == True{} : Bool}, +hk: {U.at(H, 156n) == kind : U32}, +hm: {U.bytes_eq(U.field(H, 257n, 6n), U.MAGIC()) == True{} : Bool}, +hv: {U.bytes_eq(U.field(H, 263n, 2n), U.VERSION()) == True{} : Bool}, +hc: {U.field(H, 148n, 8n) == List.replicate(U32, 8n, 32) : List<&2, U32>}) -> U.Blk<U.bsd_block.of(H), kind>:
  +B = U.bsd_block.of(H)
  +cd = U.odig(6n, U32.to_nat(U.sum(H)), [])
  +hm2 = Equal.trans(Bool, U.bytes_eq(U.field(B, 257n, 6n), U.MAGIC()), U.bytes_eq(U.field(H, 257n, 6n), U.MAGIC()), True{}, Equal.cong(List<&2, U32>, Bool, z => U.bytes_eq(z, U.MAGIC()), U.field(B, 257n, 6n), U.field(H, 257n, 6n), BHI(H, hL, 101n, 6n)), hm)
  +hv2 = Equal.trans(Bool, U.bytes_eq(U.field(B, 263n, 2n), U.VERSION()), U.bytes_eq(U.field(H, 263n, 2n), U.VERSION()), True{}, Equal.cong(List<&2, U32>, Bool, z => U.bytes_eq(z, U.VERSION()), U.field(B, 263n, 2n), U.field(H, 263n, 2n), BHI(H, hL, 107n, 2n)), hv)
  +ck0 = C1.OCTO(5n, U32.to_nat(U.sum(H)), [0, 32], {==})
  +eF = BCK(H, hL)
  +hc2 = Equal.trans(U32, U.oct32(cd), U.sum(H), U.checksum(B), CKS(H, hL, hb), Equal.sym(U32, U.checksum(B), U.sum(H), CKE(H, hL, hc)))
  +hk2 = Equal.trans(U32, U.at(B, 156n), U.at(H, 156n), kind, BAT(H, hL), hk)
  U.Blk{H1.OFL(H, hL), U.MPosix{hm2, hv2}, cd, OCTT(U.field(B, 148n, 8n), U.odig(6n, U32.to_nat(U.sum(H)), [0, 32]), cd, eF, ck0), hc2, hk2}
