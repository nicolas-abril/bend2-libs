# head_spec, records part 7 (proof/br7): record_len. A record's length is
# its decimal length (below 128, br4's DLB) plus its key, its value and
# three bytes (SLA); with a key below 16 bytes and a value below N
# (1 + Bd(14), br6's NB) that is below Bd(15) = 2^17 (RLB, symbolic in the
# exponent, so no big closed number is normalized), so slen is the length
# (br2's SL) and below Bd(15) (RLN).
import Base
import ./tar1.bend as TAR1
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./br2.bend as R2
import ./br4.bend as R4
import ./br6.bend as R6

# 256 <= Bd(6 + e)
def B256(e: Nat) -> {Nat.is_lt(255n, Lk.Bd(6n+e)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+(+f):
      Nt.lt.le(Lk.Bd(6n+f), 255n, Lk.Bd(7n+f), B256(f), Nt.LE2(Lk.Bd(6n+f)))

# D + 1 + K + 1 + V + 1 (a record's length, as String.length unfolds it)
# is below Bd(1 + d) for D < 128, K < 16, V <= Bd(d) and Bd(d) > 255
def RLB(+d: Nat, +D: Nat, +K: Nat, +V: Nat, +hD: {Nat.is_lt(D, 128n) == True{} : Bool}, +hK: {Nat.is_lt(K, 16n) == True{} : Bool}, +hV: {Nat.is_lt(V, 1n+Lk.Bd(d)) == True{} : Bool}, +hB: {Nat.is_lt(255n, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(D, 1n+Nat.add(K, 1n+Nat.add(V, 1n))), Lk.Bd(1n+d)) == True{} : Bool}:
  +Y : Nat = 1n+Nat.add(V, 1n)
  +R0 : Nat = 1n+Nat.add(K, Y)
  +R1 : Nat = 1n+Nat.add(15n, Y)
  +hR : {Nat.is_lt(R0, 1n+R1) == True{} : Bool} = Nt.add.le.l(K, 15n, Y, hK)
  +h1 = Nt.add.le(D, R0, 127n, R1, hD, hR)
  +e1 : {Nat.add(127n, R1) == 145n+V : Nat} = Equal.cong(Nat, Nat, z => 144n+z, Nat.add(V, 1n), 1n+V, Nt.add.comm(V, 1n))
  +h2 = Nt.le.rwb(Nat.add(D, R0), Nat.add(127n, R1), 145n+V, e1, h1)
  +h145 = Nt.lelt(145n, 255n, Lk.Bd(d), {==}, hB)
  +h3 = Nt.addlt(V, 145n, Lk.Bd(d), hV, h145)
  +h4 = Nt.lt.sub(145n+V, Nat.add(V, 145n), Nat.double(Lk.Bd(d)), Nt.add.comm(145n, V), h3)
  Nt.lelt(Nat.add(D, R0), 145n+V, Nat.double(Lk.Bd(d)), h2, h4)

# a record's length
def RLL(+key: String, +val: String) -> {String.length(Hd.rec(key, val)) == Nat.add(String.length(Ustar.dec(Ustar.rec_len((Hd.slen(key) + Hd.slen(val) + 3 : U32)), "")), 1n+Nat.add(String.length(key), 1n+Nat.add(String.length(val), 1n))) : Nat}:
  +Dd = Ustar.dec(Ustar.rec_len((Hd.slen(key) + Hd.slen(val) + 3 : U32)), "")
  +Y = String.append("=", String.append(val, "\n"))
  +X = String.append(" ", String.append(key, Y))
  +eY : {String.length(Y) == 1n+Nat.add(String.length(val), 1n) : Nat} = Equal.cong(Nat, Nat, z => 1n+z, String.length(String.append(val, "\n")), Nat.add(String.length(val), 1n), TAR1.slen.app(val, "\n"))
  +eX : {String.length(X) == 1n+Nat.add(String.length(key), 1n+Nat.add(String.length(val), 1n)) : Nat} = Equal.trans(Nat, 1n+String.length(String.append(key, Y)), 1n+Nat.add(String.length(key), String.length(Y)), 1n+Nat.add(String.length(key), 1n+Nat.add(String.length(val), 1n)),
    Equal.cong(Nat, Nat, z => 1n+z, String.length(String.append(key, Y)), Nat.add(String.length(key), String.length(Y)), TAR1.slen.app(key, Y)),
    Equal.cong(Nat, Nat, z => 1n+Nat.add(String.length(key), z), String.length(Y), 1n+Nat.add(String.length(val), 1n), eY))
  Equal.trans(Nat, String.length(String.append(Dd, X)), Nat.add(String.length(Dd), String.length(X)), Nat.add(String.length(Dd), 1n+Nat.add(String.length(key), 1n+Nat.add(String.length(val), 1n))),
    TAR1.slen.app(Dd, X),
    Equal.cong(Nat, Nat, z => Nat.add(String.length(Dd), z), String.length(X), 1n+Nat.add(String.length(key), 1n+Nat.add(String.length(val), 1n)), eX))

# record_len: a key below 16 bytes and a value below N make a record below
# Bd(15) bytes
def RLN(+key: String, +val: String, +hk: {Nat.is_lt(String.length(key), 16n) == True{} : Bool}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hb: {Nat.is_lt(String.length(val), N) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Hd.slen(Hd.rec(key, val))), Lk.Bd(15n)) == True{} : Bool}:
  +l = Ustar.rec_len((Hd.slen(key) + Hd.slen(val) + 3 : U32))
  +T = Nat.add(String.length(Ustar.dec(l, "")), 1n+Nat.add(String.length(key), 1n+Nat.add(String.length(val), 1n)))
  +hT : {Nat.is_lt(T, Lk.Bd(15n)) == True{} : Bool} = RLB(14n, String.length(Ustar.dec(l, "")), String.length(key), String.length(val), R4.DLB(l), hk, R6.NB(String.length(val), N, eN, hb), B256(8n))
  +hL = Nt.lt.sub(String.length(Hd.rec(key, val)), T, Lk.Bd(15n), RLL(key, val), hT)
  Nt.lt.sub(U32.to_nat(Hd.slen(Hd.rec(key, val))), String.length(Hd.rec(key, val)), Lk.Bd(15n), R2.SL(15n, {==}, Hd.rec(key, val), hL), hL)
