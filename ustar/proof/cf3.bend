# conforms, part 3: the tool's archive (T.xarchive) is a SPEC.bend
# Archive of the members, as regular files, any member's data below 2^64
# bytes (its size a U64) and each name below 1 GiB. A member is, by
# needs_pax (np) and big_size (nb): its header, the data and padding (an
# Entry, its own size field read: CFF); or a pax block (a PaxX: PAXg)
# whose records name it (np: a path record) and give its size (nb: a size
# record), then its Entry: its own size field read when the size is small
# (CTF), not read when a size record gives it (CTT, CFT: SPEC's Over).
# STEP picks; TAR walks the members; IBX: the bytes are bytes. Bounds are
# per member: the name below 1 GiB (Bd(K) less 1023, NBD), the records
# below it too; the data's length is a Nat (SZN: the U64 size has it as
# its value), and its padding is pad512 of it (cf2's PAD64).
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar5.bend as T5
import ./sl.bend as SL
import ./px.bend as PX
import ./dg.bend as DG
import ./hx.bend as HX
import ./head.bend as Hd
import ./rc.bend as RC
import ./dig.bend as DGT
import ./cf1.bend as CF1
import ./cf2.bend as CF2

# LAWS.bend's ents (PROOF.bend shows them equal)
def ents(ms: List<&1, T.NMember>) -> List<&2, U.Ent>:
  match ms:
    case Nil{}:
      []
    case Con{T.NMember{name, data}, t}:
      U.Ent{48, BL.str_bytes(name), data} <> ents(t)

# n < 2^k from T.below(k, n): halving keeps n = 2 * div + mod, mod < 2
def L1(+Ub: Nat, +qa: Nat, +ra: Nat, +hq: {Nat.is_lt(qa, Ub) == True{} : Bool}, +hr: {Nat.is_lt(ra, 2n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(qa, 2n), ra), Nat.double(Ub)) == True{} : Bool}:
  match Ub qa ra:
    case 0n qa ra:
      Nt.nolt0({Nat.is_lt(Nat.add(Nat.mul(qa, 2n), ra), Nat.double(0n)) == True{} : Bool}, qa, hq)
    case 1n+(+u) 0n 0n:
      {==}
    case 1n+(+u) 0n 1n+(+r1):
      match r1:
        case 0n:
          {==}
        case 1n+(+r2):
          Nt.nolt0({Nat.is_lt(Nat.add(Nat.mul(0n, 2n), 2n+r2), Nat.double(1n+u)) == True{} : Bool}, r2, hr)
    case 1n+(+u) 1n+(+q1) ra:
      L1(u, q1, ra, hq, hr)

def BELOW(k: Nat, +n: Nat, +h: {T.below(k, n) == True{} : Bool}) -> {Nat.is_lt(n, U64.up(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+(+m):
          Nt.clash.ft({Nat.is_lt(1n+m, U64.up(0n, 1n)) == True{} : Bool}, h)
    case 1n+(+p):
      %DGT.DMg(2n, n, {==}) : {Nat.is_lt(_, Nat.double(U64.up(p, 1n))) == True{} : Bool}
      L1(U64.up(p, 1n), Nat.div(n, 2n), Nat.mod(n, 2n), BELOW(p, Nat.div(n, 2n), h), DGT.DMr(2n, n, {==}))

# Lengths
# -------

def B18(+X: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(X, 1023n), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 18n), B) == True{} : Bool}:
  Nt.ltB(Nat.add(X, 18n), Nat.add(X, 1023n), B, Nt.lt.le1(Nat.add(X, 18n), Nat.add(X, 1023n), Nt.lt.addl(X, 18n, 1023n, {==})), h)

# a name of BL.large bytes (below 1 GiB): its length plus 1023 is below Bd(K)
def NBD.d(+name: String, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +big: {BL.large(BL.str_bytes(name)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(String.length(name), 1023n), Lk.Bd(K)) == True{} : Bool}:
  +xs = BL.str_bytes(name)
  +M = Pk.lenn(xs)
  +hM0 = Lk.M1024(K, M, Lk.large.bd(K, hK1, hq, hK2, xs, big), h1023)
  +hX = Nt.lt.sub(1n+Nat.add(M, 1023n), Nat.add(M, 1024n), 1n+Lk.Bd(K), Equal.sym(Nat, Nat.add(M, 1024n), 1n+Nat.add(M, 1023n), Arr.C4.Nat.add_succ(M, 1023n)), hM0)
  Nt.lt.rw(Nat.add(String.length(name), 1023n), Nat.add(M, 1023n), Lk.Bd(K), Equal.cong(Nat, Nat, z => Nat.add(z, 1023n), String.length(name), M, Equal.sym(Nat, M, String.length(name), Lk.lenn.sb(name))), hX)

# a path record is below 18 bytes more than its name
def PRL(+name: String) -> {Nat.is_lt(String.length(Ustar.pax_record(name)), Nat.add(18n, String.length(name))) == True{} : Bool}:
  +N = String.length(name)
  +l = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(l))
  +D = Ustar.decw(K, l, SNil{})
  +Tl = String.append(" path=", String.append(name, "\n"))
  +hD = Nt.lt.rw(String.length(D), K, 11n, Equal.trans(Nat, String.length(D), Nat.add(K, 0n), K, PX.len.w(K, l, SNil{}), Arr.C4.Nat.add_zero(K)), Hd.NDL(l))
  +eT : {String.length(Tl) == Nat.add(7n, N) : Nat} = Equal.cong(Nat, Nat, z => Nat.add(6n, z), String.length(String.append(name, "\n")), Nat.add(1n, N), Equal.trans(Nat, String.length(String.append(name, "\n")), Nat.add(N, 1n), Nat.add(1n, N), T1.slen.app(name, "\n"), Arr.C4.Nat.add_comm(N, 1n)))
  +hT = Nt.le.rw(String.length(Tl), Nat.add(7n, N), Nat.add(7n, N), eT, Nt.le.refl(Nat.add(7n, N)))
  Nt.lt.rw(String.length(String.append(D, Tl)), Nat.add(String.length(D), String.length(Tl)), Nat.add(11n, Nat.add(7n, N)), T1.slen.app(D, Tl), Nt.lt.add2(String.length(D), 11n, String.length(Tl), Nat.add(7n, N), hD, hT))

# the records are below B, the name's length plus 1023 being below B:
# a path record ...
def HRP(+name: String, +B: Nat, +hN: {Nat.is_lt(Nat.add(String.length(name), 1023n), B) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.pax_record(name)), B) == True{} : Bool}:
  +N = String.length(name)
  +P = String.length(Ustar.pax_record(name))
  Arr.BP.lt.trans(P, Nat.add(N, 18n), B, Nt.lt.sub2(P, Nat.add(N, 18n), Nat.add(18n, N), Arr.C4.Nat.add_comm(N, 18n), PRL(name)), Arr.BP.lt.trans(Nat.add(N, 18n), Nat.add(N, 1023n), B, Nt.lt.addl(N, 18n, 1023n, {==}), hN))

# ... a size record ...
def HRS(+size: U64.U64, +N: Nat, +B: Nat, +hN: {Nat.is_lt(Nat.add(N, 1023n), B) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.size_record(size)), B) == True{} : Bool}:
  Arr.BP.lt.trans(String.length(Ustar.size_record(size)), Nat.add(N, 1023n), B, Nt.lt.le(100n, String.length(Ustar.size_record(size)), Nat.add(N, 1023n), Hd.SRL(size), Nt.le.trans(100n, 1023n, Nat.add(N, 1023n), {==}, Nt.le.addl(N, 1023n))), hN)

# ... and both
def HRB(+name: String, +size: U64.U64, +B: Nat, +hN: {Nat.is_lt(Nat.add(String.length(name), 1023n), B) == True{} : Bool}) -> {Nat.is_lt(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), B) == True{} : Bool}:
  +N = String.length(name)
  +P = String.length(Ustar.pax_record(name))
  +Q = String.length(Ustar.size_record(size))
  +hP = Nt.lt.sub2(P, Nat.add(N, 18n), Nat.add(18n, N), Arr.C4.Nat.add_comm(N, 18n), PRL(name))
  +hs = Nt.lt.add2(P, Nat.add(N, 18n), Q, 99n, hP, Hd.SRL(size))
  +h3 = Nt.lt.sub2(Nat.add(P, Q), Nat.add(N, 117n), Nat.add(Nat.add(N, 18n), 99n), Equal.sym(Nat, Nat.add(Nat.add(N, 18n), 99n), Nat.add(N, Nat.add(18n, 99n)), Arr.C4.Nat.add_assoc(N, 18n, 99n)), hs)
  Nt.lt.rw(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Nat.add(P, Q), B, T1.slen.app(Ustar.pax_record(name), Ustar.size_record(size)), Arr.BP.lt.trans(Nat.add(P, Q), Nat.add(N, 117n), B, h3, Arr.BP.lt.trans(Nat.add(N, 117n), Nat.add(N, 1023n), B, Nt.lt.addl(N, 117n, 1023n, {==}), hN)))

# Names
# -----

def NCUT(m: Nat, s: String, +h: {T.nchars_ok(s) == True{} : Bool}) -> {T.nchars_ok(Ustar.cut(m, s)) == True{} : Bool}:
  match m, s:
    case 0n, r:
      {==}
    case 1n+p, SNil{}:
      {==}
    case 1n+(+p), SCon{Chr{+c}, +t}:
      Arr.BP.and.mk(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), T.nchars_ok(Ustar.cut(p, t)), Arr.BP.and.l(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), T.nchars_ok(t), h), NCUT(p, t, Arr.BP.and.r(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), T.nchars_ok(t), h)))

# a name that needs a pax block has bytes
def NEP(name: String, +hp: {Ustar.needs_pax(name) == True{} : Bool}) -> {List.is_empty(&2, U32, BL.str_bytes(name)) == False{} : Bool}:
  match name:
    case SNil{}:
      Arr.C1.Bool.clash.ft({List.is_empty(&2, U32, BL.str_bytes(SNil{})) == False{} : Bool}, hp)
    case SCon{Chr{c}, t}:
      {==}

# Byte lists
# ----------

def LA3(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>) -> {List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))) == BL.app(a, BL.app(b, BL.app(c, d))) : List<&2, U32>}:
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, b, List.append(&2, U32, c, d)), List.append(&2, U32, b, BL.app(c, d)), BL.app(b, BL.app(c, d)), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, b, l), List.append(&2, U32, c, d), BL.app(c, d), SL.LA(c, d)), SL.LA(b, BL.app(c, d)))
  Equal.trans(List<&2, U32>, List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))), List.append(&2, U32, a, BL.app(b, BL.app(c, d))), BL.app(a, BL.app(b, BL.app(c, d))), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, a, l), List.append(&2, U32, b, List.append(&2, U32, c, d)), BL.app(b, BL.app(c, d)), e2), SL.LA(a, BL.app(b, BL.app(c, d))))

# needs_x and pax_recs by the name's and the size's needs
def NXE(+name: String, +size: U64.U64, +np: Bool, +nb: Bool, +ep: {Ustar.needs_pax(name) == np : Bool}, +eb: {Ustar.big_size(size) == nb : Bool}) -> {Ustar.needs_x(name, size) == Bool.or(np, nb) : Bool}:
  Equal.trans(Bool, Bool.or(Ustar.needs_pax(name), Ustar.big_size(size)), Bool.or(np, Ustar.big_size(size)), Bool.or(np, nb), Equal.cong(Bool, Bool, x => Bool.or(x, Ustar.big_size(size)), Ustar.needs_pax(name), np, ep), Equal.cong(Bool, Bool, x => Bool.or(np, x), Ustar.big_size(size), nb, eb))

def RX(+np: Bool, +nb: Bool, +name: String, +size: U64.U64, +ep: {Ustar.needs_pax(name) == np : Bool}, +eb: {Ustar.big_size(size) == nb : Bool}) -> {Ustar.pax_recs(name, size) == Ustar.pax_recs_if(np, nb, name, size) : String}:
  Equal.trans(String, Ustar.pax_recs_if(Ustar.needs_pax(name), Ustar.big_size(size), name, size), Ustar.pax_recs_if(np, Ustar.big_size(size), name, size), Ustar.pax_recs_if(np, nb, name, size), Equal.cong(Bool, String, x => Ustar.pax_recs_if(x, Ustar.big_size(size), name, size), Ustar.needs_pax(name), np, ep), Equal.cong(Bool, String, x => Ustar.pax_recs_if(np, x, name, size), Ustar.big_size(size), nb, eb))

# a member's bytes before R: its head (entry_if by needs_x), the data, the
# padding, R
def EQB(+b: Bool, +name: String, +data: List<&2, U32>, +R: List<&2, U32>, +eX: {Ustar.needs_x(name, T.size_of(data)) == b : Bool}) -> {BL.app(BL.str_bytes(Ustar.entry_if(b, name, T.size_of(data))), BL.app(data, BL.app(BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data)))), R))) == BL.app(T.xmember_bytes(name, data), R) : List<&2, U32>}:
  +sz = T.size_of(data)
  +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  Equal.sym(List<&2, U32>, BL.app(T.xmember_bytes(name, data), R), BL.app(BL.str_bytes(Ustar.entry_if(b, name, sz)), BL.app(data, BL.app(Z, R))),
    Equal.trans(List<&2, U32>, BL.app(T.xmember_bytes(name, data), R), BL.app(BL.app(BL.str_bytes(Ustar.entry_if(b, name, sz)), BL.app(data, Z)), R), BL.app(BL.str_bytes(Ustar.entry_if(b, name, sz)), BL.app(data, BL.app(Z, R))),
      Equal.cong(Bool, List<&2, U32>, x => BL.app(BL.app(BL.str_bytes(Ustar.entry_if(x, name, sz)), BL.app(data, Z)), R), Ustar.needs_x(name, sz), b, eX),
      HX.AS2(BL.str_bytes(Ustar.entry_if(b, name, sz)), data, Z, R)))

# a pax block, then the header: four byte lists
def PB(+Xa: String, +Xr: String, +Xp: String, +Xh: String, +V: List<&2, U32>) -> {BL.app(BL.str_bytes(Xa), BL.app(BL.str_bytes(Xr), BL.app(BL.str_bytes(Xp), BL.app(BL.str_bytes(Xh), V)))) == BL.app(BL.str_bytes(String.append(String.append(Xa, String.append(Xr, Xp)), Xh)), V) : List<&2, U32>}:
  Equal.sym(List<&2, U32>, BL.app(BL.str_bytes(String.append(String.append(Xa, String.append(Xr, Xp)), Xh)), V), BL.app(BL.str_bytes(Xa), BL.app(BL.str_bytes(Xr), BL.app(BL.str_bytes(Xp), BL.app(BL.str_bytes(Xh), V)))),
    Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(String.append(Xa, String.append(Xr, Xp)), Xh)), V), BL.app(BL.str_bytes(String.append(Xa, String.append(Xr, Xp))), BL.app(BL.str_bytes(Xh), V)), BL.app(BL.str_bytes(Xa), BL.app(BL.str_bytes(Xr), BL.app(BL.str_bytes(Xp), BL.app(BL.str_bytes(Xh), V)))), HX.SB(String.append(Xa, String.append(Xr, Xp)), Xh, V),
      Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(Xa, String.append(Xr, Xp))), BL.app(BL.str_bytes(Xh), V)), BL.app(BL.str_bytes(Xa), BL.app(BL.str_bytes(String.append(Xr, Xp)), BL.app(BL.str_bytes(Xh), V))), BL.app(BL.str_bytes(Xa), BL.app(BL.str_bytes(Xr), BL.app(BL.str_bytes(Xp), BL.app(BL.str_bytes(Xh), V)))), HX.SB(Xa, String.append(Xr, Xp), BL.app(BL.str_bytes(Xh), V)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.str_bytes(Xa), l), BL.app(BL.str_bytes(String.append(Xr, Xp)), BL.app(BL.str_bytes(Xh), V)), BL.app(BL.str_bytes(Xr), BL.app(BL.str_bytes(Xp), BL.app(BL.str_bytes(Xh), V))), HX.SB(Xr, Xp, BL.app(BL.str_bytes(Xh), V))))))

# Sizes
# -----

# the member's size has the data's length as its value
def SZN(+data: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(T.size_of(data)) == List.length(&2, U32, data) : Nat}:
  UP.FROMNAT(List.length(&2, U32, data), hf)

# the padding is pad512 of it
def PZ(+data: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}) -> {List.length(&2, U32, BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data))))) == U.pad512(List.length(&2, U32, data)) : Nat}:
  +sz = T.size_of(data)
  +k = U32.to_nat(Ustar.padding(sz))
  +Z = BL.zeros(k)
  Equal.trans(Nat, List.length(&2, U32, Z), Pk.lenn(Z), U.pad512(List.length(&2, U32, data)), SL.LEN(Z),
    Equal.trans(Nat, Pk.lenn(Z), k, U.pad512(List.length(&2, U32, data)), Lk.lenn.zeros(k),
      Equal.trans(Nat, k, U.pad512(U64.to_nat(sz)), U.pad512(List.length(&2, U32, data)), CF2.PAD64(sz),
        Equal.cong(Nat, Nat, z => U.pad512(z), U64.to_nat(sz), List.length(&2, U32, data), SZN(data, hf)))))

# a size's decimal digits: not empty, digits, and their value
def DIE(+v: U64.U64) -> {List.is_empty(&2, U32, BL.str_bytes(Ustar.dec64(v))) == False{} : Bool}:
  +x = BL.str_bytes(Ustar.dec64(v))
  Nt.not.t(List.is_empty(&2, U32, x), Equal.sym(Bool, Bool.not(List.is_empty(&2, U32, x)), True{}, Arr.BP.and.l(Bool.not(List.is_empty(&2, U32, x)), U.ddigits(x), DGT.Ldec64_digits(v))))

def DDS(+v: U64.U64) -> {U.ddigits(BL.str_bytes(Ustar.dec64(v))) == True{} : Bool}:
  +x = BL.str_bytes(Ustar.dec64(v))
  Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, x)), U.ddigits(x), DGT.Ldec64_digits(v))

def SOK(+v: U64.U64) -> {U.size_ok.go(U.nonempty(Some{BL.str_bytes(Ustar.dec64(v))})) == True{} : Bool}:
  +x = BL.str_bytes(Ustar.dec64(v))
  Equal.trans(Bool, U.size_ok.go(U.nonempty.if(x, List.is_empty(&2, U32, x))), U.size_ok.go(U.nonempty.if(x, False{})), True{}, Equal.cong(Bool, Bool, b => U.size_ok.go(U.nonempty.if(x, b)), List.is_empty(&2, U32, x), False{}, DIE(v)), DDS(v))

def PSZ(+data: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}) -> {U.size_val(U.nonempty(Some{BL.str_bytes(Ustar.dec64(T.size_of(data)))})) == Some{List.length(&2, U32, data)} : Maybe<&2, Nat>}:
  +sz = T.size_of(data)
  +x = BL.str_bytes(Ustar.dec64(sz))
  Equal.trans(Maybe<&2, Nat>, U.size_val(U.nonempty.if(x, List.is_empty(&2, U32, x))), U.size_val(U.nonempty.if(x, False{})), Some{List.length(&2, U32, data)},
    Equal.cong(Bool, Maybe<&2, Nat>, b => U.size_val(U.nonempty.if(x, b)), List.is_empty(&2, U32, x), False{}, DIE(sz)),
    Equal.cong(Nat, Maybe<&2, Nat>, n => Some{n}, U.decn(x), List.length(&2, U32, data), Equal.trans(Nat, U.decn(x), U64.to_nat(sz), List.length(&2, U32, data), DGT.Ldec64(sz), SZN(data, hf))))

# Records
# -------

def RECP.m(+name: String, +T: String, +kvs1: List<&2, U.Kv>, r: U.Recs<BL.str_bytes(T), kvs1>, +eb: {U32.to_nat((Ustar.slen(name, 0) + 7 : U32)) == Nat.add(String.length(name), 7n) : Nat}, rl: DG.RLX<(Ustar.slen(name, 0) + 7 : U32), Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))>) -> U.Recs<BL.str_bytes(String.append(Ustar.pax_record(name), T)), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> kvs1>:
  match rl:
    case DG.RLX{+R0, +hr, +hl, +hh}:
      +N = String.length(name)
      +l = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
      +K = U32.to_nat(Ustar.ndigits(l))
      +X = Ustar.decw(K, l, SNil{})
      +ds = BL.str_bytes(X)
      +val = BL.str_bytes(name)
      +Y = String.append(" path=", String.append(name, "\n"))
      +rest = BL.str_bytes(T)
      +eY = Equal.cong(List<&2, U32>, List<&2, U32>, z => 32 <> 112 <> 97 <> 116 <> 104 <> 61 <> z, BL.str_bytes(String.append(String.append(name, "\n"), T)), List.append(&2, U32, val, 10 <> rest), Equal.trans(List<&2, U32>, BL.str_bytes(String.append(String.append(name, "\n"), T)), BL.str_bytes(String.append(name, String.append("\n", T))), List.append(&2, U32, val, 10 <> rest), Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), String.append(String.append(name, "\n"), T), String.append(name, String.append("\n", T)), T1.sapp.assoc(name, "\n", T)), RC.SBA(name, String.append("\n", T))))
      +hd = Equal.trans(List<&2, U32>, BL.str_bytes(String.append(String.append(X, Y), T)), BL.str_bytes(String.append(X, String.append(Y, T))), List.append(&2, U32, ds, 32 <> 112 <> 97 <> 116 <> 104 <> 61 <> List.append(&2, U32, val, 10 <> rest)), Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), String.append(String.append(X, Y), T), String.append(X, String.append(Y, T)), T1.sapp.assoc(X, Y, T)), Equal.trans(List<&2, U32>, BL.str_bytes(String.append(X, String.append(Y, T))), List.append(&2, U32, ds, BL.str_bytes(String.append(Y, T))), List.append(&2, U32, ds, 32 <> 112 <> 97 <> 116 <> 104 <> 61 <> List.append(&2, U32, val, 10 <> rest)), RC.SBA(X, String.append(Y, T)), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, ds, z), BL.str_bytes(String.append(Y, T)), 32 <> 112 <> 97 <> 116 <> 104 <> 61 <> List.append(&2, U32, val, 10 <> rest), eY)))
      +ne = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, ds)), Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(1n+R0, l, SNil{})))), True{}, Equal.cong(Nat, Bool, z => Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(z, l, SNil{})))), K, 1n+R0, hr), Equal.cong(Bool, Bool, z => Bool.not(z), List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(1n+R0, l, SNil{}))), False{}, RC.NEW(R0, (l / 10 : U32), (48 + l % 10 : U32), SNil{})))
      +hn = Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, ds)), U.ddigits(ds), ne, RC.DDG(K, l, SNil{}, {==}))
      +hv = Nt.lt.sub2(U32.to_nat(l), PX.E10(K), PX.E10(1n+R0), Equal.cong(Nat, Nat, z => PX.E10(z), K, 1n+R0, hr), hh)
      +lds = Equal.trans(Nat, List.length(&2, U32, ds), Pk.lenn(ds), 1n+R0, SL.LEN(ds), Equal.trans(Nat, Pk.lenn(ds), String.length(X), 1n+R0, Lk.lenn.sb(X), Equal.trans(Nat, String.length(X), Nat.add(K, 0n), 1n+R0, PX.len.w(K, l, SNil{}), Equal.trans(Nat, Nat.add(K, 0n), K, 1n+R0, Arr.C4.Nat.add_zero(K), hr))))
      +lval = Equal.trans(Nat, List.length(&2, U32, val), Pk.lenn(val), N, SL.LEN(val), Lk.lenn.sb(name))
      +e7 = Equal.trans(Nat, Nat.add(N, 7n), Nat.add(7n, N), Nat.add(4n, Nat.add(N, 3n)), Arr.C4.Nat.add_comm(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.add(3n, N), Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)))
      +eV = Equal.trans(Nat, U.decn.go(ds, 0n), U32.to_nat(l), Nat.add(1n+R0, Nat.add(N, 7n)), RC.DECN(K, l, hv), Equal.trans(Nat, U32.to_nat(l), Nat.add(1n+R0, U32.to_nat((Ustar.slen(name, 0) + 7 : U32))), Nat.add(1n+R0, Nat.add(N, 7n)), hl, Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(N, 7n), eb)))
      +eR = Equal.trans(Nat, Nat.add(1n+R0, Nat.add(N, 7n)), Nat.add(1n+R0, Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), Nat.add(N, 7n), Nat.add(4n, Nat.add(N, 3n)), e7), Equal.trans(Nat, Nat.add(1n+R0, Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(4n, Nat.add(N, 3n))), 1n+R0, List.length(&2, U32, ds), Equal.sym(Nat, List.length(&2, U32, ds), 1n+R0, lds)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(z, 3n))), N, List.length(&2, U32, val), Equal.sym(Nat, List.length(&2, U32, val), N, lval))))
      U.RCon{ds, [112, 97, 116, 104], val, rest, hd, hn, Equal.trans(Nat, U.decn.go(ds, 0n), Nat.add(1n+R0, Nat.add(N, 7n)), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), eV, eR), {==}, kvs1, r, {==}}

def RECZ.m(+name: String, +T: String, +kvs1: List<&2, U.Kv>, r: U.Recs<BL.str_bytes(T), kvs1>, +eb: {U32.to_nat((Ustar.slen(name, 0) + 7 : U32)) == Nat.add(String.length(name), 7n) : Nat}, rl: DG.RLX<(Ustar.slen(name, 0) + 7 : U32), Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))>) -> U.Recs<BL.str_bytes(String.append(String.append(Ustar.dec(Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32)), SNil{}), String.append(" size=", String.append(name, "\n"))), T)), U.Kv{[115, 105, 122, 101], BL.str_bytes(name)} <> kvs1>:
  match rl:
    case DG.RLX{+R0, +hr, +hl, +hh}:
      +N = String.length(name)
      +l = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
      +K = U32.to_nat(Ustar.ndigits(l))
      +X = Ustar.decw(K, l, SNil{})
      +ds = BL.str_bytes(X)
      +val = BL.str_bytes(name)
      +Y = String.append(" size=", String.append(name, "\n"))
      +rest = BL.str_bytes(T)
      +eY = Equal.cong(List<&2, U32>, List<&2, U32>, z => 32 <> 115 <> 105 <> 122 <> 101 <> 61 <> z, BL.str_bytes(String.append(String.append(name, "\n"), T)), List.append(&2, U32, val, 10 <> rest), Equal.trans(List<&2, U32>, BL.str_bytes(String.append(String.append(name, "\n"), T)), BL.str_bytes(String.append(name, String.append("\n", T))), List.append(&2, U32, val, 10 <> rest), Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), String.append(String.append(name, "\n"), T), String.append(name, String.append("\n", T)), T1.sapp.assoc(name, "\n", T)), RC.SBA(name, String.append("\n", T))))
      +hd = Equal.trans(List<&2, U32>, BL.str_bytes(String.append(String.append(X, Y), T)), BL.str_bytes(String.append(X, String.append(Y, T))), List.append(&2, U32, ds, 32 <> 115 <> 105 <> 122 <> 101 <> 61 <> List.append(&2, U32, val, 10 <> rest)), Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), String.append(String.append(X, Y), T), String.append(X, String.append(Y, T)), T1.sapp.assoc(X, Y, T)), Equal.trans(List<&2, U32>, BL.str_bytes(String.append(X, String.append(Y, T))), List.append(&2, U32, ds, BL.str_bytes(String.append(Y, T))), List.append(&2, U32, ds, 32 <> 115 <> 105 <> 122 <> 101 <> 61 <> List.append(&2, U32, val, 10 <> rest)), RC.SBA(X, String.append(Y, T)), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, ds, z), BL.str_bytes(String.append(Y, T)), 32 <> 115 <> 105 <> 122 <> 101 <> 61 <> List.append(&2, U32, val, 10 <> rest), eY)))
      +ne = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, ds)), Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(1n+R0, l, SNil{})))), True{}, Equal.cong(Nat, Bool, z => Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(z, l, SNil{})))), K, 1n+R0, hr), Equal.cong(Bool, Bool, z => Bool.not(z), List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(1n+R0, l, SNil{}))), False{}, RC.NEW(R0, (l / 10 : U32), (48 + l % 10 : U32), SNil{})))
      +hn = Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, ds)), U.ddigits(ds), ne, RC.DDG(K, l, SNil{}, {==}))
      +hv = Nt.lt.sub2(U32.to_nat(l), PX.E10(K), PX.E10(1n+R0), Equal.cong(Nat, Nat, z => PX.E10(z), K, 1n+R0, hr), hh)
      +lds = Equal.trans(Nat, List.length(&2, U32, ds), Pk.lenn(ds), 1n+R0, SL.LEN(ds), Equal.trans(Nat, Pk.lenn(ds), String.length(X), 1n+R0, Lk.lenn.sb(X), Equal.trans(Nat, String.length(X), Nat.add(K, 0n), 1n+R0, PX.len.w(K, l, SNil{}), Equal.trans(Nat, Nat.add(K, 0n), K, 1n+R0, Arr.C4.Nat.add_zero(K), hr))))
      +lval = Equal.trans(Nat, List.length(&2, U32, val), Pk.lenn(val), N, SL.LEN(val), Lk.lenn.sb(name))
      +e7 = Equal.trans(Nat, Nat.add(N, 7n), Nat.add(7n, N), Nat.add(4n, Nat.add(N, 3n)), Arr.C4.Nat.add_comm(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.add(3n, N), Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)))
      +eV = Equal.trans(Nat, U.decn.go(ds, 0n), U32.to_nat(l), Nat.add(1n+R0, Nat.add(N, 7n)), RC.DECN(K, l, hv), Equal.trans(Nat, U32.to_nat(l), Nat.add(1n+R0, U32.to_nat((Ustar.slen(name, 0) + 7 : U32))), Nat.add(1n+R0, Nat.add(N, 7n)), hl, Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(N, 7n), eb)))
      +eR = Equal.trans(Nat, Nat.add(1n+R0, Nat.add(N, 7n)), Nat.add(1n+R0, Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), Nat.add(N, 7n), Nat.add(4n, Nat.add(N, 3n)), e7), Equal.trans(Nat, Nat.add(1n+R0, Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(4n, Nat.add(N, 3n))), 1n+R0, List.length(&2, U32, ds), Equal.sym(Nat, List.length(&2, U32, ds), 1n+R0, lds)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(z, 3n))), N, List.length(&2, U32, val), Equal.sym(Nat, List.length(&2, U32, val), N, lval))))
      U.RCon{ds, [115, 105, 122, 101], val, rest, hd, hn, Equal.trans(Nat, U.decn.go(ds, 0n), Nat.add(1n+R0, Nat.add(N, 7n)), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), eV, eR), {==}, kvs1, r, {==}}

# a path record then T: its name's length plus 18 below Bd(Dd)
def RECPt(+name: String, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(String.length(name), 18n), Lk.Bd(Dd)) == True{} : Bool}, +T: String, +kvs1: List<&2, U.Kv>, r: U.Recs<BL.str_bytes(T), kvs1>) -> U.Recs<BL.str_bytes(String.append(Ustar.pax_record(name), T)), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> kvs1>:
  +N = String.length(name)
  +s = Ustar.slen(name, 0)
  +hN = Arr.V.Lt.mono(N, 18n, Lk.Bd(Dd), hB)
  +es = Equal.trans(Nat, U32.to_nat(s), Nat.add(N, 0n), N, PX.SLNd(Dd, h2, name, 0, 0n, {==}, Nt.lt.sub(Nat.add(N, 0n), N, Lk.Bd(Dd), Arr.C4.Nat.add_zero(N), hN)), Arr.C4.Nat.add_zero(N))
  +h7 = Arr.BP.lt.trans(Nat.add(N, 7n), Nat.add(N, 18n), Lk.Bd(Dd), Nt.lt.addl(N, 7n, 18n, {==}), hB)
  +eb = DG.UADD(s, 7, Nat.add(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(z, 7n), U32.to_nat(s), N, es), Dd, h2, h7)
  +e11 = Equal.trans(Nat, Nat.add(U32.to_nat((s + 7 : U32)), 11n), Nat.add(Nat.add(N, 7n), 11n), Nat.add(N, 18n), Equal.cong(Nat, Nat, z => Nat.add(z, 11n), U32.to_nat((s + 7 : U32)), Nat.add(N, 7n), eb), Arr.C4.Nat.add_assoc(N, 7n, 11n))
  RECP.m(name, T, kvs1, r, eb, DG.RLN((s + 7 : U32), Dd, h2, Nt.lt.sub(Nat.add(U32.to_nat((s + 7 : U32)), 11n), Nat.add(N, 18n), Lk.Bd(Dd), e11, hB)))

# a size record then T (its value is at most 64 digits)
def RECZt(+size: U64.U64, +T: String, +kvs1: List<&2, U.Kv>, r: U.Recs<BL.str_bytes(T), kvs1>) -> U.Recs<BL.str_bytes(String.append(Ustar.size_record(size), T)), U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(size))} <> kvs1>:
  +name = Ustar.dec64(size)
  +N = String.length(name)
  +s = Ustar.slen(name, 0)
  +hB = Nt.ltB(Nat.add(N, 18n), Nat.add(64n, 18n), Lk.Bd(12n), Nt.add.le.l(N, 64n, 18n, Hd.DLB(64n, False{}, size, SNil{})), {==})
  +hN = Arr.V.Lt.mono(N, 18n, Lk.Bd(12n), hB)
  +es = Equal.trans(Nat, U32.to_nat(s), Nat.add(N, 0n), N, PX.SLNd(12n, {==}, name, 0, 0n, {==}, Nt.lt.sub(Nat.add(N, 0n), N, Lk.Bd(12n), Arr.C4.Nat.add_zero(N), hN)), Arr.C4.Nat.add_zero(N))
  +h7 = Arr.BP.lt.trans(Nat.add(N, 7n), Nat.add(N, 18n), Lk.Bd(12n), Nt.lt.addl(N, 7n, 18n, {==}), hB)
  +eb = DG.UADD(s, 7, Nat.add(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(z, 7n), U32.to_nat(s), N, es), 12n, {==}, h7)
  +e11 = Equal.trans(Nat, Nat.add(U32.to_nat((s + 7 : U32)), 11n), Nat.add(Nat.add(N, 7n), 11n), Nat.add(N, 18n), Equal.cong(Nat, Nat, z => Nat.add(z, 11n), U32.to_nat((s + 7 : U32)), Nat.add(N, 7n), eb), Arr.C4.Nat.add_assoc(N, 7n, 11n))
  RECZ.m(name, T, kvs1, r, eb, DG.RLN((s + 7 : U32), 12n, {==}, Nt.lt.sub(Nat.add(U32.to_nat((s + 7 : U32)), 11n), Nat.add(N, 18n), Lk.Bd(12n), e11, hB)))

# a member's records, by needs: the path's ...
def RS.TF(+name: String, +size: U64.U64, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +eR: {Ustar.pax_recs(name, size) == Ustar.pax_record(name) : String}, +hB: {Nat.is_lt(Nat.add(String.length(name), 18n), Lk.Bd(K)) == True{} : Bool}) -> U.Recs<BL.str_bytes(Ustar.pax_recs(name, size)), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> []>:
  %Equal.trans(String, String.append(Ustar.pax_record(name), SNil{}), Ustar.pax_record(name), Ustar.pax_recs(name, size), T1.sapp.nil(Ustar.pax_record(name)), Equal.sym(String, Ustar.pax_recs(name, size), Ustar.pax_record(name), eR)) : U.Recs<BL.str_bytes(_), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> []>
  RECPt(name, K, h2, hB, SNil{}, [], U.RNil{{==}, {==}})

# ... the path's and the size's ...
def RS.TT(+name: String, +size: U64.U64, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +eR: {Ustar.pax_recs(name, size) == String.append(Ustar.pax_record(name), Ustar.size_record(size)) : String}, +hB: {Nat.is_lt(Nat.add(String.length(name), 18n), Lk.Bd(K)) == True{} : Bool}) -> U.Recs<BL.str_bytes(Ustar.pax_recs(name, size)), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(size))} <> []>:
  +pr = Ustar.pax_record(name)
  +sr = Ustar.size_record(size)
  %Equal.trans(String, String.append(pr, String.append(sr, SNil{})), String.append(pr, sr), Ustar.pax_recs(name, size), Equal.cong(String, String, z => String.append(pr, z), String.append(sr, SNil{}), sr, T1.sapp.nil(sr)), Equal.sym(String, Ustar.pax_recs(name, size), String.append(pr, sr), eR)) : U.Recs<BL.str_bytes(_), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(size))} <> []>
  RECPt(name, K, h2, hB, String.append(sr, SNil{}), U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(size))} <> [], RECZt(size, SNil{}, [], U.RNil{{==}, {==}}))

# ... the size's
def RS.FT(+name: String, +size: U64.U64, +eR: {Ustar.pax_recs(name, size) == Ustar.size_record(size) : String}) -> U.Recs<BL.str_bytes(Ustar.pax_recs(name, size)), U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(size))} <> []>:
  %Equal.trans(String, String.append(Ustar.size_record(size), SNil{}), Ustar.size_record(size), Ustar.pax_recs(name, size), T1.sapp.nil(Ustar.size_record(size)), Equal.sym(String, Ustar.pax_recs(name, size), Ustar.size_record(size), eR)) : U.Recs<BL.str_bytes(_), U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(size))} <> []>
  RECZt(size, SNil{}, [], U.RNil{{==}, {==}})

# Entries
# -------

# the member's header, its size field read (below 8 GiB) ...
def HOWN(+nm: String, +data: List<&2, U32>, +hl: {Nat.is_lt(String.length(nm), 101n) == True{} : Bool}, +hn: {T.nchars_ok(nm) == True{} : Bool}, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}, +nb: {Ustar.big_size(T.size_of(data)) == False{} : Bool}) -> U.Header<BL.str_bytes(Ustar.header(nm, T.size_of(data))), 48, BL.str_bytes(nm), List.length(&2, U32, data)>:
  %SZN(data, hf) : U.Header<BL.str_bytes(Ustar.header(nm, T.size_of(data))), 48, BL.str_bytes(nm), _>
  CF1.HDRS(48, nm, T.size_of(data), hl, hn, {==}, nb)

# ... or not (any size)
def HOVR(+nm: String, +data: List<&2, U32>, +hl: {Nat.is_lt(String.length(nm), 101n) == True{} : Bool}, +hn: {T.nchars_ok(nm) == True{} : Bool}) -> U.HeaderP<BL.str_bytes(Ustar.header(nm, T.size_of(data))), 48, BL.str_bytes(nm)>:
  CF1.HDRTP(48, nm, T.size_of(data), hl, hn, {==}, 512n, {==}, 15n, {==}, {==}, {==})

# an entry: its header block, the data, its padding, then an archive's rest
def ENTg(+ov: U.Ov, +blk: List<&2, U32>, +P0: List<&2, U32>, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +P: List<&2, U32>, +hP: {U.pick_path(ov, P0) == P : List<&2, U32>}, +Z: List<&2, U32>, +hZ: {List.length(&2, U32, Z) == U.pad512(List.length(&2, U32, data)) : Nat}, h: U.EHdr<ov, blk, 48, P0, List.length(&2, U32, data)>) -> U.Tar<ov, BL.app(blk, BL.app(data, BL.app(Z, R))), U.Ent{48, P, data} <> es1>:
  +hb = Equal.sym(List<&2, U32>, List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, Z, R))), BL.app(blk, BL.app(data, BL.app(Z, R))), LA3(blk, data, Z, R))
  +he = Equal.cong(List<&2, U32>, List<&2, U.Ent>, p => U.Ent{48, p, data} <> es1, P, U.pick_path(ov, P0), Equal.sym(List<&2, U32>, U.pick_path(ov, P0), P, hP))
  U.Entry{blk, 48, P0, List.length(&2, U32, data), h, {==}, data, Z, R, hb, {==}, hZ, es1, r, he}

# a pax block: the x header, the records s, their padding, then W
def PAXg(+s: String, +W: List<&2, U32>, +es: List<&2, U.Ent>, +kvs: List<&2, U.Kv>, rs: U.Recs<BL.str_bytes(s), kvs>, +hz: {U.size_ok(kvs) == True{} : Bool}, r: U.Tar<U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, W, es>, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hr: {Nat.is_lt(String.length(s), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(BL.str_bytes(Ustar.header_t("x", "PaxHeader", U64.from_u32(Ustar.slen(s, 0)))), BL.app(BL.str_bytes(s), BL.app(BL.str_bytes(Ustar.sfill(U32.to_nat(Ustar.pad32(Ustar.slen(s, 0))), 0, SNil{})), W))), es>:
  +nr = Ustar.slen(s, 0)
  +L = String.length(s)
  +k = U32.to_nat(Ustar.pad32(nr))
  +Hx = BL.str_bytes(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)))
  +Pd = BL.str_bytes(Ustar.sfill(k, 0, SNil{}))
  +hX = CF1.HDRT(120, "PaxHeader", nr, {==}, {==}, {==}, 512n, {==}, 15n, {==}, {==}, {==})
  +el = PX.SLNd(K, h2, s, 0, 0n, {==}, Nt.lt.sub(Nat.add(L, 0n), L, Lk.Bd(K), Arr.C4.Nat.add_zero(L), hr))
  +hd2 = Equal.trans(Nat, List.length(&2, U32, BL.str_bytes(s)), Pk.lenn(BL.str_bytes(s)), U32.to_nat(nr), SL.LEN(BL.str_bytes(s)),
    Equal.trans(Nat, Pk.lenn(BL.str_bytes(s)), L, U32.to_nat(nr), Lk.lenn.sb(s),
      Equal.trans(Nat, L, Nat.add(L, 0n), U32.to_nat(nr), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), Equal.sym(Nat, U32.to_nat(nr), Nat.add(L, 0n), el))))
  +hp2 = Equal.trans(Nat, List.length(&2, U32, Pd), Pk.lenn(Pd), U.pad512(U32.to_nat(nr)), SL.LEN(Pd),
    Equal.trans(Nat, Pk.lenn(Pd), String.length(Ustar.sfill(k, 0, SNil{})), U.pad512(U32.to_nat(nr)), Lk.lenn.sb(Ustar.sfill(k, 0, SNil{})),
      Equal.trans(Nat, String.length(Ustar.sfill(k, 0, SNil{})), Nat.add(k, 0n), U.pad512(U32.to_nat(nr)), T1.sfill.len(k, 0, SNil{}),
        Equal.trans(Nat, Nat.add(k, 0n), k, U.pad512(U32.to_nat(nr)), Arr.C4.Nat.add_zero(k), CF2.PADN(nr)))))
  +hb = Equal.sym(List<&2, U32>, List.append(&2, U32, Hx, List.append(&2, U32, BL.str_bytes(s), List.append(&2, U32, Pd, W))), BL.app(Hx, BL.app(BL.str_bytes(s), BL.app(Pd, W))), LA3(Hx, BL.str_bytes(s), Pd, W))
  U.PaxX{{==}, Hx, BL.str_bytes("PaxHeader"), U32.to_nat(nr), hX, BL.str_bytes(s), Pd, W, hb, hd2, hp2, kvs, rs, hz, r}

# A member
# --------

# no pax block: the header (its size field read), the data, the padding
def CFF(+name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +ep: {Ustar.needs_pax(name) == False{} : Bool}, +eb: {Ustar.big_size(T.size_of(data)) == False{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(T.xmember_bytes(name, data), R), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  +sz = T.size_of(data)
  +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  %EQB(False{}, name, data, R, NXE(name, sz, False{}, False{}, ep, eb)) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  ENTg(U.NoPax{}, BL.str_bytes(Ustar.header(name, sz)), BL.str_bytes(name), data, R, es1, r, BL.str_bytes(name), {==}, Z, PZ(data, hf), U.Own{{==}, HOWN(name, data, T1.NPLc(name, ep), hn, hf, eb)})

# a long or magic name, a small size: a pax block with the path record,
# then the header (cut to 100 bytes, its size field read)
def CTF(+name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +ep: {Ustar.needs_pax(name) == True{} : Bool}, +eb: {Ustar.big_size(T.size_of(data)) == False{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(String.length(name), 1023n), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(T.xmember_bytes(name, data), R), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  +sz = T.size_of(data)
  +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +V = BL.app(data, BL.app(Z, R))
  +rs = Ustar.pax_recs(name, sz)
  +nr = Ustar.slen(rs, 0)
  +A = Ustar.header_t("x", "PaxHeader", U64.from_u32(nr))
  +Ps = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +H2 = Ustar.header(nm, sz)
  +kvs = {[U.Kv{[112, 97, 116, 104], BL.str_bytes(name)}] : List<&2, U.Kv>}
  +eR = RX(True{}, False{}, name, sz, ep, eb)
  +hP = Equal.cong(Bool, List<&2, U32>, b => Maybe.default(&2, List<&2, U32>, U.nonempty.if(BL.str_bytes(name), b), BL.str_bytes(nm)), List.is_empty(&2, U32, BL.str_bytes(name)), False{}, NEP(name, ep))
  +inner = ENTg(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, BL.str_bytes(H2), BL.str_bytes(nm), data, R, es1, r, BL.str_bytes(name), hP, Z, PZ(data, hf), U.Own{{==}, HOWN(nm, data, T1.name.len(nm, HX.CUT100(name, hn)), NCUT(100n, name, hn), hf, eb)})
  %EQB(True{}, name, data, R, NXE(name, sz, True{}, False{}, ep, eb)) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  %PB(A, rs, Ps, H2, V) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  PAXg(rs, BL.app(BL.str_bytes(H2), V), U.Ent{48, BL.str_bytes(name), data} <> es1, kvs, RS.TF(name, sz, K, h2, eR, B18(String.length(name), Lk.Bd(K), hN)), {==}, inner, K, h2, Nt.lt.rw(String.length(rs), String.length(Ustar.pax_record(name)), Lk.Bd(K), Equal.cong(String, Nat, z => String.length(z), rs, Ustar.pax_record(name), eR), HRP(name, Lk.Bd(K), hN)))

# a long or magic name, a big size: a pax block with the path and size
# records, then the header (its size field not read)
def CTT(+name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +ep: {Ustar.needs_pax(name) == True{} : Bool}, +eb: {Ustar.big_size(T.size_of(data)) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(String.length(name), 1023n), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(T.xmember_bytes(name, data), R), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  +sz = T.size_of(data)
  +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +V = BL.app(data, BL.app(Z, R))
  +rs = Ustar.pax_recs(name, sz)
  +nr = Ustar.slen(rs, 0)
  +A = Ustar.header_t("x", "PaxHeader", U64.from_u32(nr))
  +Ps = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +H2 = Ustar.header(nm, sz)
  +kvs = {[U.Kv{[112, 97, 116, 104], BL.str_bytes(name)}, U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(sz))}] : List<&2, U.Kv>}
  +eR = RX(True{}, True{}, name, sz, ep, eb)
  +hP = Equal.cong(Bool, List<&2, U32>, b => Maybe.default(&2, List<&2, U32>, U.nonempty.if(BL.str_bytes(name), b), BL.str_bytes(nm)), List.is_empty(&2, U32, BL.str_bytes(name)), False{}, NEP(name, ep))
  +inner = ENTg(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, BL.str_bytes(H2), BL.str_bytes(nm), data, R, es1, r, BL.str_bytes(name), hP, Z, PZ(data, hf), U.Over{PSZ(data, hf), HOVR(nm, data, T1.name.len(nm, HX.CUT100(name, hn)), NCUT(100n, name, hn))})
  %EQB(True{}, name, data, R, NXE(name, sz, True{}, True{}, ep, eb)) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  %PB(A, rs, Ps, H2, V) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  PAXg(rs, BL.app(BL.str_bytes(H2), V), U.Ent{48, BL.str_bytes(name), data} <> es1, kvs, RS.TT(name, sz, K, h2, eR, B18(String.length(name), Lk.Bd(K), hN)), SOK(sz), inner, K, h2, Nt.lt.rw(String.length(rs), String.length(String.append(Ustar.pax_record(name), Ustar.size_record(sz))), Lk.Bd(K), Equal.cong(String, Nat, z => String.length(z), rs, String.append(Ustar.pax_record(name), Ustar.size_record(sz)), eR), HRB(name, sz, Lk.Bd(K), hN)))

# a short name, a big size: a pax block with the size record, then the
# header (its size field not read)
def CFT(+name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +ep: {Ustar.needs_pax(name) == False{} : Bool}, +eb: {Ustar.big_size(T.size_of(data)) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(String.length(name), 1023n), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(T.xmember_bytes(name, data), R), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  +sz = T.size_of(data)
  +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +V = BL.app(data, BL.app(Z, R))
  +rs = Ustar.pax_recs(name, sz)
  +nr = Ustar.slen(rs, 0)
  +A = Ustar.header_t("x", "PaxHeader", U64.from_u32(nr))
  +Ps = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
  +nm = Ustar.cut(100n, name)
  +H2 = Ustar.header(nm, sz)
  +kvs = {[U.Kv{[115, 105, 122, 101], BL.str_bytes(Ustar.dec64(sz))}] : List<&2, U.Kv>}
  +eR = RX(False{}, True{}, name, sz, ep, eb)
  +hP = Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), nm, name, Hd.CUTID(100n, name, T1.NPLc(name, ep)))
  +inner = ENTg(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, BL.str_bytes(H2), BL.str_bytes(nm), data, R, es1, r, BL.str_bytes(name), hP, Z, PZ(data, hf), U.Over{PSZ(data, hf), HOVR(nm, data, T1.name.len(nm, HX.CUT100(name, hn)), NCUT(100n, name, hn))})
  %EQB(True{}, name, data, R, NXE(name, sz, False{}, True{}, ep, eb)) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  %PB(A, rs, Ps, H2, V) : U.Tar<U.NoPax{}, _, U.Ent{48, BL.str_bytes(name), data} <> es1>
  PAXg(rs, BL.app(BL.str_bytes(H2), V), U.Ent{48, BL.str_bytes(name), data} <> es1, kvs, RS.FT(name, sz, eR), SOK(sz), inner, K, h2, Nt.lt.rw(String.length(rs), String.length(Ustar.size_record(sz)), Lk.Bd(K), Equal.cong(String, Nat, z => String.length(z), rs, Ustar.size_record(sz), eR), HRS(sz, String.length(name), Lk.Bd(K), hN)))

# the member's bytes before R, by needs_pax and big_size
def STEP(np: Bool, nb: Bool, +name: String, +data: List<&2, U32>, +R: List<&2, U32>, +es1: List<&2, U.Ent>, r: U.Tar<U.NoPax{}, R, es1>, +ep: {Ustar.needs_pax(name) == np : Bool}, +eb: {Ustar.big_size(T.size_of(data)) == nb : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}, +K: Nat, +h2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(String.length(name), 1023n), Lk.Bd(K)) == True{} : Bool}) -> U.Tar<U.NoPax{}, BL.app(T.xmember_bytes(name, data), R), U.Ent{48, BL.str_bytes(name), data} <> es1>:
  match np, nb:
    case False{}, False{}:
      CFF(name, data, R, es1, r, ep, eb, hn, hf)
    case True{}, False{}:
      CTF(name, data, R, es1, r, ep, eb, hn, hf, K, h2, hN)
    case True{}, True{}:
      CTT(name, data, R, es1, r, ep, eb, hn, hf, K, h2, hN)
    case False{}, True{}:
      CFT(name, data, R, es1, r, ep, eb, hn, hf, K, h2, hN)

# The archive
# -----------

def TAR(c: List<&2, T5.Md>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +fit: {T.xsizes_ok(T5.mup(c)) == True{} : Bool}) -> U.Tar<U.NoPax{}, T.xarchive(T5.mup(c)), ents(T5.mup(c))>:
  match c:
    case Nil{}:
      U.End{{==}, 2n, {==}, {==}, {==}}
    case Con{T5.Md{+name, +data}, +t}:
      +ok1 = Arr.BP.and.l(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hn = Arr.BP.and.l(T.nchars_ok(name), BL.bytes_ok(data), ok1)
      +okt = Arr.BP.and.r(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      STEP(Ustar.needs_pax(name), Ustar.big_size(T.size_of(data)), name, data, T.xarchive(T5.mup(t)), ents(T5.mup(t)), TAR(t, K, hK1, hq, hK2, h1023, okt, Arr.BP.and.r(Bool.and(BL.large(BL.str_bytes(name)), T.below(64n, List.length(&2, U32, data))), T.xsizes_ok(T5.mup(t)), fit)), {==}, {==}, hn, BELOW(64n, List.length(&2, U32, data), Arr.BP.and.r(BL.large(BL.str_bytes(name)), T.below(64n, List.length(&2, U32, data)), Arr.BP.and.l(Bool.and(BL.large(BL.str_bytes(name)), T.below(64n, List.length(&2, U32, data))), T.xsizes_ok(T5.mup(t)), fit))), K, hK2, NBD.d(name, K, hK1, hq, hK2, h1023, Arr.BP.and.l(BL.large(BL.str_bytes(name)), T.below(64n, List.length(&2, U32, data)), Arr.BP.and.l(Bool.and(BL.large(BL.str_bytes(name)), T.below(64n, List.length(&2, U32, data))), T.xsizes_ok(T5.mup(t)), fit))))

# The bytes
# ---------

def NPSn(+name: String, +hc: {T.nchars_ok(name) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {T.str_ok(name, 0) == True{} : Bool}:
  Equal.trans(Bool, T.str_ok(name, 0), T.str_ok(Ustar.cut(100n, name), 0), True{}, Equal.cong(String, Bool, s => T.str_ok(s, 0), name, Ustar.cut(100n, name), Equal.sym(String, Ustar.cut(100n, name), name, Hd.CUTID(100n, name, T1.NPLc(name, hp)))), HX.CUT100(name, hc))

# head.bend's ECOK.b, for a name of any length
def ECn.b(b: Bool, +name: String, +size: U64.U64, +hc: {T.nchars_ok(name) == True{} : Bool}, +hp: {Ustar.needs_x(name, size) == b : Bool}) -> {BL.chars_ok(Ustar.entry_if(b, name, size)) == True{} : Bool}:
  match b:
    case False{}:
      Hd.HCOK(name, size, NPSn(name, hc, Hd.NXP(name, size, hp)))
    case True{}:
      +r = Ustar.pax_recs(name, size)
      +nr = Ustar.slen(r, 0)
      +F = Ustar.field(100, "PaxHeader")
      +Pd = Ustar.sfill(U32.to_nat(Ustar.pad32(nr)), 0, SNil{})
      +nm = Ustar.cut(100n, name)
      +hph = Equal.trans(Bool, BL.chars_ok(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr))), BL.chars_ok(String.append(F, T1.HTt(120, F, nr))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(F, T1.HTt(120, F, nr)), T1.HEQ.t(120, "PaxHeader", nr, {==})), Lk.chars_ok.app(F, T1.HTt(120, F, nr), {==}, Hd.cok.HTx(F, nr)))
      +hrp = Lk.chars_ok.app(r, Pd, Hd.RCOK(name, size, hc), T2.cok.sfill(U32.to_nat(Ustar.pad32(nr)), SNil{}, {==}))
      +hpb = Lk.chars_ok.app(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd), hph, hrp)
      Lk.chars_ok.app(String.append(Ustar.header_t("x", "PaxHeader", U64.from_u32(nr)), String.append(r, Pd)), Ustar.header(nm, size), hpb, Hd.HCOK(nm, size, HX.CUT100(name, hc)))

def IBX(c: List<&2, T5.Md>, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}) -> {U.is_bytes(T.xarchive(T5.mup(c))) == True{} : Bool}:
  match c:
    case Nil{}:
      CF2.IB.zeros(1024n)
    case Con{T5.Md{+name, +data}, +t}:
      +sz = T.size_of(data)
      +Z = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +ok1 = Arr.BP.and.l(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hn = Arr.BP.and.l(T.nchars_ok(name), BL.bytes_ok(data), ok1)
      +hbd = Arr.BP.and.r(T.nchars_ok(name), BL.bytes_ok(data), ok1)
      +okt = Arr.BP.and.r(Bool.and(T.nchars_ok(name), BL.bytes_ok(data)), T.xmembers_ok(T5.mup(t)), ok)
      +hE = ECn.b(Ustar.needs_x(name, sz), name, sz, hn, {==})
      +hM = CF2.IB.app(BL.str_bytes(Ustar.entry_head(name, sz)), BL.app(data, Z), CF2.IB.sb(Ustar.entry_head(name, sz), hE), CF2.IB.app(data, Z, CF2.IB.ok(data, hbd), CF2.IB.zeros(U32.to_nat(Ustar.padding(sz)))))
      CF2.IB.app(T.xmember_bytes(name, data), T.xarchive(T5.mup(t)), hM, IBX(t, okt))

# The law
# -------

def CONFu(+c: List<&2, T5.Md>, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +fit: {T.xsizes_ok(T5.mup(c)) == True{} : Bool}) -> U.Archive<T.xarchive(T5.mup(c)), ents(T5.mup(c))>:
  U.Archive{IBX(c, ok), TAR(c, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), ok, fit)}
