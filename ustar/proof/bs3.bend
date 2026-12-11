# head_spec, part 3: base-256 fields. Division by 256^k as k divisions
# by 256 (dv; DVP: by up(8k, 1), never a closed power), a U32's quotient
# by 2^(8k) (DVU, through AR.A.pow), Ustar.be32's bytes as SPEC's bek
# (BE4); bek past a value's bytes is zeros (DV0) and ignores what is above
# them (BKL). Then the fields with base-256 forms: f_id (FID), f_size
# (FSZ) and f_mtime of a time that is not negative (FMTp).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ./tar2.bend as T2
import ./dig.bend as DI
import ./bs1.bend as B1
import ./bs2.bend as B2

# Division
# --------

# Q·M + R, R below M: divides into (Q, R)
def UNQ(M: Nat, +Q: Nat, +R: Nat, +V: Nat, +e: {Nat.add(Nat.mul(Q, M), R) == V : Nat}, +hr: {Nat.is_lt(R, M) == True{} : Bool}) -> {Nat.divmod(V, M) == (Q, R) : Nat & Nat}:
  match M:
    case 0n:
      Nt.lt0.no({Nat.divmod(V, 0n) == (Q, R) : Nat & Nat}, R, hr)
    case 1n+(+b):
      Equal.trans(Nat & Nat, Nat.divmod(V, 1n+b), Nat.divmod(Nat.add(Nat.mul(Q, 1n+b), R), 1n+b), (Q, R),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod(z, 1n+b), V, Nat.add(Nat.mul(Q, 1n+b), R), Equal.sym(Nat, Nat.add(Nat.mul(Q, 1n+b), R), V, e)),
        B1.DIVU(Q, b, R, hr))

def UNQd(+M: Nat, +Q: Nat, +R: Nat, +V: Nat, +e: {Nat.add(Nat.mul(Q, M), R) == V : Nat}, +hr: {Nat.is_lt(R, M) == True{} : Bool}) -> {Nat.div(V, M) == Q : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.div.go(p), Nat.divmod(V, M), (Q, R), UNQ(M, Q, R, V, e, hr))

def UNQm(+M: Nat, +Q: Nat, +R: Nat, +V: Nat, +e: {Nat.add(Nat.mul(Q, M), R) == V : Nat}, +hr: {Nat.is_lt(R, M) == True{} : Bool}) -> {Nat.mod(V, M) == R : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod(V, M), (Q, R), UNQ(M, Q, R, V, e, hr))

def MUL1(V: Nat) -> {Nat.mul(V, 1n) == V : Nat}:
  match V:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(p, 1n), p, MUL1(p))

def DIV1(+V: Nat) -> {Nat.div(V, 1n) == V : Nat}:
  UNQd(1n, V, 0n, V, Equal.trans(Nat, Nat.add(Nat.mul(V, 1n), 0n), Nat.mul(V, 1n), V, Arr.C4.Nat.add_zero(Nat.mul(V, 1n)), MUL1(V)), {==})

def M256(Q: Nat) -> {Nat.mul(Q, 256n) == Arr.C4.Nat.up(8n, Q) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => Nat.add(256n, z), Nat.mul(q, 256n), Arr.C4.Nat.up(8n, q), M256(q))

# dividing by 256 Y is dividing by 256, then by Y
def NDD(+V: Nat, +Y: Nat, +hY: {Nat.is_lt(0n, Y) == True{} : Bool}) -> {Nat.div(V, Arr.C4.Nat.up(8n, Y)) == Nat.div(Nat.div(V, 256n), Y) : Nat}:
  +a = Nat.div(V, 256n)
  +r1 = Nat.mod(V, 256n)
  +q = Nat.div(a, Y)
  +r2 = Nat.mod(a, Y)
  +h1 = DI.DMr(256n, V, {==})
  +h2 = DI.DMr(Y, a, hY)
  +U8 = Arr.C4.Nat.up(8n, Y)
  +X = Nat.mul(q, U8)
  +P = Arr.C4.Nat.up(8n, r2)
  +S = Nat.add(P, r1)
  +e1 = Equal.trans(Nat, Arr.C4.Nat.up(8n, a), Arr.C4.Nat.up(8n, Nat.add(Nat.mul(q, Y), r2)), Nat.add(X, P),
    Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(8n, z), a, Nat.add(Nat.mul(q, Y), r2), Equal.sym(Nat, Nat.add(Nat.mul(q, Y), r2), a, DI.DMg(Y, a, hY))),
    Equal.trans(Nat, Arr.C4.Nat.up(8n, Nat.add(Nat.mul(q, Y), r2)), Nat.add(Arr.C4.Nat.up(8n, Nat.mul(q, Y)), P), Nat.add(X, P), Nx.upadd(8n, Nat.mul(q, Y), r2),
      Equal.cong(Nat, Nat, z => Nat.add(z, P), Arr.C4.Nat.up(8n, Nat.mul(q, Y)), X, Equal.sym(Nat, X, Arr.C4.Nat.up(8n, Nat.mul(q, Y)), Arr.V.Up.mul(8n, q, Y)))))
  +e2 = Equal.trans(Nat, Nat.add(X, S), Nat.add(Nat.add(X, P), r1), V, Equal.sym(Nat, Nat.add(Nat.add(X, P), r1), Nat.add(X, S), Arr.C4.Nat.add_assoc(X, P, r1)),
    Equal.trans(Nat, Nat.add(Nat.add(X, P), r1), Nat.add(Arr.C4.Nat.up(8n, a), r1), V, Equal.cong(Nat, Nat, z => Nat.add(z, r1), Nat.add(X, P), Arr.C4.Nat.up(8n, a), Equal.sym(Nat, Arr.C4.Nat.up(8n, a), Nat.add(X, P), e1)),
      Equal.trans(Nat, Nat.add(Arr.C4.Nat.up(8n, a), r1), Nat.add(Nat.mul(a, 256n), r1), V, Equal.cong(Nat, Nat, z => Nat.add(z, r1), Arr.C4.Nat.up(8n, a), Nat.mul(a, 256n), Equal.sym(Nat, Nat.mul(a, 256n), Arr.C4.Nat.up(8n, a), M256(a))),
        DI.DMg(256n, V, {==}))))
  +l1 = Nt.lt.add2(r1, 256n, P, P, h1, Nt.le.refl(P))
  +l2 = Equal.trans(Bool, Nat.is_lt(S, Arr.C4.Nat.up(8n, 1n+r2)), Nat.is_lt(Nat.add(r1, P), Nat.add(256n, P)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(256n, P)), S, Nat.add(r1, P), Arr.C4.Nat.add_comm(P, r1)), l1)
  +l3 = Nt.nlt.le(Arr.C4.Nat.up(8n, 1n+r2), U8, Equal.trans(Bool, Nat.is_lt(U8, Arr.C4.Nat.up(8n, 1n+r2)), Nat.is_lt(Y, 1n+r2), False{}, Nt.upLt(8n, Y, 1n+r2), Nt.le.flip(1n+r2, Y, h2)))
  UNQd(U8, q, S, V, e2, Nt.lt.le2(S, Arr.C4.Nat.up(8n, 1n+r2), U8, l2, l3))

# k divisions by 256 (the first one innermost, as bek makes them)
def T8(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      8n+T8(p)

def dv(k: Nat, +V: Nat) -> Nat:
  match k:
    case 0n:
      V
    case 1n+p:
      dv(p, Nat.div(V, 256n))

def DVP(k: Nat, +V: Nat) -> {Nat.div(V, Arr.C4.Nat.up(T8(k), 1n)) == dv(k, V) : Nat}:
  match k:
    case 0n:
      DIV1(V)
    case 1n+(+p):
      +Y = Arr.C4.Nat.up(T8(p), 1n)
      Equal.trans(Nat, Nat.div(V, Arr.C4.Nat.up(8n, Y)), Nat.div(Nat.div(V, 256n), Y), dv(p, Nat.div(V, 256n)), NDD(V, Y, Nt.UL(T8(p), 1n)), DVP(p, Nat.div(V, 256n)))

# below 256^k: k divisions leave 0
def DV0(+k: Nat, +V: Nat, +h: {Nat.is_lt(V, Arr.C4.Nat.up(T8(k), 1n)) == True{} : Bool}) -> {dv(k, V) == 0n : Nat}:
  +M = Arr.C4.Nat.up(T8(k), 1n)
  Equal.trans(Nat, dv(k, V), Nat.div(V, M), 0n, Equal.sym(Nat, Nat.div(V, M), dv(k, V), DVP(k, V)), UNQd(M, 0n, V, V, {==}, h))

# 2^K below 2^F + 1, F symbolic (no closed power converted)
def P2F(+K: Nat, +F: Nat, +h: {Nat.is_lt(K, F) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), 1n+Arr.C4.Nat.up(F, 1n)) == True{} : Bool}:
  Nt.lt.succ(Arr.AR.P2(K), Arr.C4.Nat.up(F, 1n), Arr.AR.p2.lt(K, F, h))

# a U32 divided by 2^(8k)
def DVU(+k: Nat, +v: U32, +hK: {Nat.is_lt(T8(k), 31n) == True{} : Bool}) -> {U32.to_nat((v / Arr.AR.A.pow(T8(k)) : U32)) == dv(k, U32.to_nat(v)) : Nat}:
  +K = T8(k)
  +c = Arr.AR.A.pow(K)
  +V = U32.to_nat(v)
  +C = U32.to_nat(c)
  +ec = Arr.AR.pow.val(K, Nt.lt.succ(K, 31n, hK))
  +hb0 = Equal.trans(Bool, Nat.is_lt(0n, C), Nat.is_lt(0n, Arr.AR.P2(K)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), C, Arr.AR.P2(K), ec), Nt.UL(K, 1n))
  +hb = Equal.trans(Bool, Nat.is_lt(C, 1n+Arr.C4.Nat.up(31n, 1n)), Nat.is_lt(Arr.AR.P2(K), 1n+Arr.C4.Nat.up(31n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.C4.Nat.up(31n, 1n)), C, Arr.AR.P2(K), ec),
    P2F(K, 31n, hK))
  +d = UNQd(C, U32.to_nat((v / c : U32)), U32.to_nat((v % c : U32)), V, Nt.ud.eq(v, c, DM.div.ok(v, c, hb0, hb)), Nt.ud.lt(v, c, DM.div.ok(v, c, hb0, hb)))
  Equal.trans(Nat, U32.to_nat((v / c : U32)), Nat.div(V, C), dv(k, V), Equal.sym(Nat, Nat.div(V, C), U32.to_nat((v / c : U32)), d),
    Equal.trans(Nat, Nat.div(V, C), Nat.div(V, Arr.AR.P2(K)), dv(k, V), Equal.cong(Nat, Nat, z => Nat.div(V, z), C, Arr.AR.P2(K), ec), DVP(k, V)))

# a byte of a U32
def U256G(+w: U32) -> {U32.from_nat(Nat.mod(U32.to_nat(w), 256n)) == (w % 256 : U32) : U32}:
  +m = UNQm(256n, U32.to_nat((w / 256 : U32)), U32.to_nat((w % 256 : U32)), U32.to_nat(w), Nt.ud.eq(w, 256, DM.div.ok(w, 256, {==}, {==})), Nt.ud.lt(w, 256, DM.div.ok(w, 256, {==}, {==})))
  Equal.trans(U32, U32.from_nat(Nat.mod(U32.to_nat(w), 256n)), U32.from_nat(U32.to_nat((w % 256 : U32))), (w % 256 : U32),
    Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.mod(U32.to_nat(w), 256n), U32.to_nat((w % 256 : U32)), m), Nt.fn.tn((w % 256 : U32)))

# byte k (from the right) of be32
def BYk(+k: Nat, +v: U32, +hK: {Nat.is_lt(T8(k), 31n) == True{} : Bool}) -> {((v / Arr.AR.A.pow(T8(k)) : U32) % 256 : U32) == U32.from_nat(Nat.mod(dv(k, U32.to_nat(v)), 256n)) : U32}:
  +w = (v / Arr.AR.A.pow(T8(k)) : U32)
  Equal.trans(U32, (w % 256 : U32), U32.from_nat(Nat.mod(U32.to_nat(w), 256n)), U32.from_nat(Nat.mod(dv(k, U32.to_nat(v)), 256n)), Equal.sym(U32, U32.from_nat(Nat.mod(U32.to_nat(w), 256n)), (w % 256 : U32), U256G(w)),
    Equal.cong(Nat, U32, z => U32.from_nat(Nat.mod(z, 256n)), U32.to_nat(w), dv(k, U32.to_nat(v)), DVU(k, v, hK)))

# Ustar.be32's 4 bytes are SPEC's bek(4)
def BE4(+v: U32, +tail: String) -> {BL.str_bytes(Ustar.be32(v, tail)) == U.bek(4n, U32.to_nat(v), BL.str_bytes(tail)) : List<&2, U32>}:
  +V = U32.to_nat(v)
  +t = BL.str_bytes(tail)
  +x3 = ((v / Arr.AR.A.pow(T8(3n)) : U32) % 256 : U32)
  +x2 = ((v / Arr.AR.A.pow(T8(2n)) : U32) % 256 : U32)
  +x1 = ((v / Arr.AR.A.pow(T8(1n)) : U32) % 256 : U32)
  +x0 = (v % 256 : U32)
  +y3 = U32.from_nat(Nat.mod(dv(3n, V), 256n))
  +y2 = U32.from_nat(Nat.mod(dv(2n, V), 256n))
  +y1 = U32.from_nat(Nat.mod(dv(1n, V), 256n))
  +y0 = U32.from_nat(Nat.mod(V, 256n))
  Equal.trans(List<&2, U32>, x3 <> x2 <> x1 <> x0 <> t, y3 <> x2 <> x1 <> x0 <> t, y3 <> y2 <> y1 <> y0 <> t,
    Equal.cong(U32, List<&2, U32>, z => z <> x2 <> x1 <> x0 <> t, x3, y3, BYk(3n, v, {==})),
    Equal.trans(List<&2, U32>, y3 <> x2 <> x1 <> x0 <> t, y3 <> y2 <> x1 <> x0 <> t, y3 <> y2 <> y1 <> y0 <> t,
      Equal.cong(U32, List<&2, U32>, z => y3 <> z <> x1 <> x0 <> t, x2, y2, BYk(2n, v, {==})),
      Equal.trans(List<&2, U32>, y3 <> y2 <> x1 <> x0 <> t, y3 <> y2 <> y1 <> x0 <> t, y3 <> y2 <> y1 <> y0 <> t,
        Equal.cong(U32, List<&2, U32>, z => y3 <> y2 <> z <> x0 <> t, x1, y1, BYk(1n, v, {==})),
        Equal.cong(U32, List<&2, U32>, z => y3 <> y2 <> y1 <> z <> t, x0, y0, Equal.sym(U32, y0, x0, U256G(v))))))

# bek past a value's bytes
# ------------------------

# k bytes of 256^k X + L are L's
def BKL(k: Nat, +X: Nat, +L: Nat, +t: List<&2, U32>) -> {U.bek(k, Nat.add(Arr.C4.Nat.up(T8(k), X), L), t) == U.bek(k, L, t) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +Z = Arr.C4.Nat.up(T8(p), X)
      +W = Nat.add(Arr.C4.Nat.up(8n, Z), L)
      +dL = Nat.div(L, 256n)
      +mL = Nat.mod(L, 256n)
      +e = Equal.trans(Nat, Nat.add(Nat.mul(Nat.add(Z, dL), 256n), mL), Nat.add(Nat.add(Nat.mul(Z, 256n), Nat.mul(dL, 256n)), mL), W,
        Equal.cong(Nat, Nat, y => Nat.add(y, mL), Nat.mul(Nat.add(Z, dL), 256n), Nat.add(Nat.mul(Z, 256n), Nat.mul(dL, 256n)), Arr.V.Mul.add.l(Z, dL, 256n)),
        Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(Z, 256n), Nat.mul(dL, 256n)), mL), Nat.add(Nat.mul(Z, 256n), Nat.add(Nat.mul(dL, 256n), mL)), W, Arr.C4.Nat.add_assoc(Nat.mul(Z, 256n), Nat.mul(dL, 256n), mL),
          Equal.trans(Nat, Nat.add(Nat.mul(Z, 256n), Nat.add(Nat.mul(dL, 256n), mL)), Nat.add(Arr.C4.Nat.up(8n, Z), Nat.add(Nat.mul(dL, 256n), mL)), W,
            Equal.cong(Nat, Nat, y => Nat.add(y, Nat.add(Nat.mul(dL, 256n), mL)), Nat.mul(Z, 256n), Arr.C4.Nat.up(8n, Z), M256(Z)),
            Equal.cong(Nat, Nat, y => Nat.add(Arr.C4.Nat.up(8n, Z), y), Nat.add(Nat.mul(dL, 256n), mL), L, DI.DMg(256n, L, {==})))))
      +hr = DI.DMr(256n, L, {==})
      +dm = UNQd(256n, Nat.add(Z, dL), mL, W, e, hr)
      +mm = UNQm(256n, Nat.add(Z, dL), mL, W, e, hr)
      Equal.trans(List<&2, U32>, U.bek(p, Nat.div(W, 256n), U32.from_nat(Nat.mod(W, 256n)) <> t), U.bek(p, Nat.add(Z, dL), U32.from_nat(Nat.mod(W, 256n)) <> t), U.bek(p, dL, U32.from_nat(mL) <> t),
        Equal.cong(Nat, List<&2, U32>, y => U.bek(p, y, U32.from_nat(Nat.mod(W, 256n)) <> t), Nat.div(W, 256n), Nat.add(Z, dL), dm),
        Equal.trans(List<&2, U32>, U.bek(p, Nat.add(Z, dL), U32.from_nat(Nat.mod(W, 256n)) <> t), U.bek(p, Nat.add(Z, dL), U32.from_nat(mL) <> t), U.bek(p, dL, U32.from_nat(mL) <> t),
          Equal.cong(Nat, List<&2, U32>, y => U.bek(p, Nat.add(Z, dL), U32.from_nat(y) <> t), Nat.mod(W, 256n), mL, mm),
          BKL(p, X, dL, U32.from_nat(mL) <> t)))

# below 2^32, as up(T8(4), 1) (the closed 2^32 is never converted)
def UVN(+L: Nat, +hL: {Nat.is_lt(L, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(L, Arr.C4.Nat.up(T8(4n), 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(L, Arr.C4.Nat.up(T8(4n), 1n)), Nat.is_lt(L, Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(L, Arr.C4.Nat.up(z, 1n)), T8(4n), 32n, {==}), hL)

def UV(+v: U32) -> {Nat.is_lt(U32.to_nat(v), Arr.C4.Nat.up(T8(4n), 1n)) == True{} : Bool}:
  UVN(U32.to_nat(v), Nt.u.val(v))

# 4 divisions of 2^32 H + L, L below 2^32, leave H
def DV4H(+H: Nat, +L: Nat, +hL: {Nat.is_lt(L, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {dv(4n, Nat.add(U64.up(32n, H), L)) == H : Nat}:
  +V = Nat.add(U64.up(32n, H), L)
  +M = Arr.C4.Nat.up(T8(4n), 1n)
  +mh = Equal.trans(Nat, Nat.mul(H, M), Arr.C4.Nat.up(T8(4n), Nat.mul(H, 1n)), U64.up(32n, H), Arr.V.Up.mul(T8(4n), H, 1n),
    Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(T8(4n), z), Nat.mul(H, 1n), H, MUL1(H)))
  Equal.trans(Nat, dv(4n, V), Nat.div(V, M), H, Equal.sym(Nat, Nat.div(V, M), dv(4n, V), DVP(4n, V)),
    UNQd(M, H, L, V, Equal.cong(Nat, Nat, z => Nat.add(z, L), Nat.mul(H, M), U64.up(32n, H), mh), UVN(L, hL)))

# The fields
# ----------

# 7 bytes of a U32: three zeros, then its 4
def BZ3(+v: U32, +t: List<&2, U32>) -> {U.bek(7n, U32.to_nat(v), t) == 0 <> 0 <> 0 <> U.bek(4n, U32.to_nat(v), t) : List<&2, U32>}:
  +V = U32.to_nat(v)
  Equal.cong(Nat, List<&2, U32>, z => U.bek(3n, z, U.bek(4n, V, t)), dv(4n, V), 0n, DV0(4n, V, UV(v)))

def B7(+v: U32) -> {BL.str_bytes(SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(v, "")}}}}) == 128 <> U.bek(7n, U32.to_nat(v), []) : List<&2, U32>}:
  +V = U32.to_nat(v)
  Equal.trans(List<&2, U32>, 128 <> 0 <> 0 <> 0 <> BL.str_bytes(Ustar.be32(v, "")), 128 <> 0 <> 0 <> 0 <> U.bek(4n, V, []), 128 <> U.bek(7n, V, []),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => 128 <> 0 <> 0 <> 0 <> z, BL.str_bytes(Ustar.be32(v, "")), U.bek(4n, V, []), BE4(v, "")),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => 128 <> z, 0 <> 0 <> 0 <> U.bek(4n, V, []), U.bek(7n, V, []), Equal.sym(List<&2, U32>, U.bek(7n, V, []), 0 <> 0 <> 0 <> U.bek(4n, V, []), BZ3(v, []))))

def FIDc(c6: Bool, c7: Bool, c8: Bool, +v: U32) -> {BL.str_bytes(Bool.pick(String, c6, Ustar.octal(6n, v, " \0"), Bool.pick(String, c7, Ustar.octal(7n, v, "\0"), Bool.pick(String, c8, Ustar.octal(8n, v, ""), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(v, "")}}}})))) == U.f_id.if(c6, c7, c8, U32.to_nat(v)) : List<&2, U32>}:
  match c6 c7 c8:
    case True{} _ _:
      B1.ODIG(6n, v, " \0")
    case False{} True{} _:
      B1.ODIG(7n, v, "\0")
    case False{} False{} True{}:
      B1.ODIG(8n, v, "")
    case False{} False{} False{}:
      B7(v)

# mode, uid, gid and the device numbers
def FID(+v: U32) -> {BL.str_bytes(Hd.f_id(v)) == U.f_id(U32.to_nat(v)) : List<&2, U32>}:
  +V = U32.to_nat(v)
  +c6 = U32.is_lt(v, 262144)
  +c7 = U32.is_lt(v, 2097152)
  +c8 = U32.is_lt(v, 16777216)
  +o6 = U.ofits(6n, V)
  +o7 = U.ofits(7n, V)
  +o8 = U.ofits(8n, V)
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_id(v)), U.f_id.if(c6, c7, c8, V), U.f_id.if(o6, o7, o8, V), FIDc(c6, c7, c8, v),
    Equal.trans(List<&2, U32>, U.f_id.if(c6, c7, c8, V), U.f_id.if(o6, c7, c8, V), U.f_id.if(o6, o7, o8, V), Equal.cong(Bool, List<&2, U32>, z => U.f_id.if(z, c7, c8, V), c6, o6, Equal.sym(Bool, o6, c6, B2.OF6(v))),
      Equal.trans(List<&2, U32>, U.f_id.if(o6, c7, c8, V), U.f_id.if(o6, o7, c8, V), U.f_id.if(o6, o7, o8, V), Equal.cong(Bool, List<&2, U32>, z => U.f_id.if(o6, z, c8, V), c7, o7, Equal.sym(Bool, o7, c7, B2.OF7(v))),
        Equal.cong(Bool, List<&2, U32>, z => U.f_id.if(o6, o7, z, V), c8, o8, Equal.sym(Bool, o8, c8, B2.OF8(v))))))

# k + 8 bytes of a U64 (k zeros, the high word's 4, the low word's 4)
def BH(+k: Nat, +hi: U32, +lo: U32, +t: List<&2, U32>) -> {U.bek(Nat.add(8n, k), U64.to_nat(U64.U64{hi, lo}), t) == U.bek(k, 0n, U.bek(4n, U32.to_nat(hi), U.bek(4n, U32.to_nat(lo), t))) : List<&2, U32>}:
  +H = U32.to_nat(hi)
  +L = U32.to_nat(lo)
  +V = Nat.add(U64.up(32n, H), L)
  +e1 = Equal.cong(Nat, List<&2, U32>, z => U.bek(k, dv(4n, z), U.bek(4n, z, U.bek(4n, V, t))), dv(4n, V), H, DV4H(H, L, Nt.u.val(lo)))
  +e2 = Equal.cong(Nat, List<&2, U32>, z => U.bek(k, z, U.bek(4n, H, U.bek(4n, V, t))), dv(4n, H), 0n, DV0(4n, H, UV(hi)))
  +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bek(k, 0n, U.bek(4n, H, z)), U.bek(4n, V, t), U.bek(4n, L, t), BKL(4n, H, L, t))
  Equal.trans(List<&2, U32>, U.bek(k, dv(4n, dv(4n, V)), U.bek(4n, dv(4n, V), U.bek(4n, V, t))), U.bek(k, dv(4n, H), U.bek(4n, H, U.bek(4n, V, t))), U.bek(k, 0n, U.bek(4n, H, U.bek(4n, L, t))), e1,
    Equal.trans(List<&2, U32>, U.bek(k, dv(4n, H), U.bek(4n, H, U.bek(4n, V, t))), U.bek(k, 0n, U.bek(4n, H, U.bek(4n, V, t))), U.bek(k, 0n, U.bek(4n, H, U.bek(4n, L, t))), e2, e3))

# a U64's 8 bytes: be32 of its words
def BE8(+hi: U32, +lo: U32, +tail: String) -> {BL.str_bytes(Ustar.be32(hi, Ustar.be32(lo, tail))) == U.bek(4n, U32.to_nat(hi), U.bek(4n, U32.to_nat(lo), BL.str_bytes(tail))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.be32(hi, Ustar.be32(lo, tail))), U.bek(4n, U32.to_nat(hi), BL.str_bytes(Ustar.be32(lo, tail))), U.bek(4n, U32.to_nat(hi), U.bek(4n, U32.to_nat(lo), BL.str_bytes(tail))), BE4(hi, Ustar.be32(lo, tail)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bek(4n, U32.to_nat(hi), z), BL.str_bytes(Ustar.be32(lo, tail)), U.bek(4n, U32.to_nat(lo), BL.str_bytes(tail)), BE4(lo, tail)))

def B11(+v: U64.U64) -> {BL.str_bytes(SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(U64.high(v), Hd.be32(U64.low(v), ""))}}}}) == 128 <> U.bek(11n, U64.to_nat(v), []) : List<&2, U32>}:
  match v:
    case U64.U64{+hi, +lo}:
      +X = U.bek(4n, U32.to_nat(hi), U.bek(4n, U32.to_nat(lo), []))
      Equal.trans(List<&2, U32>, 128 <> 0 <> 0 <> 0 <> BL.str_bytes(Ustar.be32(hi, Ustar.be32(lo, ""))), 128 <> U.bek(3n, 0n, X), 128 <> U.bek(11n, U64.to_nat(U64.U64{hi, lo}), []),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => 128 <> 0 <> 0 <> 0 <> z, BL.str_bytes(Ustar.be32(hi, Ustar.be32(lo, ""))), X, BE8(hi, lo, "")),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => 128 <> z, U.bek(3n, 0n, X), U.bek(11n, U64.to_nat(U64.U64{hi, lo}), []), Equal.sym(List<&2, U32>, U.bek(11n, U64.to_nat(U64.U64{hi, lo}), []), U.bek(3n, 0n, X), BH(3n, hi, lo, []))))

def FSZc(c11: Bool, c12: Bool, +v: U64.U64) -> {BL.str_bytes(Bool.pick(String, c11, Ustar.digs(11n, v, 8, " "), Bool.pick(String, c12, Ustar.digs(12n, v, 8, ""), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(U64.high(v), Hd.be32(U64.low(v), ""))}}}}))) == U.f_size.if(c11, c12, U64.to_nat(v)) : List<&2, U32>}:
  match c11 c12:
    case True{} _:
      B2.DIGS(11n, v, " ")
    case False{} True{}:
      B2.DIGS(12n, v, "")
    case False{} False{}:
      B11(v)

# the size field
def FSZ(+v: U64.U64) -> {BL.str_bytes(Hd.f_size(v)) == U.f_size(U64.to_nat(v)) : List<&2, U32>}:
  +V = U64.to_nat(v)
  +c11 = U32.is_lt(U64.high(v), 2)
  +c12 = U32.is_lt(U64.high(v), 16)
  +o11 = U.ofits(11n, V)
  +o12 = U.ofits(12n, V)
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_size(v)), U.f_size.if(c11, c12, V), U.f_size.if(o11, o12, V), FSZc(c11, c12, v),
    Equal.trans(List<&2, U32>, U.f_size.if(c11, c12, V), U.f_size.if(o11, c12, V), U.f_size.if(o11, o12, V), Equal.cong(Bool, List<&2, U32>, z => U.f_size.if(z, c12, V), c11, o11, Equal.sym(Bool, o11, c11, B2.OF11(v))),
      Equal.cong(Bool, List<&2, U32>, z => U.f_size.if(o11, z, V), c12, o12, Equal.sym(Bool, o12, c12, B2.OF12(v)))))

def B10(+v: U64.U64) -> {BL.str_bytes(SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(U64.high(v), Hd.be32(U64.low(v), " "))}}}) == 128 <> U.bek(10n, U64.to_nat(v), U.SPC()) : List<&2, U32>}:
  match v:
    case U64.U64{+hi, +lo}:
      +X = U.bek(4n, U32.to_nat(hi), U.bek(4n, U32.to_nat(lo), [32]))
      Equal.trans(List<&2, U32>, 128 <> 0 <> 0 <> BL.str_bytes(Ustar.be32(hi, Ustar.be32(lo, " "))), 128 <> U.bek(2n, 0n, X), 128 <> U.bek(10n, U64.to_nat(U64.U64{hi, lo}), [32]),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => 128 <> 0 <> 0 <> z, BL.str_bytes(Ustar.be32(hi, Ustar.be32(lo, " "))), X, BE8(hi, lo, " ")),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => 128 <> z, U.bek(2n, 0n, X), U.bek(10n, U64.to_nat(U64.U64{hi, lo}), [32]), Equal.sym(List<&2, U32>, U.bek(10n, U64.to_nat(U64.U64{hi, lo}), [32]), U.bek(2n, 0n, X), BH(2n, hi, lo, [32]))))

def FMTc(c: Bool, +v: U64.U64) -> {BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(U64.high(v), Hd.be32(U64.low(v), " "))}}})) == U.f_mtime.if(False{}, c, U64.to_nat(v)) : List<&2, U32>}:
  match c:
    case True{}:
      B2.DIGS(11n, v, " ")
    case False{}:
      B10(v)

# the mtime field of a time that is not negative
def FMTp(+v: U64.U64, +en: {T.mt_neg(v) == False{} : Bool}) -> {BL.str_bytes(Hd.f_mtime(v)) == U.f_mtime(False{}, U64.to_nat(v)) : List<&2, U32>}:
  +h = U64.high(v)
  +c = U32.is_lt(h, 2)
  +V = U64.to_nat(v)
  +B = Hd.be32(h, Hd.be32(U64.low(v), " "))
  +e1 = Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), SCon{Chr{(Hd.pick(z, 255, 0) .|. 128 : U32)}, SCon{Chr{Hd.pick(z, 255, 0)}, SCon{Chr{Hd.pick(z, 255, 0)}, B}}})), U32.is_le(2147483648, h), False{}, en)
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_mtime(v)), BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, B}}})), U.f_mtime(False{}, V), e1,
    Equal.trans(List<&2, U32>, BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, B}}})), U.f_mtime.if(False{}, c, V), U.f_mtime(False{}, V), FMTc(c, v),
      Equal.cong(Bool, List<&2, U32>, z => U.f_mtime.if(False{}, z, V), c, U.ofits(11n, V), Equal.sym(Bool, U.ofits(11n, V), c, B2.OF11(v)))))
