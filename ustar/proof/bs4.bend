# head_spec, part 4: the mtime field of a negative time. bsdtar writes
# 0xff 0xff 0xff and the 8 bytes of the int64 (two's complement); SPEC
# writes the complement of the 11 bytes of sec - 1, sec the magnitude.
# F(k) is 256^k - 1 (FUP), never evaluated; the complement of bek(k, N)
# is bek(k, F(k) - N) (CPL); sub_borrow gives sec + V = 2^64 (SUBF1/2:
# sec - 1 is below 2^64 and F(8) - (sec - 1) is V). FMTn is the field;
# FMT puts it with bs3's FMTp.
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ./dig.bend as DI
import ./bs2.bend as B2
import ./bs3.bend as B3

# 256^k - 1
def F(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(255n, Arr.C4.Nat.up(8n, F(p)))

def FUP(k: Nat) -> {1n+F(k) == Arr.C4.Nat.up(B3.T8(k), 1n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(8n, z), 1n+F(p), Arr.C4.Nat.up(B3.T8(p), 1n), FUP(p))

# 256 Q + R against 256 X, R below 256: Q against X
def LT256(Q: Nat, X: Nat, +R: Nat, +hR: {Nat.is_lt(R, 256n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Arr.C4.Nat.up(8n, Q), R), Arr.C4.Nat.up(8n, X)) == Nat.is_lt(Q, X) : Bool}:
  match Q X:
    case 0n 0n:
      Nt.lt0(R)
    case 0n 1n+(+x):
      Nt.lt.le2(R, 256n, Arr.C4.Nat.up(8n, 1n+x), hR, Nt.le.addr(256n, Arr.C4.Nat.up(8n, x)))
    case 1n+q 0n:
      {==}
    case 1n+q 1n+x:
      LT256(q, x, R, hR)

def TNF(+r: Nat, +hr: {Nat.is_lt(r, 256n) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(r)) == r : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  Wx.TNFN(r, U, Nx.upE(32n, 1n), Nt.lt.le2(r, 256n, U, hr, Nt.lt.succ(256n, U, Nt.p2up(8n, 32n, {==}))))

# 255 - a byte
def BC(+r: Nat, +hr: {Nat.is_lt(r, 256n) == True{} : Bool}) -> {(255 - U32.from_nat(r) : U32) == U32.from_nat(Nat.sub(255n, r)) : U32}:
  +x = U32.from_nat(r)
  +ex = TNF(r, hr)
  +ns = Equal.trans(Bool, Nat.is_lt(U32.to_nat(255), U32.to_nat(x)), Nat.is_lt(255n, r), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(255n, z), U32.to_nat(x), r, ex), Nt.le.flip(r, 255n, hr))
  +es = Equal.trans(Nat, U32.to_nat((255 - x : U32)), Nat.sub(255n, U32.to_nat(x)), Nat.sub(255n, r), Arr.BP.U.sub(255, x, ns),
    Equal.cong(Nat, Nat, z => Nat.sub(255n, z), U32.to_nat(x), r, ex))
  Equal.trans(U32, (255 - x : U32), U32.from_nat(U32.to_nat((255 - x : U32))), U32.from_nat(Nat.sub(255n, r)), Equal.sym(U32, U32.from_nat(U32.to_nat((255 - x : U32))), (255 - x : U32), Nt.fn.tn((255 - x : U32))),
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat((255 - x : U32)), Nat.sub(255n, r), es))

# the complement of k bytes of N is k bytes of F(k) - N
def CPL(k: Nat, +N: Nat, +t: List<&2, U32>, +h: {Nat.is_lt(N, 1n+F(k)) == True{} : Bool}) -> {U.cmpl(U.bek(k, N, t)) == U.bek(k, Nat.sub(F(k), N), U.cmpl(t)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +Fp = F(p)
      +a = Nat.div(N, 256n)
      +r = Nat.mod(N, 256n)
      +hr = DI.DMr(256n, N, {==})
      +eN = Equal.trans(Nat, Nat.add(Arr.C4.Nat.up(8n, a), r), Nat.add(Nat.mul(a, 256n), r), N,
        Equal.cong(Nat, Nat, z => Nat.add(z, r), Arr.C4.Nat.up(8n, a), Nat.mul(a, 256n), Equal.sym(Nat, Nat.mul(a, 256n), Arr.C4.Nat.up(8n, a), B3.M256(a))), DI.DMg(256n, N, {==}))
      +h8 = Equal.trans(Bool, Nat.is_lt(Nat.add(Arr.C4.Nat.up(8n, a), r), Arr.C4.Nat.up(8n, 1n+Fp)), Nat.is_lt(N, Arr.C4.Nat.up(8n, 1n+Fp)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(8n, 1n+Fp)), Nat.add(Arr.C4.Nat.up(8n, a), r), N, eN), h)
      +ha = Equal.trans(Bool, Nat.is_lt(a, 1n+Fp), Nat.is_lt(Nat.add(Arr.C4.Nat.up(8n, a), r), Arr.C4.Nat.up(8n, 1n+Fp)), True{},
        Equal.sym(Bool, Nat.is_lt(Nat.add(Arr.C4.Nat.up(8n, a), r), Arr.C4.Nat.up(8n, 1n+Fp)), Nat.is_lt(a, 1n+Fp), LT256(a, 1n+Fp, r, hr)), h8)
      +A2 = Nat.sub(Fp, a)
      +R2 = Nat.sub(255n, r)
      +eA = Arr.V.Sub.back(Fp, a, Nt.le.flip(a, Fp, ha))
      +eR = Arr.V.Sub.back(255n, r, Nt.le.flip(r, 255n, hr))
      +X = Nat.add(Arr.C4.Nat.up(8n, A2), R2)
      +eNX = Equal.trans(Nat, Nat.add(N, X), Nat.add(Nat.add(Arr.C4.Nat.up(8n, a), r), X), F(1n+p),
        Equal.cong(Nat, Nat, z => Nat.add(z, X), N, Nat.add(Arr.C4.Nat.up(8n, a), r), Equal.sym(Nat, Nat.add(Arr.C4.Nat.up(8n, a), r), N, eN)),
        Equal.trans(Nat, Nat.add(Nat.add(Arr.C4.Nat.up(8n, a), r), X), Nat.add(Nat.add(Arr.C4.Nat.up(8n, a), Arr.C4.Nat.up(8n, A2)), Nat.add(r, R2)), F(1n+p), Arr.C4.Nat.add_swap(Arr.C4.Nat.up(8n, a), r, Arr.C4.Nat.up(8n, A2), R2),
          Equal.trans(Nat, Nat.add(Nat.add(Arr.C4.Nat.up(8n, a), Arr.C4.Nat.up(8n, A2)), Nat.add(r, R2)), Nat.add(Arr.C4.Nat.up(8n, Nat.add(a, A2)), Nat.add(r, R2)), F(1n+p),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(r, R2)), Nat.add(Arr.C4.Nat.up(8n, a), Arr.C4.Nat.up(8n, A2)), Arr.C4.Nat.up(8n, Nat.add(a, A2)), Equal.sym(Nat, Arr.C4.Nat.up(8n, Nat.add(a, A2)), Nat.add(Arr.C4.Nat.up(8n, a), Arr.C4.Nat.up(8n, A2)), Nx.upadd(8n, a, A2))),
            Equal.trans(Nat, Nat.add(Arr.C4.Nat.up(8n, Nat.add(a, A2)), Nat.add(r, R2)), Nat.add(Arr.C4.Nat.up(8n, Fp), 255n), F(1n+p),
              Equal.trans(Nat, Nat.add(Arr.C4.Nat.up(8n, Nat.add(a, A2)), Nat.add(r, R2)), Nat.add(Arr.C4.Nat.up(8n, Fp), Nat.add(r, R2)), Nat.add(Arr.C4.Nat.up(8n, Fp), 255n),
                Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(8n, z), Nat.add(r, R2)), Nat.add(a, A2), Fp, eA),
                Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(8n, Fp), z), Nat.add(r, R2), 255n, eR)),
              Arr.C4.Nat.add_comm(Arr.C4.Nat.up(8n, Fp), 255n)))))
      +eX = Equal.trans(Nat, Nat.sub(F(1n+p), N), Nat.sub(Nat.add(N, X), N), X, Equal.cong(Nat, Nat, z => Nat.sub(z, N), F(1n+p), Nat.add(N, X), Equal.sym(Nat, Nat.add(N, X), F(1n+p), eNX)), Arr.V.Sub.add(N, X))
      +hR2 = Equal.trans(Bool, Nat.is_lt(R2, 256n), Nat.is_lt(R2, 1n+Nat.add(r, R2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(R2, 1n+z), 255n, Nat.add(r, R2), Equal.sym(Nat, Nat.add(r, R2), 255n, eR)), Nt.le.addl(r, R2))
      +eXm = Equal.trans(Nat, Nat.add(Nat.mul(A2, 256n), R2), X, X, Equal.cong(Nat, Nat, z => Nat.add(z, R2), Nat.mul(A2, 256n), Arr.C4.Nat.up(8n, A2), B3.M256(A2)), {==})
      +dX = B3.UNQd(256n, A2, R2, X, eXm, hR2)
      +mX = B3.UNQm(256n, A2, R2, X, eXm, hR2)
      +ct = U.cmpl(t)
      +ih = CPL(p, a, U32.from_nat(r) <> t, ha)
      +eb = Equal.cong(U32, List<&2, U32>, z => U.bek(p, A2, z <> ct), (255 - U32.from_nat(r) : U32), U32.from_nat(R2), BC(r, hr))
      +rhs = Equal.trans(List<&2, U32>, U.bek(1n+p, Nat.sub(F(1n+p), N), ct), U.bek(1n+p, X, ct), U.bek(p, A2, U32.from_nat(R2) <> ct),
        Equal.cong(Nat, List<&2, U32>, z => U.bek(1n+p, z, ct), Nat.sub(F(1n+p), N), X, eX),
        Equal.trans(List<&2, U32>, U.bek(p, Nat.div(X, 256n), U32.from_nat(Nat.mod(X, 256n)) <> ct), U.bek(p, A2, U32.from_nat(Nat.mod(X, 256n)) <> ct), U.bek(p, A2, U32.from_nat(R2) <> ct),
          Equal.cong(Nat, List<&2, U32>, z => U.bek(p, z, U32.from_nat(Nat.mod(X, 256n)) <> ct), Nat.div(X, 256n), A2, dX),
          Equal.cong(Nat, List<&2, U32>, z => U.bek(p, A2, U32.from_nat(z) <> ct), Nat.mod(X, 256n), R2, mX)))
      Equal.trans(List<&2, U32>, U.cmpl(U.bek(p, a, U32.from_nat(r) <> t)), U.bek(p, A2, U32.from_nat(R2) <> ct), U.bek(1n+p, Nat.sub(F(1n+p), N), ct),
        Equal.trans(List<&2, U32>, U.cmpl(U.bek(p, a, U32.from_nat(r) <> t)), U.bek(p, A2, (255 - U32.from_nat(r) : U32) <> ct), U.bek(p, A2, U32.from_nat(R2) <> ct), ih, eb),
        Equal.sym(List<&2, U32>, U.bek(1n+p, Nat.sub(F(1n+p), N), ct), U.bek(p, A2, U32.from_nat(R2) <> ct), rhs))

# appending after bek's bytes
def BKA(k: Nat, +V: Nat, +t: List<&2, U32>, +u: List<&2, U32>) -> {List.append(&2, U32, U.bek(k, V, t), u) == U.bek(k, V, List.append(&2, U32, t, u)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      BKA(p, Nat.div(V, 256n), U32.from_nat(Nat.mod(V, 256n)) <> t, u)

# sec + V = 1 + F: sec - 1 is at most F, F - (sec - 1) is V
def PRD(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+p:
      p

def SUBF1(S: Nat, +V: Nat, +Fk: Nat, +e: {Nat.add(S, V) == 1n+Fk : Nat}, +hV: {Nat.is_lt(V, 1n+Fk) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(S, 1n), 1n+Fk) == True{} : Bool}:
  match S:
    case 0n:
      Nt.clash.ft({Nat.is_lt(Nat.sub(0n, 1n), 1n+Fk) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+Fk, 1n+Fk), True{}, Equal.sym(Bool, Nat.is_lt(1n+Fk, 1n+Fk), False{}, Nt.lt.nsucc(Fk, 1n+Fk, Nt.lt.self(Fk))), Equal.trans(Bool, Nat.is_lt(1n+Fk, 1n+Fk), Nat.is_lt(V, 1n+Fk), True{}, Equal.sym(Bool, Nat.is_lt(V, 1n+Fk), Nat.is_lt(1n+Fk, 1n+Fk), Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Fk), V, 1n+Fk, e)), hV)))
    case 1n+(+n):
      +e2 = Equal.cong(Nat, Nat, z => PRD(z), 1n+Nat.add(n, V), 1n+Fk, e)
      +b = Equal.trans(Bool, Nat.is_lt(n, 1n+Fk), Nat.is_lt(n, 1n+Nat.add(n, V)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(n, 1n+z), Fk, Nat.add(n, V), Equal.sym(Nat, Nat.add(n, V), Fk, e2)), Nt.le.addr(n, V))
      Equal.trans(Bool, Nat.is_lt(Nat.sub(n, 0n), 1n+Fk), Nat.is_lt(n, 1n+Fk), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Fk), Nat.sub(n, 0n), n, DM.sub0(n)), b)

def SUBF2(S: Nat, +V: Nat, +Fk: Nat, +e: {Nat.add(S, V) == 1n+Fk : Nat}, +hV: {Nat.is_lt(V, 1n+Fk) == True{} : Bool}) -> {Nat.sub(Fk, Nat.sub(S, 1n)) == V : Nat}:
  match S:
    case 0n:
      Nt.clash.ft({Nat.sub(Fk, Nat.sub(0n, 1n)) == V : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(1n+Fk, 1n+Fk), True{}, Equal.sym(Bool, Nat.is_lt(1n+Fk, 1n+Fk), False{}, Nt.lt.nsucc(Fk, 1n+Fk, Nt.lt.self(Fk))), Equal.trans(Bool, Nat.is_lt(1n+Fk, 1n+Fk), Nat.is_lt(V, 1n+Fk), True{}, Equal.sym(Bool, Nat.is_lt(V, 1n+Fk), Nat.is_lt(1n+Fk, 1n+Fk), Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Fk), V, 1n+Fk, e)), hV)))
    case 1n+(+n):
      +e2 = Equal.cong(Nat, Nat, z => PRD(z), 1n+Nat.add(n, V), 1n+Fk, e)
      Equal.trans(Nat, Nat.sub(Fk, Nat.sub(n, 0n)), Nat.sub(Nat.add(n, V), n), V,
        Equal.trans(Nat, Nat.sub(Fk, Nat.sub(n, 0n)), Nat.sub(Fk, n), Nat.sub(Nat.add(n, V), n), Equal.cong(Nat, Nat, z => Nat.sub(Fk, z), Nat.sub(n, 0n), n, DM.sub0(n)),
          Equal.cong(Nat, Nat, z => Nat.sub(z, n), Fk, Nat.add(n, V), Equal.sym(Nat, Nat.add(n, V), Fk, e2))),
        Arr.V.Sub.add(n, V))

# 2^64 is 1 + F(8)
def W8() -> {U64.up(64n, 1n) == 1n+F(8n) : Nat}:
  Equal.trans(Nat, U64.up(64n, 1n), Arr.C4.Nat.up(64n, 1n), 1n+F(8n), Nx.upE(64n, 1n),
    Equal.trans(Nat, Arr.C4.Nat.up(64n, 1n), Arr.C4.Nat.up(B3.T8(8n), 1n), 1n+F(8n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), 64n, B3.T8(8n), {==}),
      Equal.sym(Nat, 1n+F(8n), Arr.C4.Nat.up(B3.T8(8n), 1n), FUP(8n))))

def POS(H: Nat, +L: Nat, +h: {Nat.is_lt(H, 2n) == False{} : Bool}) -> {Nat.is_lt(0n, Nat.add(U64.up(32n, H), L)) == True{} : Bool}:
  match H:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, Nat.add(U64.up(32n, 0n), L)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+q:
      {==}

def Z0A(+X: Nat) -> {Nat.add(U64.to_nat(U64.zero()), X) == X : Nat}:
  {==}

# the impl's bytes for a negative time
def NIMP(c: Bool, z: Bool, -D: String, -B: String, +ec: {c == False{} : Bool}, +ez: {z == True{} : Bool}) -> {Bool.pick(String, c, D, SCon{Chr{(Hd.pick(z, 255, 0) .|. 128 : U32)}, SCon{Chr{Hd.pick(z, 255, 0)}, SCon{Chr{Hd.pick(z, 255, 0)}, B}}}) == SCon{Chr{255}, SCon{Chr{255}, SCon{Chr{255}, B}}} : String}:
  match c z:
    case False{} True{}:
      {==}
    case True{} _:
      Nt.clash.ft({Bool.pick(String, True{}, D, SCon{Chr{(Hd.pick(z, 255, 0) .|. 128 : U32)}, SCon{Chr{Hd.pick(z, 255, 0)}, SCon{Chr{Hd.pick(z, 255, 0)}, B}}}) == SCon{Chr{255}, SCon{Chr{255}, SCon{Chr{255}, B}}} : String}, Equal.sym(Bool, True{}, False{}, ec))
    case False{} False{}:
      Nt.clash.ft({Bool.pick(String, False{}, D, SCon{Chr{(Hd.pick(False{}, 255, 0) .|. 128 : U32)}, SCon{Chr{Hd.pick(False{}, 255, 0)}, SCon{Chr{Hd.pick(False{}, 255, 0)}, B}}}) == SCon{Chr{255}, SCon{Chr{255}, SCon{Chr{255}, B}}} : String}, ez)

# the mtime field of a negative time
def FMTn(+v: U64.U64, +en: {T.mt_neg(v) == True{} : Bool}) -> {BL.str_bytes(Hd.f_mtime(v)) == U.f_mtime(True{}, T.mt_mag(True{}, v)) : List<&2, U32>}:
  match v:
    case U64.U64{+hi, +lo}:
      +H = U32.to_nat(hi)
      +L = U32.to_nat(lo)
      +w : U64.U64 = U64.U64{hi, lo}
      +V = U64.to_nat(w)
      +S = U64.to_nat(U64.sub(U64.zero(), w))
      +N = Nat.sub(S, 1n)
      +F8 = F(8n)
      +nh = B2.NEGH(hi, en)
      +nH = Equal.trans(Bool, Nat.is_lt(H, 2n), U32.is_lt(hi, 2), False{}, Equal.sym(Bool, U32.is_lt(hi, 2), Nat.is_lt(H, 2n), Arr.AR.u32.lt(hi, 2)), nh)
      +elt = Equal.trans(Bool, U64.lt(U64.zero(), w), Nat.is_lt(0n, V), True{}, UP.LT(U64.zero(), w), POS(H, L, nH))
      +eS = Equal.trans(Nat, Nat.add(S, V), Nat.add(U64.to_nat(U64.zero()), U64.up(64n, U64.bit(U64.lt(U64.zero(), w)))), 1n+F8, UP.SUBB(U64.zero(), w),
        Equal.trans(Nat, Nat.add(U64.to_nat(U64.zero()), U64.up(64n, U64.bit(U64.lt(U64.zero(), w)))), U64.up(64n, U64.bit(U64.lt(U64.zero(), w))), 1n+F8, Z0A(U64.up(64n, U64.bit(U64.lt(U64.zero(), w)))),
          Equal.trans(Nat, U64.up(64n, U64.bit(U64.lt(U64.zero(), w))), U64.up(64n, 1n), 1n+F8,
            Equal.trans(Nat, U64.up(64n, U64.bit(U64.lt(U64.zero(), w))), U64.up(64n, U64.bit(True{})), U64.up(64n, 1n), Equal.cong(Bool, Nat, z => U64.up(64n, U64.bit(z)), U64.lt(U64.zero(), w), True{}, elt),
              Equal.cong(Nat, Nat, z => U64.up(64n, z), U64.bit(True{}), 1n, {==})),
            W8())))
      +hV = Equal.trans(Bool, Nat.is_lt(V, 1n+F8), Nat.is_lt(V, U64.up(64n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(V, z), 1n+F8, U64.up(64n, 1n), Equal.sym(Nat, U64.up(64n, 1n), 1n+F8, W8())), UP.VAL(w))
      +hN = SUBF1(S, V, F8, eS, hV)
      +eV = SUBF2(S, V, F8, eS, hV)
      +hN8 = Equal.trans(Bool, Nat.is_lt(N, Arr.C4.Nat.up(B3.T8(8n), 1n)), Nat.is_lt(N, 1n+F8), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), Arr.C4.Nat.up(B3.T8(8n), 1n), 1n+F8, Equal.sym(Nat, 1n+F8, Arr.C4.Nat.up(B3.T8(8n), 1n), FUP(8n))), hN)
      +E = U.cmpl([])
      +Y = U.bek(4n, H, U.bek(4n, L, E))
      +Y32 = U.bek(4n, H, U.bek(4n, L, [32]))
      +s1 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, U.cmpl(U.bek(3n, z, U.bek(8n, N, []))), [32]), B3.dv(8n, N), 0n, B3.DV0(8n, N, hN8))
      +s2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, 255 <> 255 <> 255 <> z, [32]), U.cmpl(U.bek(8n, N, [])), U.bek(8n, Nat.sub(F8, N), E), CPL(8n, N, [], hN))
      +s3 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, 255 <> 255 <> 255 <> U.bek(8n, z, E), [32]), Nat.sub(F8, N), V, eV)
      +s4 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, 255 <> 255 <> 255 <> z, [32]), U.bek(8n, V, E), Y, B3.BH(0n, hi, lo, E))
      +s5 = Equal.trans(List<&2, U32>, List.append(&2, U32, Y, [32]), U.bek(4n, H, List.append(&2, U32, U.bek(4n, L, E), [32])), Y32, BKA(4n, H, U.bek(4n, L, E), [32]),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bek(4n, H, z), List.append(&2, U32, U.bek(4n, L, E), [32]), U.bek(4n, L, [32]), BKA(4n, L, E, [32])))
      +spec = Equal.trans(List<&2, U32>, List.append(&2, U32, U.cmpl(U.bek(3n, B3.dv(8n, N), U.bek(8n, N, []))), [32]), List.append(&2, U32, 255 <> 255 <> 255 <> U.cmpl(U.bek(8n, N, [])), [32]), 255 <> 255 <> 255 <> Y32, s1,
        Equal.trans(List<&2, U32>, List.append(&2, U32, 255 <> 255 <> 255 <> U.cmpl(U.bek(8n, N, [])), [32]), List.append(&2, U32, 255 <> 255 <> 255 <> U.bek(8n, Nat.sub(F8, N), E), [32]), 255 <> 255 <> 255 <> Y32, s2,
          Equal.trans(List<&2, U32>, List.append(&2, U32, 255 <> 255 <> 255 <> U.bek(8n, Nat.sub(F8, N), E), [32]), List.append(&2, U32, 255 <> 255 <> 255 <> U.bek(8n, V, E), [32]), 255 <> 255 <> 255 <> Y32, s3,
            Equal.trans(List<&2, U32>, List.append(&2, U32, 255 <> 255 <> 255 <> U.bek(8n, V, E), [32]), List.append(&2, U32, 255 <> 255 <> 255 <> Y, [32]), 255 <> 255 <> 255 <> Y32, s4,
              Equal.cong(List<&2, U32>, List<&2, U32>, z => 255 <> 255 <> 255 <> z, List.append(&2, U32, Y, [32]), Y32, s5)))))
      +B = Hd.be32(hi, Hd.be32(lo, " "))
      +impl = Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_mtime(w)), BL.str_bytes(SCon{Chr{255}, SCon{Chr{255}, SCon{Chr{255}, B}}}), 255 <> 255 <> 255 <> Y32,
        Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Hd.f_mtime(w), SCon{Chr{255}, SCon{Chr{255}, SCon{Chr{255}, B}}}, NIMP(U32.is_lt(hi, 2), U32.is_le(2147483648, hi), Ustar.digs(11n, w, 8, " "), B, nh, en)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => 255 <> 255 <> 255 <> z, BL.str_bytes(B), Y32, B3.BE8(hi, lo, " ")))
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_mtime(w)), 255 <> 255 <> 255 <> Y32, U.f_mtime(True{}, S), impl,
        Equal.sym(List<&2, U32>, List.append(&2, U32, U.cmpl(U.bek(3n, B3.dv(8n, N), U.bek(8n, N, []))), [32]), 255 <> 255 <> 255 <> Y32, spec))

def FMTc(n: Bool, +v: U64.U64, +en: {T.mt_neg(v) == n : Bool}) -> {BL.str_bytes(Hd.f_mtime(v)) == U.f_mtime(n, T.mt_mag(n, v)) : List<&2, U32>}:
  match n:
    case True{}:
      FMTn(v, en)
    case False{}:
      B3.FMTp(v, en)

# the mtime field
def FMT(+v: U64.U64) -> {BL.str_bytes(Hd.f_mtime(v)) == U.f_mtime(T.mt_neg(v), T.mt_mag(T.mt_neg(v), v)) : List<&2, U32>}:
  FMTc(T.mt_neg(v), v, {==})
