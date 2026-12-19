# Step 11's lemma for lrg (PAR-PLAN.md 10): at a hit the view facts about
# a region's end reader hold. The chain stands at xq = 8 (bp + inb) - cnt
# (mod 2^32) after a region read in the view at inb; the next view's
# region is taken when 8 inb2 + k2 == xq (mod 2^32), inb2 = inb + sw.
# From the views (spec_at's ok: k2 >> 3 < N2; no wrap at the next view's
# end; its start and length well below 2^32) and the reader (cnt <= 32,
# the end inside its view): no wrap on either side, so 8 sw + k2 + cnt =
# 8 bp, the key's byte ck_b = sw + (k2 >> 3) (HQ: ck_q + cnt = 8 bp, ck_b
# >= sw, ck_b - sw < N2), and the rest of lrg's facts (hq, h32, hX).
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/divmod.bend as DM
import ../../chk.bend as CK
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/hblock.bend as Hb
import ../../../gzip-frame/proof/gzw2.bend as Gw
import ../../proof/chk.bend as Pch
import ./lkey.bend as Lky
import ./lmt1.bend as Lm1
import ./lgr.bend as Lg1
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb

# Numbers
# -------

# 8 a <= 8 (a + c)
def E8L(+a: Nat, +c: Nat) -> {Nat.is_lt(Rd.e8(a), 1n+Rd.e8(Nat.add(a, c))) == True{} : Bool}:
  Nt.le.rwb(Rd.e8(a), Nat.add(Rd.e8(a), Rd.e8(c)), Rd.e8(Nat.add(a, c)), Equal.sym(Nat, Rd.e8(Nat.add(a, c)), Nat.add(Rd.e8(a), Rd.e8(c)), Lky.E8A(a, c)), Nt.le.addr(Rd.e8(a), Rd.e8(c)))

# a <= b gives 8 a <= 8 b
def E8M(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Rd.e8(a), 1n+Rd.e8(b)) == True{} : Bool}:
  Nt.le.rwb(Rd.e8(a), Rd.e8(Nat.add(a, Nat.sub(b, a))), Rd.e8(b), Equal.cong(Nat, Nat, v => Rd.e8(v), Nat.add(a, Nat.sub(b, a)), b, DM.add_sub(a, b, h)), E8L(a, Nat.sub(b, a)))

# x < N gives 8 x + 8 <= 8 N
def E8S(+x: Nat, +N: Nat, +h: {Nat.is_lt(x, N) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Rd.e8(x), 8n), 1n+Rd.e8(N)) == True{} : Bool}:
  Nt.le.rw(Nat.add(Rd.e8(x), 8n), Rd.e8(1n+x), Rd.e8(N), Equal.trans(Nat, Nat.add(Rd.e8(x), 8n), Nat.add(8n, Rd.e8(x)), Rd.e8(1n+x), Nt.add.comm(Rd.e8(x), 8n), {==}),
    E8M(1n+x, N, Nt.lt.nsucc(x, N, h)))

# a word's value below 8 N when its quotient by 8 is below N
def K8(+k: U32, +N: Nat, +h: {Nat.is_lt(U32.to_nat(U32.shrn(k, 3n)), N) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(k), Rd.e8(N)) == True{} : Bool}:
  +a = U32.to_nat(U32.and(k, 7))
  +B = Rd.e8(U32.to_nat(U32.shrn(k, 3n)))
  +l1 = Nt.lt.rw(U32.to_nat(k), Nat.add(a, B), Nat.add(8n, B), Lky.DEC8(k), Nt.lt.add2(a, 8n, B, B, Lky.DEC8L(k), Nt.le.refl(B)))
  Nt.lt.le(Nat.add(8n, B), U32.to_nat(k), Rd.e8(N), l1, Nt.le.rw(Nat.add(8n, B), Nat.add(B, 8n), Rd.e8(N), Nt.add.comm(8n, B), E8S(U32.to_nat(U32.shrn(k, 3n)), N, h)))

# a word difference and its borrow
def USV(+a: U32, +b: U32) -> {Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)) == Nat.add(U32.to_nat(a), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))))) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      Arr.V.Sub.val(32n, x, y)

# x < y + 1 + c gives not (y + c < x) ... the wrap side's contradiction:
# L + C = A + U with L + 32 < U and C < 33 is impossible
def WRAP(-T: Type, +L: Nat, +Cn: Nat, +A: Nat, +U: Nat, +e: {Nat.add(L, Cn) == Nat.add(A, U) : Nat}, +hC: {Nat.is_lt(Cn, 33n) == True{} : Bool}, +hL: {Nat.is_lt(Nat.add(L, 32n), U) == True{} : Bool}) -> T:
  +h1 = Nt.add.le.r(L, Cn, 32n, hC)
  +h2 = Nt.ltB(Nat.add(L, Cn), Nat.add(L, 32n), U, h1, hL)
  +h4 = Nt.lt.le(U, Nat.add(L, Cn), Nat.add(A, U), h2, Nt.le.addl(A, U))
  +h5 = Nt.lt.sub2(Nat.add(L, Cn), Nat.add(L, Cn), Nat.add(A, U), e, h4)
  Nt.clash.ft(T, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(L, Cn), Nat.add(L, Cn)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(L, Cn), Nat.add(L, Cn)), False{}, Nt.le.flip(Nat.add(L, Cn), Nat.add(L, Cn), Nt.le.refl(Nat.add(L, Cn)))), h5))

# the next view's key sum does not carry
def LHS.s(+inb2: U32, +k2: U32, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hK: {Nat.is_lt(U32.to_nat(k2), Rd.e8(N2)) == True{} : Bool},
    +hV2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +w: Bool, +ew: {Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), Arr.C4.Nat.up(32n, Arr.C4.Bit(w))) == Nat.add(U32.to_nat((inb2 << 3n : U32)), U32.to_nat(k2)) : Nat})
    -> {U32.to_nat(((inb2 << 3n) + k2 : U32)) == Nat.add(Rd.e8(U32.to_nat(inb2)), U32.to_nat(k2)) : Nat}:
  +I2 = U32.to_nat(inb2)
  +K2 = U32.to_nat(k2)
  +U = Arr.C4.Nat.up(e32, 1n)
  +hI = Nt.le.lt(Rd.e8(I2), Rd.e8(Nat.add(I2, N2)), U, E8L(I2, N2), hV2)
  +i2 = Lky.SHL3(inb2, I2, {==}, e32, h32e, hI)
  # 8 inb2 + k2 < 8 (inb2 + N2) < U
  +hs = Nt.lt.sub2(Nat.add(Rd.e8(I2), K2), Rd.e8(Nat.add(I2, N2)), Nat.add(Rd.e8(I2), Rd.e8(N2)), Lky.E8A(I2, N2), Nt.lt.addl(Rd.e8(I2), K2, Rd.e8(N2), hK))
  +hu = Nt.ltB(Nat.add(Rd.e8(I2), K2), Rd.e8(Nat.add(I2, N2)), U, Nt.lt.le1(Nat.add(Rd.e8(I2), K2), Rd.e8(Nat.add(I2, N2)), hs), hV2)
  +eU = Equal.cong(Nat, Nat, v => Arr.C4.Nat.up(v, 1n), e32, 32n, h32e)
  +ew2 = Equal.trans(Nat, Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), Arr.C4.Nat.up(32n, Arr.C4.Bit(w))), Nat.add(U32.to_nat((inb2 << 3n : U32)), K2), Nat.add(Rd.e8(I2), K2), ew,
    Equal.cong(Nat, Nat, v => Nat.add(v, K2), U32.to_nat((inb2 << 3n : U32)), Rd.e8(I2), i2))
  Arr.V.Fits(32n, U32.to_nat(((inb2 << 3n) + k2 : U32)), Nat.add(Rd.e8(I2), K2), Arr.C4.Bit(w), ew2, Nt.to32(Nat.add(Rd.e8(I2), K2), U, eU, hu))

def LHS.m(+inb2: U32, +k2: U32, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hK: {Nat.is_lt(U32.to_nat(k2), Rd.e8(N2)) == True{} : Bool},
    +hV2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    s: Sigma<&2, &2, Bool, w => {Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), Arr.C4.Nat.up(32n, Arr.C4.Bit(w))) == Nat.add(U32.to_nat((inb2 << 3n : U32)), U32.to_nat(k2)) : Nat}>)
    -> {U32.to_nat(((inb2 << 3n) + k2 : U32)) == Nat.add(Rd.e8(U32.to_nat(inb2)), U32.to_nat(k2)) : Nat}:
  match s:
    case (w, ew):
      LHS.s(inb2, k2, N2, e32, h32e, hK, hV2, w, ew)

def LHS(+inb2: U32, +k2: U32, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hK: {Nat.is_lt(U32.to_nat(k2), Rd.e8(N2)) == True{} : Bool},
    +hV2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {U32.to_nat(((inb2 << 3n) + k2 : U32)) == Nat.add(Rd.e8(U32.to_nat(inb2)), U32.to_nat(k2)) : Nat}:
  LHS.m(inb2, k2, N2, e32, h32e, hK, hV2, Lky.UADD((inb2 << 3n : U32), k2))

# The hit's facts
# ---------------

type HF<-bp: U32, -cnt: U32, -Sx: Nat, -N2: Nat, -e32: Nat> is Data:
  HF{hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat},
     hge: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Sx) == False{} : Bool},
     hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), Sx), N2) == True{} : Bool},
     h32: {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(bp, cnt)), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}}

# no wrap: 8 sw + k2 + cnt = 8 bp gives the facts
def NW(+bp: U32, +cnt: U32, +sw: U32, +k2: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hs: {U32.to_nat(sw) == Sx : Nat},
    +hV1: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
    +hV3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hB8: {Nat.is_lt(Rd.e8(U32.to_nat(bp)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +eM: {Nat.add(Nat.add(Rd.e8(U32.to_nat(sw)), U32.to_nat(k2)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat})
    -> HF<bp, cnt, Sx, N2, e32>:
  +Bn = U32.to_nat(bp)
  +Cn = U32.to_nat(cnt)
  +Sn = U32.to_nat(sw)
  +K2 = U32.to_nat(k2)
  +S8 = Rd.e8(Sn)
  +M = Nat.add(S8, K2)
  +q = CK.ck_q(bp, cnt)
  +Q = U32.to_nat(q)
  +b = U32.to_nat(CK.ck_b(bp, cnt))
  +j = U32.to_nat(CK.ck_j(bp, cnt))
  +B = U32.to_nat(U32.shrn(k2, 3n))
  +a = U32.to_nat(U32.and(k2, 7))
  +sh = Lky.SHL3(bp, Bn, {==}, e32, h32e, hB8)
  +nl = Nt.le.flip(Cn, Rd.e8(Bn), Nt.le.rwb(Cn, Nat.add(M, Cn), Rd.e8(Bn), eM, Nt.le.addl(M, Cn)))
  +nl2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((bp << 3n : U32)), Cn), Nat.is_lt(Rd.e8(Bn), Cn), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Cn), U32.to_nat((bp << 3n : U32)), Rd.e8(Bn), sh), nl)
  # Q = M
  +eQ = Equal.trans(Nat, Q, Nat.sub(U32.to_nat((bp << 3n : U32)), Cn), M, Arr.BP.U.sub((bp << 3n : U32), cnt, nl2),
    Equal.trans(Nat, Nat.sub(U32.to_nat((bp << 3n : U32)), Cn), Nat.sub(Nat.add(M, Cn), Cn), M,
      Equal.trans(Nat, Nat.sub(U32.to_nat((bp << 3n : U32)), Cn), Nat.sub(Rd.e8(Bn), Cn), Nat.sub(Nat.add(M, Cn), Cn), Equal.cong(Nat, Nat, v => Nat.sub(v, Cn), U32.to_nat((bp << 3n : U32)), Rd.e8(Bn), sh),
        Equal.cong(Nat, Nat, v => Nat.sub(v, Cn), Rd.e8(Bn), Nat.add(M, Cn), Equal.sym(Nat, Nat.add(M, Cn), Rd.e8(Bn), eM))),
      Equal.trans(Nat, Nat.sub(Nat.add(M, Cn), Cn), Nat.sub(Nat.add(Cn, M), Cn), M, Equal.cong(Nat, Nat, v => Nat.sub(v, Cn), Nat.add(M, Cn), Nat.add(Cn, M), Nt.add.comm(M, Cn)), Arr.V.Sub.add(Cn, M))))
  +hQC = Equal.trans(Nat, Nat.add(Q, Cn), Nat.add(M, Cn), Rd.e8(Bn), Equal.cong(Nat, Nat, v => Nat.add(v, Cn), Q, M, eQ), eM)
  # 8 b + j = 8 (sw + B) + a
  +eK = Equal.trans(Nat, Nat.add(Rd.e8(b), j), Q, Nat.add(Rd.e8(Nat.add(Sn, B)), a),
    Equal.trans(Nat, Nat.add(Rd.e8(b), j), Nat.add(j, Rd.e8(b)), Q, Nt.add.comm(Rd.e8(b), j), Equal.sym(Nat, Q, Nat.add(j, Rd.e8(b)), Lky.DEC8(q))),
    Equal.trans(Nat, Q, M, Nat.add(Rd.e8(Nat.add(Sn, B)), a), eQ,
      Equal.trans(Nat, M, Nat.add(S8, Nat.add(a, Rd.e8(B))), Nat.add(Rd.e8(Nat.add(Sn, B)), a), Equal.cong(Nat, Nat, v => Nat.add(S8, v), K2, Nat.add(a, Rd.e8(B)), Lky.DEC8(k2)),
        Equal.trans(Nat, Nat.add(S8, Nat.add(a, Rd.e8(B))), Nat.add(S8, Nat.add(Rd.e8(B), a)), Nat.add(Rd.e8(Nat.add(Sn, B)), a), Equal.cong(Nat, Nat, v => Nat.add(S8, v), Nat.add(a, Rd.e8(B)), Nat.add(Rd.e8(B), a), Nt.add.comm(a, Rd.e8(B))),
          Equal.trans(Nat, Nat.add(S8, Nat.add(Rd.e8(B), a)), Nat.add(Nat.add(S8, Rd.e8(B)), a), Nat.add(Rd.e8(Nat.add(Sn, B)), a), Equal.sym(Nat, Nat.add(Nat.add(S8, Rd.e8(B)), a), Nat.add(S8, Nat.add(Rd.e8(B), a)), Lky.ADDA(S8, Rd.e8(B), a)),
            Equal.cong(Nat, Nat, v => Nat.add(v, a), Nat.add(S8, Rd.e8(B)), Rd.e8(Nat.add(Sn, B)), Equal.sym(Nat, Rd.e8(Nat.add(Sn, B)), Nat.add(S8, Rd.e8(B)), Lky.E8A(Sn, B))))))))
  +eb = Lky.U8(b, Nat.add(Sn, B), j, a, Lky.DEC8L(k2), Lky.DEC8L(q), eK)
  +ebx = Equal.trans(Nat, b, Nat.add(Sn, B), Nat.add(Sx, B), eb, Equal.cong(Nat, Nat, v => Nat.add(v, B), Sn, Sx, hs))
  +hge = Equal.trans(Bool, Nat.is_lt(b, Sx), Nat.is_lt(Nat.add(Sx, B), Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Sx), b, Nat.add(Sx, B), ebx), Nt.le.flip(Sx, Nat.add(Sx, B), Nt.le.addr(Sx, B)))
  +esb = Equal.trans(Nat, Nat.sub(b, Sx), Nat.sub(Nat.add(Sx, B), Sx), B, Equal.cong(Nat, Nat, v => Nat.sub(v, Sx), b, Nat.add(Sx, B), ebx), Arr.V.Sub.add(Sx, B))
  +hb2 = Nt.lt.rw(Nat.sub(b, Sx), B, N2, esb, hV1)
  # b + 1 <= Sx + N2 < U
  +hbs = Nt.lt.rw(b, Nat.add(Sx, B), Nat.add(Sx, N2), ebx, Nt.lt.addl(Sx, B, N2, hV1))
  +E = Rd.e8(Nat.add(Sx, N2))
  +hSN = Nt.ltB(Nat.add(Sx, N2), Nat.add(E, 64n), Arr.C4.Nat.up(e32, 1n), Nt.le.trans(Nat.add(Sx, N2), E, Nat.add(E, 64n), Lky.LE8(Nat.add(Sx, N2)), Nt.le.addr(E, 64n)), hV3)
  +h32 = Nt.lt.rw(Nat.add(b, 1n), 1n+b, Arr.C4.Nat.up(e32, 1n), Nt.add.comm(b, 1n), Nt.lt.st(b, Nat.add(Sx, N2), Arr.C4.Nat.up(e32, 1n), hbs, hSN))
  HF{hQC, hge, hb2, h32}

# a bound below 2^32 as the borrow's word
def UB1(+X: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(X, Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, Arr.C4.Bit(True{}))) == True{} : Bool}:
  +e1 = Equal.cong(Nat, Nat, v => Arr.C4.Nat.up(v, 1n), e32, 32n, h32e)
  +e2 = Equal.cong(Nat, Nat, v => Arr.C4.Nat.up(32n, v), 1n, Arr.C4.Bit(True{}), {==})
  Nt.lt.sub2(X, Arr.C4.Nat.up(32n, Arr.C4.Bit(True{})), Arr.C4.Nat.up(e32, 1n), Equal.sym(Nat, Arr.C4.Nat.up(e32, 1n), Arr.C4.Nat.up(32n, Arr.C4.Bit(True{})), Equal.trans(Nat, Arr.C4.Nat.up(e32, 1n), Arr.C4.Nat.up(32n, 1n), Arr.C4.Nat.up(32n, Arr.C4.Bit(True{})), e1, e2)), h)

# the borrow's two sides: the wrap is impossible, no wrap gives the facts
def HC(c: Bool, +inb: U32, +bp: U32, +cnt: U32, +sw: U32, +k2: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hs: {U32.to_nat(sw) == Sx : Nat},
    +hV1: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
    +hV3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hC: {Nat.is_lt(U32.to_nat(cnt), 33n) == True{} : Bool},
    +hc: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), U32.to_nat(cnt)) == c : Bool},
    +e: {Nat.add(Nat.add(Nat.add(Rd.e8(U32.to_nat(inb)), Rd.e8(U32.to_nat(sw))), U32.to_nat(k2)), U32.to_nat(cnt)) == Nat.add(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(32n, Arr.C4.Bit(c))) : Nat})
    -> HF<bp, cnt, Sx, N2, e32>:
  match c:
    case True{}:
      +Bn = U32.to_nat(bp)
      +In = U32.to_nat(inb)
      +Cn = U32.to_nat(cnt)
      +Sn = U32.to_nat(sw)
      +K2 = U32.to_nat(k2)
      +T = Rd.e8(In)
      +S8 = Rd.e8(Sn)
      +A = Rd.e8(Nat.add(Bn, In))
      +L = Nat.add(Nat.add(T, S8), K2)
      +U = Arr.C4.Nat.up(e32, 1n)
      +E = Rd.e8(Nat.add(Sx, N2))
      +hK = K8(k2, N2, hV1)
      +hTA = E8M(In, Nat.add(Bn, In), Nt.le.flip(In, Nat.add(Bn, In), Nt.le.addl(Bn, In)))
      +hT = Nt.lt.succ(T, 32n, Nt.lt.le2(T, Cn, 32n, Nt.lelt(T, A, Cn, hTA, hc), hC))
      +hSK = Nt.lt.sub2(Nat.add(S8, K2), E, Nat.add(S8, Rd.e8(N2)),
        Equal.trans(Nat, E, Rd.e8(Nat.add(Sn, N2)), Nat.add(S8, Rd.e8(N2)), Equal.cong(Nat, Nat, v => Rd.e8(Nat.add(v, N2)), Sx, Sn, Equal.sym(Nat, Sn, Sx, hs)), Lky.E8A(Sn, N2)),
        Nt.lt.addl(S8, K2, Rd.e8(N2), hK))
      +eL = Equal.trans(Nat, L, Nat.add(T, Nat.add(S8, K2)), Nat.add(Nat.add(S8, K2), T), Lky.ADDA(T, S8, K2), Nt.add.comm(T, Nat.add(S8, K2)))
      +hL1 = Nt.lt.rw(L, Nat.add(Nat.add(S8, K2), T), Nat.add(E, 32n), eL, Nt.lt.add2(Nat.add(S8, K2), E, T, 32n, hSK, hT))
      +hL2 = Nt.lt.sub2(Nat.add(L, 32n), Nat.add(E, 64n), Nat.add(Nat.add(E, 32n), 32n), Equal.sym(Nat, Nat.add(Nat.add(E, 32n), 32n), Nat.add(E, 64n), Lky.ADDA(E, 32n, 32n)),
        Nt.lt.add2(L, Nat.add(E, 32n), 32n, 32n, hL1, Nt.le.refl(32n)))
      +hL3 = Nt.ltB(Nat.add(L, 32n), Nat.add(E, 64n), U, Nt.lt.le1(Nat.add(L, 32n), Nat.add(E, 64n), hL2), hV3)
      WRAP(HF<bp, cnt, Sx, N2, e32>, L, Cn, A, Arr.C4.Nat.up(32n, Arr.C4.Bit(True{})), e, hC, UB1(Nat.add(L, 32n), e32, h32e, hL3))
    case False{}:
      +Bn = U32.to_nat(bp)
      +In = U32.to_nat(inb)
      +Cn = U32.to_nat(cnt)
      +Sn = U32.to_nat(sw)
      +K2 = U32.to_nat(k2)
      +T = Rd.e8(In)
      +S8 = Rd.e8(Sn)
      +A = Rd.e8(Nat.add(Bn, In))
      +L = Nat.add(Nat.add(T, S8), K2)
      +eA = Equal.trans(Nat, Nat.add(L, Cn), Nat.add(A, Arr.C4.Nat.up(32n, Arr.C4.Bit(False{}))), A, e,
        Equal.trans(Nat, Nat.add(A, Arr.C4.Nat.up(32n, Arr.C4.Bit(False{}))), Nat.add(A, 0n), A, Equal.cong(Nat, Nat, v => Nat.add(A, v), Arr.C4.Nat.up(32n, Arr.C4.Bit(False{})), 0n, Arr.V.Up.zero(32n)), Arr.C4.Nat.add_zero(A)))
      +M = Nat.add(S8, K2)
      +e1 = Equal.trans(Nat, Nat.add(T, Nat.add(M, Cn)), Nat.add(L, Cn), Nat.add(T, Rd.e8(Bn)),
        Equal.trans(Nat, Nat.add(T, Nat.add(M, Cn)), Nat.add(Nat.add(T, M), Cn), Nat.add(L, Cn), Equal.sym(Nat, Nat.add(Nat.add(T, M), Cn), Nat.add(T, Nat.add(M, Cn)), Lky.ADDA(T, M, Cn)),
          Equal.cong(Nat, Nat, v => Nat.add(v, Cn), Nat.add(T, M), L, Equal.sym(Nat, L, Nat.add(T, M), Lky.ADDA(T, S8, K2)))),
        Equal.trans(Nat, Nat.add(L, Cn), A, Nat.add(T, Rd.e8(Bn)), eA, Equal.trans(Nat, A, Nat.add(Rd.e8(Bn), T), Nat.add(T, Rd.e8(Bn)), Lky.E8A(Bn, In), Nt.add.comm(Rd.e8(Bn), T))))
      +eM = Arr.V.Cancel(T, Nat.add(M, Cn), Rd.e8(Bn), e1)
      +hB8 = Nt.le.lt(Rd.e8(Bn), A, Arr.C4.Nat.up(e32, 1n), E8L(Bn, In), hX)
      NW(bp, cnt, sw, k2, Sx, N2, e32, h32e, hs, hV1, hV3, hB8, eM)

# Exported: at a hit the end reader's key facts hold, from the views' facts
# V1 (spec_at's ok), V2 (the next view ends below 2^32 bits) and V3 (its
# start and length well below)
def HIT(+inb: U32, +inb2: U32, +sw: U32, +k2: U32, +bp: U32, +cnt: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hs: {U32.to_nat(sw) == Sx : Nat},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((bp + inb) << 3n) - cnt : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV1: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
    +hV2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hC: {Nat.is_lt(U32.to_nat(cnt), 33n) == True{} : Bool})
    -> HF<bp, cnt, Sx, N2, e32>:
  +Bn = U32.to_nat(bp)
  +In = U32.to_nat(inb)
  +Cn = U32.to_nat(cnt)
  +Sn = U32.to_nat(sw)
  +K2 = U32.to_nat(k2)
  +S = Nat.add(Bn, In)
  +X = ((bp + inb) << 3n : U32)
  +hS = Nt.le.lt(S, Rd.e8(S), Arr.C4.Nat.up(e32, 1n), Lky.LE8(S), hX)
  +a1 = Arr.BP.U.add(bp, inb, (%h32e : {Nat.is_lt(S, Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; hS))
  +a2 = Lky.SHL3((bp + inb : U32), S, a1, e32, h32e, hX)
  +lh = LHS(inb2, k2, N2, e32, h32e, K8(k2, N2, hV1), hV2)
  +i2 = Equal.trans(Nat, Rd.e8(U32.to_nat(inb2)), Rd.e8(Nat.add(In, Sn)), Nat.add(Rd.e8(In), Rd.e8(Sn)), Equal.cong(Nat, Nat, v => Rd.e8(v), U32.to_nat(inb2), Nat.add(In, Sn), hI2), Lky.E8A(In, Sn))
  +L = Nat.add(Nat.add(Rd.e8(In), Rd.e8(Sn)), K2)
  +eX = Equal.trans(Nat, U32.to_nat((X - cnt : U32)), U32.to_nat(((inb2 << 3n) + k2 : U32)), L,
    Equal.cong(U32, Nat, v => U32.to_nat(v), (X - cnt : U32), ((inb2 << 3n) + k2 : U32), Equal.sym(U32, ((inb2 << 3n) + k2 : U32), (X - cnt : U32), Nt.ueq(((inb2 << 3n) + k2 : U32), (X - cnt : U32), hk))),
    Equal.trans(Nat, U32.to_nat(((inb2 << 3n) + k2 : U32)), Nat.add(Rd.e8(U32.to_nat(inb2)), K2), L, lh, Equal.cong(Nat, Nat, v => Nat.add(v, K2), Rd.e8(U32.to_nat(inb2)), Nat.add(Rd.e8(In), Rd.e8(Sn)), i2)))
  +ub = USV(X, cnt)
  +e = Equal.trans(Nat, Nat.add(L, Cn), Nat.add(U32.to_nat((X - cnt : U32)), Cn), Nat.add(Rd.e8(S), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(Rd.e8(S), Cn)))),
    Equal.cong(Nat, Nat, v => Nat.add(v, Cn), L, U32.to_nat((X - cnt : U32)), Equal.sym(Nat, U32.to_nat((X - cnt : U32)), L, eX)),
    (%a2 : {Nat.add(U32.to_nat((X - cnt : U32)), Cn) == Nat.add(_, Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(_, Cn)))) : Nat}; ub))
  HC(Nat.is_lt(Rd.e8(S), Cn), inb, bp, cnt, sw, k2, Sx, N2, e32, h32e, hs, hV1, hV3, hX, hC, {==}, e)

# The reader's other facts
# ------------------------

# 8 x < 8 y gives x < y
def E8I.c(c: Bool, +x: Nat, +y: Nat, +hc: {Nat.is_lt(x, y) == c : Bool}, +h: {Nat.is_lt(Rd.e8(x), Rd.e8(y)) == True{} : Bool}) -> {Nat.is_lt(x, y) == True{} : Bool}:
  match c:
    case True{}:
      hc
    case False{}:
      +h2 = Nt.lelt(Rd.e8(y), Rd.e8(x), Rd.e8(y), E8M(y, x, hc), h)
      Nt.clash.ft({Nat.is_lt(x, y) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Rd.e8(y), Rd.e8(y)), True{}, Equal.sym(Bool, Nat.is_lt(Rd.e8(y), Rd.e8(y)), False{}, Nt.le.flip(Rd.e8(y), Rd.e8(y), Nt.le.refl(Rd.e8(y)))), h2))

def E8I(+x: Nat, +y: Nat, +h: {Nat.is_lt(Rd.e8(x), Rd.e8(y)) == True{} : Bool}) -> {Nat.is_lt(x, y) == True{} : Bool}:
  E8I.c(Nat.is_lt(x, y), x, y, {==}, h)

# three halvings of at most 8 leave at most 1
def HK.c(c: Bool, +x: Nat, +hc: {Nat.is_lt(x, 8n) == c : Bool}, +h: {Nat.is_lt(x, 9n) == True{} : Bool}) -> {Nat.is_lt(C2.halfk(3n, x), 2n) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(C2.halfk(3n, x), 2n), Nat.is_lt(0n, 2n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 2n), C2.halfk(3n, x), 0n, Gw.H0(x, hc)), {==})
    case False{}:
      +ex = Nt.antisym(x, 8n, hc, Nt.le.flip(x, 8n, h))
      Equal.trans(Bool, Nat.is_lt(C2.halfk(3n, x), 2n), Nat.is_lt(C2.halfk(3n, 8n), 2n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(C2.halfk(3n, v), 2n), x, 8n, ex), {==})

def HK(+x: Nat, +h: {Nat.is_lt(x, 9n) == True{} : Bool}) -> {Nat.is_lt(C2.halfk(3n, x), 2n) == True{} : Bool}:
  HK.c(Nat.is_lt(x, 8n), x, {==}, h)

# Exported: lrg's hq (the restart snapshot not before the next view) from hge
def HQ(+z: List<&2, U32>, +I: Nat, +N: Nat, +r: Hb.RS, +Sx: Nat,
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool})
    -> {Nat.is_lt(Hb.rP(Lm1.rk(z, I, N, r)), Nat.add(C2.halfk(3n, Hb.rC(Lm1.rk(z, I, N, r))), Sx)) == False{} : Bool}:
  +q = CK.ck_q(Hb.rpos(r), Hb.rcnt(r))
  +b = U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))
  +cj = CK.ck_j(Hb.rpos(r), Hb.rcnt(r))
  +C8 = U32.to_nat((8 - cj : U32))
  +hC9 = Nt.le.rwb(C8, Nat.add(C8, U32.to_nat(cj)), 8n, Pch.CN8(cj, Lky.DEC8L(q)), Nt.le.addr(C8, U32.to_nat(cj)))
  +hs = Nt.add.le(C2.halfk(3n, C8), Sx, 1n, b, HK(C8, hC9), Nt.nlt.le(Sx, b, hge))
  Nt.le.flip(Nat.add(C2.halfk(3n, C8), Sx), 1n+b, hs)

# a region's end reader in its MT: the reader's invariant and P <= N
type RF<-r: Hb.RS, -N: Nat> is Data:
  RF{hi: {Hb.rinv(r) == True{} : Bool}, hP: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool}}

# Exported: those facts from MT
def MRF(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>) -> RF<r, N>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      RF{Ws.INV.R(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, Ws.SH{r, oN, fs, ps, False{}}, hI),
         Ws.INV.P(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os, G, pos, Ws.SH{r, oN, fs, ps, False{}}, hI)}

# Exported: lrg's hX (the end reader's byte, in bits, below 2^32) from the
# view's end below 2^32 bits
def HXB(+r: Hb.RS, +inb: U32, +N: Nat, +e32: Nat,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool},
    +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  +Bn = U32.to_nat(Hb.rpos(r))
  +In = U32.to_nat(inb)
  +hB = Nt.nlt.le(Bn, N, Equal.trans(Bool, Nat.is_lt(N, Bn), Nat.is_lt(N, Hb.rP(r)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(N, v), Bn, Hb.rP(r), Hb.ri.P(r, hi)), hP))
  +h1 = Nt.le.rwb(Nat.add(Bn, In), Nat.add(N, In), Nat.add(In, N), Nt.add.comm(N, In), Nt.add.le.l(Bn, N, In, hB))
  Nt.le.lt(Rd.e8(Nat.add(Bn, In)), Rd.e8(Nat.add(In, N)), Arr.C4.Nat.up(e32, 1n), E8M(Nat.add(Bn, In), Nat.add(In, N), Nt.le.flip(Nat.add(Bn, In), Nat.add(In, N), h1)), hV0)

# Exported: lrg's hbn (the key's byte in the view) when the reader holds bits
def HBN(+r: Hb.RS, +N: Nat,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool},
    +hc1: {Nat.is_lt(0n, U32.to_nat(Hb.rcnt(r))) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat})
    -> {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}:
  +Bn = U32.to_nat(Hb.rpos(r))
  +Cn = U32.to_nat(Hb.rcnt(r))
  +q = CK.ck_q(Hb.rpos(r), Hb.rcnt(r))
  +Q = U32.to_nat(q)
  +b = U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))
  +j = U32.to_nat(CK.ck_j(Hb.rpos(r), Hb.rcnt(r)))
  +h1 = Nt.le.rwb(Rd.e8(b), Nat.add(j, Rd.e8(b)), Q, Equal.sym(Nat, Q, Nat.add(j, Rd.e8(b)), Lky.DEC8(q)), Nt.le.addl(j, Rd.e8(b)))
  +h2 = Nt.lt.rw(Q, Nat.add(Q, 0n), Nat.add(Q, Cn), Equal.sym(Nat, Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Q)), Nt.lt.addl(Q, 0n, Cn, hc1))
  +h3 = Nt.lt.sub2(Q, Rd.e8(Bn), Nat.add(Q, Cn), Equal.sym(Nat, Nat.add(Q, Cn), Rd.e8(Bn), hQC), h2)
  +hbB = E8I(b, Bn, Nt.le.lt(Rd.e8(b), Q, Rd.e8(Bn), h1, h3))
  +hB = Nt.nlt.le(Bn, N, Equal.trans(Bool, Nat.is_lt(N, Bn), Nat.is_lt(N, Hb.rP(r)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(N, v), Bn, Hb.rP(r), Hb.ri.P(r, hi)), hP))
  Nt.lt.le(Bn, b, N, hbB, hB)
