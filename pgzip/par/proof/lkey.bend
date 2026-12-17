# The next region's key in its own view (PAR-PLAN.md 10, item 1): the
# chain stands at xq = 8 (bp + inb) - cnt after a region read in the view
# at inb (lfin's xq); ja_step takes the next region SGot{v, x, k} when k ==
# xq, where k = 8 inb2 + k2 (sx_of) and k2 is the key spec_go read from in
# the view at inb2 = inb + sw. KEYB/KEYJ: then k2 >> 3 is ck_b - sw and
# k2 & 7 is ck_j, the restart snapshot lnx2's MTX moved to the new view
# (SPGK's hkb, hkj). The positions in the input are below 2^32 (no wrap
# in 8 (bp + inb) nor in 8 inb2); k2 itself may be any word.
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/divmod.bend as DM
import ../../chk.bend as CK
import ./lchk.bend as Lck
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wstep.bend as Ws
import ../../../proof-kit/lists.bend as Lk

# Numbers
# -------

def E8A(a: Nat, +b: Nat) -> {Rd.e8(Nat.add(a, b)) == Nat.add(Rd.e8(a), Rd.e8(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.add(8n, x), Rd.e8(Nat.add(p, b)), Nat.add(Rd.e8(p), Rd.e8(b)), E8A(p, b))

def ADDA(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  Arr.C4.Nat.add_assoc(a, b, c)

# x + y + z = y + (x + z)
def ADDL(+x: Nat, +y: Nat, +z: Nat) -> {Nat.add(Nat.add(x, y), z) == Nat.add(y, Nat.add(x, z)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(x, y), z), Nat.add(Nat.add(y, x), z), Nat.add(y, Nat.add(x, z)), Equal.cong(Nat, Nat, v => Nat.add(v, z), Nat.add(x, y), Nat.add(y, x), Nt.add.comm(x, y)), ADDA(y, x, z))

# (Q + C) + E - C = Q + E
def SUBX(+Q: Nat, +C: Nat, +E: Nat) -> {Nat.sub(Nat.add(Nat.add(Q, C), E), C) == Nat.add(Q, E) : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(Nat.add(Q, C), E), C), Nat.sub(Nat.add(C, Nat.add(Q, E)), C), Nat.add(Q, E),
    Equal.cong(Nat, Nat, v => Nat.sub(v, C), Nat.add(Nat.add(Q, C), E), Nat.add(C, Nat.add(Q, E)),
      Equal.trans(Nat, Nat.add(Nat.add(Q, C), E), Nat.add(Nat.add(Q, E), C), Nat.add(C, Nat.add(Q, E)), Arr.V.Swap.up(Q, C, E), Nt.add.comm(Nat.add(Q, E), C))),
    Arr.V.Sub.add(C, Nat.add(Q, E)))

# x <= 8 x
def LE8(+x: Nat) -> {Nat.is_lt(x, 1n+Rd.e8(x)) == True{} : Bool}:
  +d1 = Nat.double(x)
  +d2 = Nat.double(d1)
  %Equal.sym(Nat, Rd.e8(x), Nat.double(d2), Lck.eq8(x)) : {Nat.is_lt(x, 1n+_) == True{} : Bool}
  Nt.le.trans(x, d2, Nat.double(d2), Nt.le.trans(x, d1, d2, Nt.LE2(x), Nt.LE2(d1)), Nt.LE2(d2))

# 8 m + j with j below 8: m and j are the quotient and the remainder
def U8(m: Nat, c: Nat, +j: Nat, +j2: Nat, +hj2: {Nat.is_lt(j2, 8n) == True{} : Bool}, +hj: {Nat.is_lt(j, 8n) == True{} : Bool}, +e: {Nat.add(Rd.e8(m), j) == Nat.add(Rd.e8(c), j2) : Nat}) -> {m == c : Nat}:
  match m, c:
    case 0n, 0n:
      {==}
    case 1n+p, 0n:
      Nt.clash.ft({1n+p == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(8n, Nat.add(Rd.e8(p), j)), 8n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(8n, Nat.add(Rd.e8(p), j)), 8n), False{}, Arr.V.Ge.add(8n, Nat.add(Rd.e8(p), j))),
        Equal.trans(Bool, Nat.is_lt(Nat.add(8n, Nat.add(Rd.e8(p), j)), 8n), Nat.is_lt(j2, 8n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 8n), Nat.add(8n, Nat.add(Rd.e8(p), j)), j2, e), hj2)))
    case 0n, 1n+q:
      Nt.clash.ft({0n == 1n+q : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(8n, Nat.add(Rd.e8(q), j2)), 8n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(8n, Nat.add(Rd.e8(q), j2)), 8n), False{}, Arr.V.Ge.add(8n, Nat.add(Rd.e8(q), j2))),
        Equal.trans(Bool, Nat.is_lt(Nat.add(8n, Nat.add(Rd.e8(q), j2)), 8n), Nat.is_lt(j, 8n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 8n), Nat.add(8n, Nat.add(Rd.e8(q), j2)), j, Equal.sym(Nat, j, Nat.add(8n, Nat.add(Rd.e8(q), j2)), e)), hj)))
    case 1n+p, 1n+q:
      Equal.cong(Nat, Nat, v => 1n+v, p, q, U8(p, q, j, j2, hj2, hj, Arr.V.Cancel(8n, Nat.add(Rd.e8(p), j), Nat.add(Rd.e8(q), j2), e)))

# Words
# -----

# a word is 8 (w >> 3) + (w & 7)
def DEC8.g(+q: U32, s: Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, R => Lck.DQ(q, c, R)>>) -> {U32.to_nat(q) == Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(U32.to_nat(U32.shrn(q, 3n)))) : Nat}:
  match s:
    case (+c, +r):
      match r:
        case (+R, +t):
          match t:
            case (+hR, +t1):
              match t1:
                case (+h3, +t2):
                  match t2:
                    case (+h31, +t3):
                      match t3:
                        case (+hq, +t4):
                          Equal.trans(Nat, U32.to_nat(q), Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(Nat.add(c, Ob.dd(R)))), Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(U32.to_nat(U32.shrn(q, 3n)))), hq,
                            Equal.cong(Nat, Nat, v => Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(v)), Nat.add(c, Ob.dd(R)), U32.to_nat(U32.shrn(q, 3n)), Equal.sym(Nat, U32.to_nat(U32.shrn(q, 3n)), Nat.add(c, Ob.dd(R)), h3)))

def DEC8L.g(+q: U32, s: Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, R => Lck.DQ(q, c, R)>>) -> {Nat.is_lt(U32.to_nat(U32.and(q, 7)), 8n) == True{} : Bool}:
  match s:
    case (+c, +r):
      match r:
        case (+R, +t):
          match t:
            case (+hR, +t1):
              match t1:
                case (+h3, +t2):
                  match t2:
                    case (+h31, +t3):
                      match t3:
                        case (+hq, +t4):
                          match t4:
                            case (+b31, +b7):
                              b7

def DEC8(+q: U32) -> {U32.to_nat(q) == Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(U32.to_nat(U32.shrn(q, 3n)))) : Nat}:
  DEC8.g(q, Lck.D5(q))

def DEC8L(+q: U32) -> {Nat.is_lt(U32.to_nat(U32.and(q, 7)), 8n) == True{} : Bool}:
  DEC8L.g(q, Lck.D5(q))

# a shift with room for it doubles
def SHL1.w(+x: Word(32n), +X: Nat, +ha: {Word.to_nat(32n, x) == X : Nat}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(Nat.double(X), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Word.to_nat(32n, Word.shl(32n, x)) == Nat.double(X) : Nat}:
  +s = Word.to_nat(32n, Word.shl(32n, x))
  +u = Arr.C4.Nat.up(32n, Arr.C4.Bit(Arr.V.Top(32n, x)))
  Arr.V.Fits(32n, s, Nat.double(X), Arr.C4.Bit(Arr.V.Top(32n, x)),
    Equal.trans(Nat, Nat.add(s, u), Nat.double(Word.to_nat(32n, x)), Nat.double(X), Arr.V.Shl.val(32n, x), Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(32n, x), X, ha)), (%h32e : {Nat.is_lt(Nat.double(X), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; h))

def SHL1(+a: U32, +X: Nat, +ha: {U32.to_nat(a) == X : Nat}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(Nat.double(X), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.shl(a)) == Nat.double(X) : Nat}:
  match a:
    case U32{+x}:
      SHL1.w(x, X, ha, e32, h32e, h)

# Exported: a shift by 3 with room for it is 8 times
def SHL3(+a: U32, +X: Nat, +ha: {U32.to_nat(a) == X : Nat}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(Rd.e8(X), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.shln(a, 3n)) == Rd.e8(X) : Nat}:
  +U = Arr.C4.Nat.up(e32, 1n)
  +d1 = Nat.double(X)
  +d2 = Nat.double(d1)
  +h3 = Nt.lt.rw(Nat.double(d2), Rd.e8(X), U, Equal.sym(Nat, Rd.e8(X), Nat.double(d2), Lck.eq8(X)), h)
  +h2 = Nt.le.lt(d2, Nat.double(d2), U, Nt.LE2(d2), h3)
  +h1 = Nt.le.lt(d1, d2, U, Nt.LE2(d1), h2)
  +s1 = SHL1(a, X, ha, e32, h32e, h1)
  +s2 = SHL1(U32.shl(a), d1, s1, e32, h32e, h2)
  +s3 = SHL1(U32.shl(U32.shl(a)), d2, s2, e32, h32e, h3)
  Equal.trans(Nat, U32.to_nat(U32.shln(a, 3n)), Nat.double(d2), Rd.e8(X), s3, Equal.sym(Nat, Rd.e8(X), Nat.double(d2), Lck.eq8(X)))

# a word sum and its carry
def UADD.w(+x: Word(32n), +y: Word(32n)) -> Sigma<&2, &2, Bool, k => {Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})) : Nat}>:
  +k = Arr.C4.Word.carry(32n, x, y, False{})
  (k, Equal.trans(Nat, Nat.add(U32.to_nat(U32{Word.add(32n, x, y)}), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))), Nat.add(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})), 0n), Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})),
    Arr.C4.Word.adc.val(32n, x, y, False{}),
    Arr.C4.Nat.add_zero(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})))))

def UADD(+a: U32, +b: U32) -> Sigma<&2, &2, Bool, k => {Nat.add(U32.to_nat(U32.add(a, b)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}>:
  match a b:
    case U32{+x} U32{+y}:
      UADD.w(x, y)

# The key
# -------

# the chain's key as a number: 8 inb + ck_q
def KQ(+inb: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat})
    -> {U32.to_nat((((bp + inb) << 3n) - cnt : U32)) == Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), Rd.e8(U32.to_nat(inb))) : Nat}:
  +Bn = U32.to_nat(bp)
  +In = U32.to_nat(inb)
  +Cn = U32.to_nat(cnt)
  +Q = U32.to_nat(CK.ck_q(bp, cnt))
  +S = Nat.add(Bn, In)
  +hS = Nt.le.lt(S, Rd.e8(S), Arr.C4.Nat.up(e32, 1n), LE8(S), hX)
  +a1 = Arr.BP.U.add(bp, inb, (%h32e : {Nat.is_lt(S, Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; hS))
  +a2 = SHL3((bp + inb : U32), S, a1, e32, h32e, hX)
  # 8 (bp + inb) = (Q + C) + 8 inb
  +e1 = Equal.trans(Nat, Rd.e8(S), Nat.add(Rd.e8(Bn), Rd.e8(In)), Nat.add(Nat.add(Q, Cn), Rd.e8(In)), E8A(Bn, In),
    Equal.cong(Nat, Nat, v => Nat.add(v, Rd.e8(In)), Rd.e8(Bn), Nat.add(Q, Cn), Equal.sym(Nat, Nat.add(Q, Cn), Rd.e8(Bn), hQC)))
  +a3 = Equal.trans(Nat, U32.to_nat((((bp + inb) << 3n) : U32)), Rd.e8(S), Nat.add(Nat.add(Q, Cn), Rd.e8(In)), a2, e1)
  # C <= (Q + C) + 8 inb
  +hge = Nt.le.flip(Cn, U32.to_nat((((bp + inb) << 3n) : U32)), Nt.le.rwr(U32.to_nat((((bp + inb) << 3n) : U32)), Nat.add(Nat.add(Q, Cn), Rd.e8(In)), Cn, a3,
    Nt.le.trans(Cn, Nat.add(Q, Cn), Nat.add(Nat.add(Q, Cn), Rd.e8(In)), Nt.le.addl(Q, Cn), Nt.le.addr(Nat.add(Q, Cn), Rd.e8(In)))))
  Equal.trans(Nat, U32.to_nat((((bp + inb) << 3n) - cnt : U32)), Nat.sub(U32.to_nat((((bp + inb) << 3n) : U32)), Cn), Nat.add(Q, Rd.e8(In)),
    Arr.BP.U.sub((((bp + inb) << 3n) : U32), cnt, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat((((bp + inb) << 3n) : U32)), Cn), Nat.sub(Nat.add(Nat.add(Q, Cn), Rd.e8(In)), Cn), Nat.add(Q, Rd.e8(In)),
      Equal.cong(Nat, Nat, v => Nat.sub(v, Cn), U32.to_nat((((bp + inb) << 3n) : U32)), Nat.add(Nat.add(Q, Cn), Rd.e8(In)), a3),
      SUBX(Q, Cn, Rd.e8(In))))

# the next view's key word as a number: ck_j + 8 (ck_b - sw), with the
# carry of the sum k = 8 inb2 + k2 ruled out
def KN.c(w: Bool, +k2: U32, +R: Nat, +e: {Nat.add(R, Arr.C4.Nat.up(32n, Arr.C4.Bit(w))) == U32.to_nat(k2) : Nat}) -> {R == U32.to_nat(k2) : Nat}:
  Arr.V.Fits(32n, R, U32.to_nat(k2), Arr.C4.Bit(w), e, Nt.u.val(k2))

def KN.s(+inb: U32, +inb2: U32, +sw: U32, +k2: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hk: {((inb2 << 3n) + k2 : U32) == (((bp + inb) << 3n) - cnt : U32) : U32},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)) == False{} : Bool},
    +w: Bool, +ew: {Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), Arr.C4.Nat.up(32n, Arr.C4.Bit(w))) == Nat.add(U32.to_nat((inb2 << 3n : U32)), U32.to_nat(k2)) : Nat})
    -> {Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)))) == U32.to_nat(k2) : Nat}:
  +In = U32.to_nat(inb)
  +Sn = U32.to_nat(sw)
  +K2 = U32.to_nat(k2)
  +q = CK.ck_q(bp, cnt)
  +Q = U32.to_nat(q)
  +b = U32.to_nat(CK.ck_b(bp, cnt))
  +j = U32.to_nat(CK.ck_j(bp, cnt))
  +D = Nat.sub(b, Sn)
  +T = Rd.e8(In)
  +S8 = Rd.e8(Sn)
  +D8 = Rd.e8(D)
  +uw = Arr.C4.Nat.up(32n, Arr.C4.Bit(w))
  # 8 inb2 = T + S8
  +i2 = Equal.trans(Nat, U32.to_nat((inb2 << 3n : U32)), Rd.e8(Nat.add(In, Sn)), Nat.add(T, S8), SHL3(inb2, Nat.add(In, Sn), hI2, e32, h32e, (%hI2 : {Nat.is_lt(Rd.e8(_), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; hX2)), E8A(In, Sn))
  # the sum is the chain's key: Q + T
  +ks = Equal.trans(Nat, U32.to_nat(((inb2 << 3n) + k2 : U32)), U32.to_nat((((bp + inb) << 3n) - cnt : U32)), Nat.add(Q, T), Equal.cong(U32, Nat, v => U32.to_nat(v), ((inb2 << 3n) + k2 : U32), (((bp + inb) << 3n) - cnt : U32), hk), KQ(inb, bp, cnt, e32, h32e, hX, hQC))
  # (Q + T) + uw = (T + S8) + K2
  +e0 = Equal.trans(Nat, Nat.add(Nat.add(Q, T), uw), Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), uw), Nat.add(Nat.add(T, S8), K2),
    Equal.cong(Nat, Nat, v => Nat.add(v, uw), Nat.add(Q, T), U32.to_nat(((inb2 << 3n) + k2 : U32)), Equal.sym(Nat, U32.to_nat(((inb2 << 3n) + k2 : U32)), Nat.add(Q, T), ks)),
    Equal.trans(Nat, Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), uw), Nat.add(U32.to_nat((inb2 << 3n : U32)), K2), Nat.add(Nat.add(T, S8), K2), ew,
      Equal.cong(Nat, Nat, v => Nat.add(v, K2), U32.to_nat((inb2 << 3n : U32)), Nat.add(T, S8), i2)))
  # cancel T: Q + uw = S8 + K2
  +e1 = Arr.V.Cancel(T, Nat.add(Q, uw), Nat.add(S8, K2),
    Equal.trans(Nat, Nat.add(T, Nat.add(Q, uw)), Nat.add(Nat.add(Q, T), uw), Nat.add(T, Nat.add(S8, K2)), Equal.sym(Nat, Nat.add(Nat.add(Q, T), uw), Nat.add(T, Nat.add(Q, uw)), ADDL(Q, T, uw)),
      Equal.trans(Nat, Nat.add(Nat.add(Q, T), uw), Nat.add(Nat.add(T, S8), K2), Nat.add(T, Nat.add(S8, K2)), e0, ADDA(T, S8, K2))))
  # Q = j + (S8 + D8)
  +qd = Equal.trans(Nat, Q, Nat.add(j, Rd.e8(b)), Nat.add(j, Nat.add(S8, D8)), DEC8(q),
    Equal.cong(Nat, Nat, v => Nat.add(j, v), Rd.e8(b), Nat.add(S8, D8), Equal.trans(Nat, Rd.e8(b), Rd.e8(Nat.add(Sn, D)), Nat.add(S8, D8),
      Equal.cong(Nat, Nat, v => Rd.e8(v), b, Nat.add(Sn, D), Equal.sym(Nat, Nat.add(Sn, D), b, DM.add_sub(Sn, b, hge))), E8A(Sn, D))))
  # S8 + ((j + D8) + uw) = S8 + K2
  +e2 = Equal.trans(Nat, Nat.add(S8, Nat.add(Nat.add(j, D8), uw)), Nat.add(Q, uw), Nat.add(S8, K2),
    Equal.trans(Nat, Nat.add(S8, Nat.add(Nat.add(j, D8), uw)), Nat.add(Nat.add(S8, Nat.add(j, D8)), uw), Nat.add(Q, uw), Equal.sym(Nat, Nat.add(Nat.add(S8, Nat.add(j, D8)), uw), Nat.add(S8, Nat.add(Nat.add(j, D8), uw)), ADDA(S8, Nat.add(j, D8), uw)),
      Equal.cong(Nat, Nat, v => Nat.add(v, uw), Nat.add(S8, Nat.add(j, D8)), Q,
        Equal.trans(Nat, Nat.add(S8, Nat.add(j, D8)), Nat.add(Nat.add(j, S8), D8), Q, Equal.sym(Nat, Nat.add(Nat.add(j, S8), D8), Nat.add(S8, Nat.add(j, D8)), ADDL(j, S8, D8)),
          Equal.trans(Nat, Nat.add(Nat.add(j, S8), D8), Nat.add(j, Nat.add(S8, D8)), Q, ADDA(j, S8, D8), Equal.sym(Nat, Q, Nat.add(j, Nat.add(S8, D8)), qd))))),
    e1)
  KN.c(w, k2, Nat.add(j, D8), Arr.V.Cancel(S8, Nat.add(Nat.add(j, D8), uw), K2, e2))

def KN.m(+inb: U32, +inb2: U32, +sw: U32, +k2: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hk: {((inb2 << 3n) + k2 : U32) == (((bp + inb) << 3n) - cnt : U32) : U32},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)) == False{} : Bool},
    s: Sigma<&2, &2, Bool, w => {Nat.add(U32.to_nat(((inb2 << 3n) + k2 : U32)), Arr.C4.Nat.up(32n, Arr.C4.Bit(w))) == Nat.add(U32.to_nat((inb2 << 3n : U32)), U32.to_nat(k2)) : Nat}>)
    -> {Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)))) == U32.to_nat(k2) : Nat}:
  match s:
    case (w, ew):
      KN.s(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hge, w, ew)

def KN(+inb: U32, +inb2: U32, +sw: U32, +k2: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((bp + inb) << 3n) - cnt : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)) == False{} : Bool})
    -> {Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)))) == U32.to_nat(k2) : Nat}:
  KN.m(inb, inb2, sw, k2, bp, cnt, e32, h32e, Nt.ueq(((inb2 << 3n) + k2 : U32), (((bp + inb) << 3n) - cnt : U32), hk), hI2, hX, hX2, hQC, hge, UADD((inb2 << 3n : U32), k2))

# k2's quotient and remainder by 8 are ck_b - sw and ck_j
def KD(+bp: U32, +cnt: U32, +sw: U32, +k2: U32, +e: {Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)))) == U32.to_nat(k2) : Nat})
    -> {Nat.add(Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw))), U32.to_nat(CK.ck_j(bp, cnt))) == Nat.add(Rd.e8(U32.to_nat(U32.shrn(k2, 3n))), U32.to_nat(U32.and(k2, 7))) : Nat}:
  +j = U32.to_nat(CK.ck_j(bp, cnt))
  +D8 = Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)))
  +a7 = U32.to_nat(U32.and(k2, 7))
  +B8 = Rd.e8(U32.to_nat(U32.shrn(k2, 3n)))
  Equal.trans(Nat, Nat.add(D8, j), Nat.add(j, D8), Nat.add(B8, a7), Nt.add.comm(D8, j),
    Equal.trans(Nat, Nat.add(j, D8), U32.to_nat(k2), Nat.add(B8, a7), e,
      Equal.trans(Nat, U32.to_nat(k2), Nat.add(a7, B8), Nat.add(B8, a7), DEC8(k2), Nt.add.comm(a7, B8))))

def KB.n(+bp: U32, +cnt: U32, +sw: U32, +k2: U32, +e: {Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)))) == U32.to_nat(k2) : Nat})
    -> {Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)) == U32.to_nat(U32.shrn(k2, 3n)) : Nat}:
  U8(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)), U32.to_nat(U32.shrn(k2, 3n)), U32.to_nat(CK.ck_j(bp, cnt)), U32.to_nat(U32.and(k2, 7)), DEC8L(k2), DEC8L(CK.ck_q(bp, cnt)), KD(bp, cnt, sw, k2, e))

# Exported: the next view's key, its byte
def KEYB(+inb: U32, +inb2: U32, +sw: U32, +k2: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((bp + inb) << 3n) - cnt : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)) == False{} : Bool})
    -> {U32.shrn(k2, 3n) == (CK.ck_b(bp, cnt) - sw : U32) : U32}:
  +b = CK.ck_b(bp, cnt)
  Nt.uinj(U32.shrn(k2, 3n), (b - sw : U32), Equal.trans(Nat, U32.to_nat(U32.shrn(k2, 3n)), Nat.sub(U32.to_nat(b), U32.to_nat(sw)), U32.to_nat((b - sw : U32)),
    Equal.sym(Nat, Nat.sub(U32.to_nat(b), U32.to_nat(sw)), U32.to_nat(U32.shrn(k2, 3n)), KB.n(bp, cnt, sw, k2, KN(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hge))),
    Equal.sym(Nat, U32.to_nat((b - sw : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(sw)), Arr.BP.U.sub(b, sw, hge))))

# Exported: the next view's key, its bit
def KEYJ(+inb: U32, +inb2: U32, +sw: U32, +k2: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((bp + inb) << 3n) - cnt : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw)) == False{} : Bool})
    -> {U32.and(k2, 7) == CK.ck_j(bp, cnt) : U32}:
  +e = KN(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hge)
  +D = Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat(sw))
  +hm = KB.n(bp, cnt, sw, k2, e)
  +kd = KD(bp, cnt, sw, k2, e)
  Nt.uinj(U32.and(k2, 7), CK.ck_j(bp, cnt), Equal.sym(Nat, U32.to_nat(CK.ck_j(bp, cnt)), U32.to_nat(U32.and(k2, 7)),
    Arr.V.Cancel(Rd.e8(D), U32.to_nat(CK.ck_j(bp, cnt)), U32.to_nat(U32.and(k2, 7)),
      Equal.trans(Nat, Nat.add(Rd.e8(D), U32.to_nat(CK.ck_j(bp, cnt))), Nat.add(Rd.e8(U32.to_nat(U32.shrn(k2, 3n))), U32.to_nat(U32.and(k2, 7))), Nat.add(Rd.e8(D), U32.to_nat(U32.and(k2, 7))), kd,
        Equal.cong(Nat, Nat, v => Nat.add(Rd.e8(v), U32.to_nat(U32.and(k2, 7))), U32.to_nat(U32.shrn(k2, 3n)), D, Equal.sym(Nat, D, U32.to_nat(U32.shrn(k2, 3n)), hm))))))

# Exported: the end reader's key does not wrap (lchk's QV from the INV)
def QCM.i(+z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool},
    +hI: Ws.INV(0, 8n, z, I, N, False{}, T, Q, F, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}))
    -> {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat}:
  +hi = Ws.INV.R(0, 8n, z, I, N, False{}, T, Q, F, os, G, pos, Ws.SH{r, oN, fs, ps, False{}}, hI)
  +hP = Ws.INV.P(0, 8n, z, I, N, False{}, T, Q, F, os, G, pos, Ws.SH{r, oN, fs, ps, False{}}, hI)
  +q = CK.ck_q(Hb.rpos(r), Hb.rcnt(r))
  +j = U32.to_nat(U32.and(q, 7))
  +b = U32.to_nat(U32.shrn(q, 3n))
  +jb = Nat.add(j, Rd.e8(b))
  +hPr = Hb.ri.P(r, hi)
  +hCr = Hb.ri.C(r, hi)
  +hPB = Nt.le.lt(Hb.rP(r), N, Lk.Bd(d), Nt.nlt.le(Hb.rP(r), N, hP), hNd)
  +hB = Arr.BP.lt.trans(b, N, Lk.Bd(d), hbn, hNd)
  +qv = Lck.QV(Hb.rpos(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), hPr, hCr, Hb.ri.c33(r, hi), d, h6, hPB, j, b, DEC8L(q), hB, DEC8(q))
  Equal.trans(Nat, Nat.add(U32.to_nat(q), U32.to_nat(Hb.rcnt(r))), Nat.add(jb, Hb.rC(r)), Rd.e8(U32.to_nat(Hb.rpos(r))),
    Equal.trans(Nat, Nat.add(U32.to_nat(q), U32.to_nat(Hb.rcnt(r))), Nat.add(jb, U32.to_nat(Hb.rcnt(r))), Nat.add(jb, Hb.rC(r)),
      Equal.cong(Nat, Nat, v => Nat.add(v, U32.to_nat(Hb.rcnt(r))), U32.to_nat(q), jb, DEC8(q)),
      Equal.cong(Nat, Nat, v => Nat.add(jb, v), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), hCr)),
    Equal.trans(Nat, Nat.add(jb, Hb.rC(r)), Rd.e8(Hb.rP(r)), Rd.e8(U32.to_nat(Hb.rpos(r))), qv,
      Equal.cong(Nat, Nat, v => Rd.e8(v), Hb.rP(r), U32.to_nat(Hb.rpos(r)), Equal.sym(Nat, U32.to_nat(Hb.rpos(r)), Hb.rP(r), hPr))))

