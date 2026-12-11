# head_spec, part 7: ustar's split. A slash index as a U32 (none:
# 2^32 - 1) against SPEC's Maybe (m2u); slash_from is SPEC's (SF), below
# the start plus the length (SFB); Hd.sub is SPEC's sub (SUBL); the split
# at a slash (SPA), after a slash at 0 (SPP), and the whole split (SPLIT)
# for a path below 2^32 - 1 bytes. U is 2^32, never evaluated (eU).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./bs5.bend as B5

def m2u(m: Maybe<&2, Nat>) -> U32:
  match m:
    case None{}:
      4294967295
    case Some{j}:
      U32.from_nat(j)

# every index found is below B
def mlt(m: Maybe<&2, Nat>, +B: Nat) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{j}:
      Nat.is_lt(j, B)

def spm(sp: Hd.Sp) -> U.Split:
  match sp:
    case Hd.Sp{f, p, n}:
      U.Split{f, BL.str_bytes(p), BL.str_bytes(n)}

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# U32 compares as Nat compares
# ----------------------------

def NLE(a: Nat, b: Nat) -> {Nat.is_le(a, b) == Bool.not(Nat.is_lt(b, a)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      NLE(x, y)

def NLT1(a: Nat, b: Nat) -> {Nat.is_le(a, b) == Nat.is_lt(a, 1n+b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Nt.lt0(x))
    case 1n+x 1n+y:
      NLT1(x, y)

def ULE(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {U32.is_le(a, b) == Nat.is_le(A, B) : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Nat.is_le(A, B), Arr.BP.U.le(a, b),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(Nat.is_lt(B, A)), Nat.is_le(A, B),
      Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(Nat.is_lt(B, U32.to_nat(a))), Bool.not(Nat.is_lt(B, A)),
        Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(z, U32.to_nat(a))), U32.to_nat(b), B, hb),
        Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(B, z)), U32.to_nat(a), A, ha)),
      Equal.sym(Bool, Nat.is_le(A, B), Bool.not(Nat.is_lt(B, A)), NLE(A, B))))

def UEQ(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {U32.is_eq(a, b) == Nat.is_eq(A, B) : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), Nat.is_eq(A, B),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), Nat.is_eq(A, U32.to_nat(b)), Nat.is_eq(A, B),
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(b)), U32.to_nat(a), A, ha),
      Equal.cong(Nat, Bool, z => Nat.is_eq(A, z), U32.to_nat(b), B, hb)))

def ULT(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {U32.is_lt(a, b) == Nat.is_lt(A, B) : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nat.is_lt(A, B), Arr.AR.u32.lt(a, b),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nat.is_lt(A, U32.to_nat(b)), Nat.is_lt(A, B),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(b)), U32.to_nat(a), A, ha),
      Equal.cong(Nat, Bool, z => Nat.is_lt(A, z), U32.to_nat(b), B, hb)))

# x + 1 below 2^32
def SUC(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == X : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+X, U) == True{} : Bool}) -> {U32.to_nat((x + 1 : U32)) == 1n+X : Nat}:
  Nt.succ.gen(x, X, hx, Equal.trans(Bool, Nat.is_lt(1n+X, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+X, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+X, z), Arr.C4.Nat.up(32n, 1n), U, eU), h))

# from_nat back, below 2^32
def TFN(+j: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(j, U) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(j)) == j : Nat}:
  Wx.TNFN(j, U, Equal.trans(Nat, U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), U, Nx.upE(32n, 1n), eU), h)

# p with p + 1 below 2^32 is not 2^32 - 1
def NEQMc(b: Bool, +p: U32, +j: Nat, +hp: {U32.to_nat(p) == j : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h1: {Nat.is_lt(1n+j, U) == True{} : Bool}, +eb: {U32.is_eq(p, 4294967295) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +e = Nt.ueq(p, 4294967295, eb)
      +s = SUC(p, j, hp, U, eU, h1)
      +z = Equal.trans(Nat, U32.to_nat((4294967295 + 1 : U32)), U32.to_nat((p + 1 : U32)), 1n+j, Equal.cong(U32, Nat, w => U32.to_nat((w + 1 : U32)), 4294967295, p, Equal.sym(U32, p, 4294967295, e)), s)
      +zz = Equal.trans(Nat, 0n, U32.to_nat((4294967295 + 1 : U32)), 1n+j, {==}, z)
      Equal.cong(Nat, Bool, w => Nat.is_eq(w, 0n), 0n, 1n+j, zz)

def NEQM(+p: U32, +j: Nat, +hp: {U32.to_nat(p) == j : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h1: {Nat.is_lt(1n+j, U) == True{} : Bool}) -> {U32.is_eq(p, 4294967295) == False{} : Bool}:
  NEQMc(U32.is_eq(p, 4294967295), p, j, hp, U, eU, h1, {==})

# slash_from
# ----------

def SFTr(+i: U32, +I: Nat, +hi: {U32.to_nat(i) == 1n+I : Nat}) -> {(i - 1 : U32) == U32.from_nat(Nat.sub(I, 0n)) : U32}:
  +e1 = Lk.dec.ok(i, I, hi)
  Equal.trans(U32, (i - 1 : U32), U32.from_nat(U32.to_nat((i - 1 : U32))), U32.from_nat(Nat.sub(I, 0n)), Equal.sym(U32, U32.from_nat(U32.to_nat((i - 1 : U32))), (i - 1 : U32), Nt.fn.tn((i - 1 : U32))),
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat((i - 1 : U32)), Nat.sub(I, 0n), Equal.trans(Nat, U32.to_nat((i - 1 : U32)), I, Nat.sub(I, 0n), e1, Equal.sym(Nat, Nat.sub(I, 0n), I, Lk.sub0(I)))))

def SF(s: String, hit: Bool, +I: Nat, +i: U32, +hi: {U32.to_nat(i) == I : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hh: {Bool.and(Nat.is_eq(I, 0n), hit) == False{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(LEN(BL.str_bytes(s)), I), U) == True{} : Bool}) -> {Hd.slash_from(s, i, k, hit) == m2u(U.slash_from(BL.str_bytes(s), I, K, hit)) : U32}:
  match s hit:
    case SNil{} True{}:
      match I:
        case 0n:
          Arr.C1.Bool.clash.tf({Hd.slash_from(SNil{}, i, k, True{}) == m2u(U.slash_from([], 0n, K, True{})) : U32}, hh)
        case 1n+(+q):
          SFTr(i, q, hi)
    case SNil{} False{}:
      {==}
    case SCon{Chr{+c}, +t} True{}:
      match I:
        case 0n:
          Arr.C1.Bool.clash.tf({Hd.slash_from(SCon{Chr{c}, t}, i, k, True{}) == m2u(U.slash_from(c <> BL.str_bytes(t), 0n, K, True{})) : U32}, hh)
        case 1n+(+q):
          SFTr(i, q, hi)
    case SCon{Chr{+c}, +t} False{}:
      +l = LEN(BL.str_bytes(t))
      +hu = Nt.le.lt(1n+I, Nat.add(1n+l, I), U, Nt.le.addl(l, I), hb)
      +ha1 = SUC(i, I, hi, U, eU, hu)
      +hb1 = Nt.lt.sub(Nat.add(l, 1n+I), 1n+Nat.add(l, I), U, Arr.C4.Nat.add_succ(l, I), hb)
      +h2 = Bool.and(Nat.is_le(K, I), U32.is_eq(c, 47))
      Equal.trans(U32, Hd.slash_from(t, (i + 1 : U32), k, Bool.and(U32.is_le(k, i), U32.is_eq(c, 47))), Hd.slash_from(t, (i + 1 : U32), k, h2), m2u(U.slash_from(BL.str_bytes(t), 1n+I, K, h2)),
        Equal.cong(Bool, U32, z => Hd.slash_from(t, (i + 1 : U32), k, Bool.and(z, U32.is_eq(c, 47))), U32.is_le(k, i), Nat.is_le(K, I), ULE(k, i, K, I, hk, hi)),
        SF(t, h2, 1n+I, (i + 1 : U32), ha1, k, K, hk, {==}, U, eU, hb1))

# an index found is below the start plus the length
def SFBh(+X: Nat, +q: Nat) -> {Nat.is_lt(Nat.sub(q, 0n), Nat.add(X, 1n+q)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.sub(q, 0n), Nat.add(X, 1n+q)), Nat.is_lt(q, Nat.add(X, 1n+q)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(X, 1n+q)), Nat.sub(q, 0n), q, Lk.sub0(q)),
    Equal.trans(Bool, Nat.is_lt(q, Nat.add(X, 1n+q)), Nat.is_lt(q, 1n+Nat.add(X, q)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(q, z), Nat.add(X, 1n+q), 1n+Nat.add(X, q), Arr.C4.Nat.add_succ(X, q)), Nt.le.addl(X, q)))

def SFB(S: List<&2, U32>, hit: Bool, +I: Nat, +K: Nat, +hh: {Bool.and(Nat.is_eq(I, 0n), hit) == False{} : Bool}) -> {mlt(U.slash_from(S, I, K, hit), Nat.add(LEN(S), I)) == True{} : Bool}:
  match S hit:
    case Nil{} True{}:
      match I:
        case 0n:
          Arr.C1.Bool.clash.tf({mlt(U.slash_from([], 0n, K, True{}), Nat.add(LEN([]), 0n)) == True{} : Bool}, hh)
        case 1n+(+q):
          SFBh(0n, q)
    case Nil{} False{}:
      {==}
    case +b <> +t True{}:
      match I:
        case 0n:
          Arr.C1.Bool.clash.tf({mlt(U.slash_from(b <> t, 0n, K, True{}), Nat.add(LEN(b <> t), 0n)) == True{} : Bool}, hh)
        case 1n+(+q):
          SFBh(1n+LEN(t), q)
    case +b <> +t False{}:
      +h2 = Bool.and(Nat.is_le(K, I), U32.is_eq(b, 47))
      +m = U.slash_from(t, 1n+I, K, h2)
      Equal.trans(Bool, mlt(m, 1n+Nat.add(LEN(t), I)), mlt(m, Nat.add(LEN(t), 1n+I)), True{},
        Equal.cong(Nat, Bool, z => mlt(m, z), 1n+Nat.add(LEN(t), I), Nat.add(LEN(t), 1n+I), Equal.sym(Nat, Nat.add(LEN(t), 1n+I), 1n+Nat.add(LEN(t), I), Arr.C4.Nat.add_succ(LEN(t), I))),
        SFB(t, h2, 1n+I, K, {==}))

# sub
# ---

def SUBZ(B: Nat, A: Nat, h: {Nat.is_lt(A, B) == False{} : Bool}) -> {Nat.sub(B, A) == 0n : Nat}:
  match B A:
    case 0n a:
      {==}
    case 1n+b 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(1n+b, 0n) == 0n : Nat}, h)
    case 1n+b 1n+a:
      SUBZ(b, a, h)

def PKS(c: Bool, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +ec: {U32.is_lt(a, b) == c : Bool}) -> {U32.to_nat(Hd.pick(c, (b - a : U32), 0)) == Nat.sub(B, A) : Nat}:
  match c:
    case True{}:
      +el = Equal.trans(Bool, Nat.is_lt(A, B), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(A, B), ULT(a, b, A, B, ha, hb)), ec)
      +nl = Nt.le.flip(A, B, Nt.lt.succ(A, B, el))
      +nl2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nat.is_lt(B, A), False{},
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nat.is_lt(B, U32.to_nat(a)), Nat.is_lt(B, A), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(a)), U32.to_nat(b), B, hb), Equal.cong(Nat, Bool, z => Nat.is_lt(B, z), U32.to_nat(a), A, ha)), nl)
      Equal.trans(Nat, U32.to_nat((b - a : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(a)), Nat.sub(B, A), Arr.BP.U.sub(b, a, nl2),
        Equal.trans(Nat, Nat.sub(U32.to_nat(b), U32.to_nat(a)), Nat.sub(B, U32.to_nat(a)), Nat.sub(B, A), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(a)), U32.to_nat(b), B, hb), Equal.cong(Nat, Nat, z => Nat.sub(B, z), U32.to_nat(a), A, ha)))
    case False{}:
      +el = Equal.trans(Bool, Nat.is_lt(A, B), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(A, B), ULT(a, b, A, B, ha, hb)), ec)
      Equal.sym(Nat, Nat.sub(B, A), 0n, SUBZ(B, A, el))

def SUBL(+s: String, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {BL.str_bytes(Hd.sub(s, a, b)) == U.sub(BL.str_bytes(s), A, B) : List<&2, U32>}:
  +K = U32.to_nat(Hd.pick(U32.is_lt(a, b), (b - a : U32), 0))
  +D = Ustar.sdrop(U32.to_nat(a), s)
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.stake(K, D)), List.take(&2, U32, BL.str_bytes(D), K), U.sub(BL.str_bytes(s), A, B), B5.STKB(K, D),
    Equal.trans(List<&2, U32>, List.take(&2, U32, BL.str_bytes(D), K), List.take(&2, U32, List.drop(&2, U32, BL.str_bytes(s), U32.to_nat(a)), K), U.sub(BL.str_bytes(s), A, B),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, K), BL.str_bytes(D), List.drop(&2, U32, BL.str_bytes(s), U32.to_nat(a)), B5.SDR(U32.to_nat(a), s)),
      Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, BL.str_bytes(s), U32.to_nat(a)), K), List.take(&2, U32, List.drop(&2, U32, BL.str_bytes(s), A), K), U.sub(BL.str_bytes(s), A, B),
        Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, List.drop(&2, U32, BL.str_bytes(s), z), K), U32.to_nat(a), A, ha),
        Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, List.drop(&2, U32, BL.str_bytes(s), A), z), K, Nat.sub(B, A), PKS(U32.is_lt(a, b), a, b, A, B, ha, hb, {==})))))

def DR0(Y: List<&2, U32>) -> {List.drop(&2, U32, Y, 0n) == Y : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case h <> t:
      {==}

# The split
# ---------

def SPAN(+s: String) -> {spm(Hd.Sp{False{}, "", Ustar.stake(100n, s)}) == U.Split{False{}, [], List.take(&2, U32, BL.str_bytes(s), 100n)} : U.Split}:
  Equal.cong(List<&2, U32>, U.Split, z => U.Split{False{}, [], z}, BL.str_bytes(Ustar.stake(100n, s)), List.take(&2, U32, BL.str_bytes(s), 100n), B5.STKB(100n, s))

def SPAI(c: Bool, +s: String, +p: U32, +len: U32, +j: Nat, +L: Nat, +hp: {U32.to_nat(p) == j : Nat}, +hl: {U32.to_nat(len) == L : Nat}, +h1: {U32.to_nat((p + 1 : U32)) == 1n+j : Nat}) -> {spm(Bool.pick(Hd.Sp, c, Hd.Sp{False{}, "", Ustar.stake(100n, s)}, Hd.Sp{True{}, Hd.sub(s, 0, p), Hd.sub(s, (p + 1 : U32), len)})) == U.split.at_if(c, BL.str_bytes(s), L, j) : U.Split}:
  match c:
    case True{}:
      SPAN(s)
    case False{}:
      +S = BL.str_bytes(s)
      +A = BL.str_bytes(Hd.sub(s, 0, p))
      +B = BL.str_bytes(Hd.sub(s, (p + 1 : U32), len))
      +e1 = Equal.trans(List<&2, U32>, A, U.sub(S, 0n, j), List.take(&2, U32, S, j), SUBL(s, 0, p, 0n, j, {==}, hp),
        Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, S, 0n), Nat.sub(j, 0n)), List.take(&2, U32, S, Nat.sub(j, 0n)), List.take(&2, U32, S, j),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, Nat.sub(j, 0n)), List.drop(&2, U32, S, 0n), S, DR0(S)),
          Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, S, z), Nat.sub(j, 0n), j, Lk.sub0(j))))
      Equal.trans(U.Split, U.Split{True{}, A, B}, U.Split{True{}, List.take(&2, U32, S, j), B}, U.Split{True{}, List.take(&2, U32, S, j), U.sub(S, 1n+j, L)},
        Equal.cong(List<&2, U32>, U.Split, z => U.Split{True{}, z, B}, A, List.take(&2, U32, S, j), e1),
        Equal.cong(List<&2, U32>, U.Split, z => U.Split{True{}, List.take(&2, U32, S, j), z}, B, U.sub(S, 1n+j, L), SUBL(s, (p + 1 : U32), len, 1n+j, L, h1, hl)))

def SPA(m: Maybe<&2, Nat>, +s: String, +len: U32, +L: Nat, +hl: {U32.to_nat(len) == L : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(L, U) == True{} : Bool}, +hm: {mlt(m, L) == True{} : Bool}) -> {spm(Hd.split_at_slash(s, len, m2u(m))) == U.split.at(BL.str_bytes(s), L, m) : U.Split}:
  match m:
    case None{}:
      SPAN(s)
    case Some{+j}:
      +p = U32.from_nat(j)
      +hp = TFN(j, U, eU, Arr.BP.lt.trans(j, L, U, hm, hL))
      +h1u = Nt.le.lt(1n+j, L, U, hm, hL)
      +hs = SUC(p, j, hp, U, eU, h1u)
      +X1 = U32.is_eq(p, 4294967295)
      +X2 = U32.is_eq((p + 1 : U32), len)
      +X3 = U32.is_lt(155, p)
      +N2 = Nat.is_eq(1n+j, L)
      +N3 = Nat.is_lt(155n, j)
      +E = Equal.trans(Bool, Bool.or(Bool.or(X1, X2), X3), Bool.or(Bool.or(False{}, X2), X3), Bool.or(N2, N3),
        Equal.cong(Bool, Bool, z => Bool.or(Bool.or(z, X2), X3), X1, False{}, NEQM(p, j, hp, U, eU, h1u)),
        Equal.trans(Bool, Bool.or(Bool.or(False{}, X2), X3), Bool.or(Bool.or(False{}, N2), X3), Bool.or(N2, N3),
          Equal.cong(Bool, Bool, z => Bool.or(Bool.or(False{}, z), X3), X2, N2, UEQ((p + 1 : U32), len, 1n+j, L, hs, hl)),
          Equal.cong(Bool, Bool, z => Bool.or(Bool.or(False{}, N2), z), X3, N3, ULT(155, p, 155n, j, {==}, hp))))
      +A : Hd.Sp = Hd.Sp{False{}, "", Ustar.stake(100n, s)}
      +B : Hd.Sp = Hd.Sp{True{}, Hd.sub(s, 0, p), Hd.sub(s, (p + 1 : U32), len)}
      Equal.trans(U.Split, spm(Bool.pick(Hd.Sp, Bool.or(Bool.or(X1, X2), X3), A, B)), spm(Bool.pick(Hd.Sp, Bool.or(N2, N3), A, B)), U.split.at_if(Bool.or(N2, N3), BL.str_bytes(s), L, j),
        Equal.cong(Bool, U.Split, z => spm(Bool.pick(Hd.Sp, z, A, B)), Bool.or(Bool.or(X1, X2), X3), Bool.or(N2, N3), E),
        SPAI(Bool.or(N2, N3), s, p, len, j, L, hp, hl, hs))

# 1 + n as n + 1
def A1(+n: Nat) -> {Nat.add(n, 1n) == 1n+n : Nat}:
  Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, Arr.C4.Nat.add_succ(n, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, 0n), n, Arr.C4.Nat.add_zero(n)))

def SPP(m: Maybe<&2, Nat>, +s: String, +len: U32, +hl: {U32.to_nat(len) == LEN(BL.str_bytes(s)) : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(LEN(BL.str_bytes(s)), U) == True{} : Bool}, +hm: {mlt(m, LEN(BL.str_bytes(s))) == True{} : Bool}) -> {spm(Hd.split_p(s, len, m2u(m))) == U.split.p0(BL.str_bytes(s), LEN(BL.str_bytes(s)), m) : U.Split}:
  match m:
    case None{}:
      SPA(None{}, s, len, LEN(BL.str_bytes(s)), hl, U, eU, hL, {==})
    case Some{j}:
      match j s:
        case 0n SNil{}:
          SPA(None{}, SNil{}, len, 0n, hl, U, eU, hL, {==})
        case 0n SCon{Chr{+c}, +t}:
          +T = BL.str_bytes(t)
          +L : Nat = 1n+LEN(T)
          +m2 = U.slash_from(T, 1n, 1n, False{})
          +hbt = Nt.lt.sub(Nat.add(LEN(T), 1n), 1n+LEN(T), U, A1(LEN(T)), hL)
          +sf = SF(t, False{}, 1n, 1, {==}, 1, 1n, {==}, {==}, U, eU, hbt)
          +sfb = Equal.trans(Bool, mlt(m2, L), mlt(m2, Nat.add(LEN(T), 1n)), True{}, Equal.cong(Nat, Bool, z => mlt(m2, z), L, Nat.add(LEN(T), 1n), Equal.sym(Nat, Nat.add(LEN(T), 1n), L, A1(LEN(T)))), SFB(T, False{}, 1n, 1n, {==}))
          Equal.trans(U.Split, spm(Hd.split_at_slash(SCon{Chr{c}, t}, len, Hd.slash_from(t, 1, 1, False{}))), spm(Hd.split_at_slash(SCon{Chr{c}, t}, len, m2u(m2))), U.split.at(c <> T, L, U.slash_from(List.drop(&2, U32, T, 0n), 1n, 1n, False{})),
            Equal.cong(U32, U.Split, z => spm(Hd.split_at_slash(SCon{Chr{c}, t}, len, z)), Hd.slash_from(t, 1, 1, False{}), m2u(m2), sf),
            Equal.trans(U.Split, spm(Hd.split_at_slash(SCon{Chr{c}, t}, len, m2u(m2))), U.split.at(c <> T, L, m2), U.split.at(c <> T, L, U.slash_from(List.drop(&2, U32, T, 0n), 1n, 1n, False{})),
              SPA(m2, SCon{Chr{c}, t}, len, L, hl, U, eU, hL, sfb),
              Equal.cong(List<&2, U32>, U.Split, z => U.split.at(c <> T, L, U.slash_from(z, 1n, 1n, False{})), T, List.drop(&2, U32, T, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, T, 0n), T, DR0(T)))))
        case 1n+(+i) +s2:
          +L = LEN(BL.str_bytes(s2))
          +p = U32.from_nat(1n+i)
          +hp = TFN(1n+i, U, eU, Arr.BP.lt.trans(1n+i, L, U, hm, hL))
          +e0 = UEQ(p, 0, 1n+i, 0n, hp, {==})
          Equal.trans(U.Split, spm(Hd.split_at_slash(s2, len, Bool.pick(U32, U32.is_eq(p, 0), Hd.slash_from(Ustar.sdrop(1n, s2), 1, 1, False{}), p))), spm(Hd.split_at_slash(s2, len, p)), U.split.at(BL.str_bytes(s2), L, Some{1n+i}),
            Equal.cong(Bool, U.Split, z => spm(Hd.split_at_slash(s2, len, Bool.pick(U32, z, Hd.slash_from(Ustar.sdrop(1n, s2), 1, 1, False{}), p))), U32.is_eq(p, 0), False{}, e0),
            SPA(Some{1n+i}, s2, len, L, hl, U, eU, hL, hm))

def SPI(c: Bool, +s: String, +len: U32, +hl: {U32.to_nat(len) == LEN(BL.str_bytes(s)) : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(LEN(BL.str_bytes(s)), U) == True{} : Bool}, +ec: {Nat.is_le(LEN(BL.str_bytes(s)), 100n) == c : Bool}) -> {spm(Hd.split_if(c, s, len)) == U.split.if(c, BL.str_bytes(s), LEN(BL.str_bytes(s))) : U.Split}:
  match c:
    case True{}:
      {==}
    case False{}:
      +S = BL.str_bytes(s)
      +L = LEN(S)
      +K = Nat.sub(L, 101n)
      +k = (len - 101 : U32)
      +h101 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(len), 101n), Nat.is_lt(L, 101n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), U32.to_nat(len), L, hl), Equal.trans(Bool, Nat.is_lt(L, 101n), Nat.is_le(L, 100n), False{}, Equal.sym(Bool, Nat.is_le(L, 100n), Nat.is_lt(L, 101n), NLT1(L, 100n)), ec))
      +hk = Equal.trans(Nat, U32.to_nat(k), Nat.sub(U32.to_nat(len), 101n), K, Arr.BP.U.sub(len, 101, h101), Equal.cong(Nat, Nat, z => Nat.sub(z, 101n), U32.to_nat(len), L, hl))
      +hb0 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), U), Nat.is_lt(L, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hL)
      +m = U.slash_from(S, 0n, K, False{})
      +hm = Equal.trans(Bool, mlt(m, L), mlt(m, Nat.add(L, 0n)), True{}, Equal.cong(Nat, Bool, z => mlt(m, z), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))), SFB(S, False{}, 0n, K, {==}))
      Equal.trans(U.Split, spm(Hd.split_p(s, len, Hd.slash_from(s, 0, k, False{}))), spm(Hd.split_p(s, len, m2u(m))), U.split.p0(S, L, m),
        Equal.cong(U32, U.Split, z => spm(Hd.split_p(s, len, z)), Hd.slash_from(s, 0, k, False{}), m2u(m), SF(s, False{}, 0n, 0, {==}, k, K, hk, {==}, U, eU, hb0)),
        SPP(m, s, len, hl, U, eU, hL, hm))

# ustar's split of a path below 2^32 bytes
def SPLIT(+s: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(LEN(BL.str_bytes(s)), U) == True{} : Bool}) -> {spm(Hd.split(s)) == U.split(BL.str_bytes(s)) : U.Split}:
  +S = BL.str_bytes(s)
  +L = LEN(S)
  +len = Ustar.slen(s, 0)
  +hs = Equal.trans(Bool, Nat.is_lt(String.length(s), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(L, U), True{},
    Equal.trans(Bool, Nat.is_lt(String.length(s), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(L, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(L, U), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), String.length(s), L, Equal.sym(Nat, L, String.length(s), B5.SNL(s))), Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), Arr.C4.Nat.up(32n, 1n), U, eU)), hL)
  +hl = Equal.trans(Nat, U32.to_nat(len), String.length(s), L, B5.SL0(s, hs), Equal.sym(Nat, L, String.length(s), B5.SNL(s)))
  Equal.trans(U.Split, spm(Hd.split_if(U32.is_le(len, 100), s, len)), spm(Hd.split_if(Nat.is_le(L, 100n), s, len)), U.split(S),
    Equal.cong(Bool, U.Split, z => spm(Hd.split_if(z, s, len)), U32.is_le(len, 100), Nat.is_le(L, 100n), ULE(len, 100, L, 100n, hl, {==})),
    SPI(Nat.is_le(L, 100n), s, len, hl, U, eU, hL, {==}))
