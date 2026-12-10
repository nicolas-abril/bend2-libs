# The streaming reader's trailer step over the file (law source_complete /
# source_rejected; gralha-deflate's PROOF-PLAN.md, "Streaming"). The input
# window holds the file z's N bytes from I (ZW, packed at depth d: H2.AZ);
# WSP splits it at any P <= N into its first P bytes (WP) and z's bytes
# from I + P. With a member's trailer T8(c, s) (CRC32 c, ISIZE s, as
# SPEC.bend's le32s) at the reader's byte P, then tl: the trailer is in the
# window when P + 8 <= N (always at the input's end, H8E); then st_trl reads
# c and s (TRC, TRS) and goes on at P + 8 where tl starts (TS.ok, TS.p8,
# TS.tl), or stops at damage (TS.bs: ISIZE, TS.bc: CRC32); before the
# input's end with fewer than 8 bytes it asks for input, unmoved (TS.in).
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gst.bend as Gt
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gzw8.bend as W8
import ./gsh.bend as Gh
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/bytes.bend as By

# The window
# ----------

# z's N bytes from I
def ZW(+z: List<&2, U32>, +I: Nat, +N: Nat) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, z, I), N)

# the window's first P bytes
def WP(+z: List<&2, U32>, +I: Nat, +P: Nat) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, z, I), P)

# z holds I + N bytes: P <= N of them from I
def ZP(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(List.drop(&2, U32, z, I)), P) == False{} : Bool}:
  +h1 = Wf.SUBLE(Pk.lenn(z), I, N, hzI)
  Wf.RWL(Pk.lenn(List.drop(&2, U32, z, I)), Nat.sub(Pk.lenn(z), I), P, False{}, Wp.dlen(z, I), Lk.ge.trans(Nat.sub(Pk.lenn(z), I), N, P, h1, hP))

# Exported: WP has P bytes
def WPL(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {Pk.lenn(WP(z, I, P)) == P : Nat}:
  Wp.tlen(List.drop(&2, U32, z, I), P, ZP(z, I, N, P, hzI, hP))

# Exported: the window has N bytes
def ZWL(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}) -> {Pk.lenn(ZW(z, I, N)) == N : Nat}:
  Wp.tlen(List.drop(&2, U32, z, I), N, ZP(z, I, N, N, hzI, Pk.lt.irrefl(N)))

# Exported: the window split at P <= N
def WSP(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {ZW(z, I, N) == BL.app(WP(z, I, P), List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), Nat.sub(N, P))) : List<&2, U32>}:
  +X = List.drop(&2, U32, z, I)
  +A = WP(z, I, P)
  +B = List.drop(&2, U32, X, P)
  +K = Nat.sub(N, P)
  +eX = Equal.sym(List<&2, U32>, BL.app(A, B), X, Gh4.TD(X, P))
  +eN = Equal.trans(Nat, Nat.add(Pk.lenn(A), K), Nat.add(P, K), N, Equal.cong(Nat, Nat, v => Nat.add(v, K), Pk.lenn(A), P, WPL(z, I, N, P, hzI, hP)), DM.add_sub(P, N, hP))
  Equal.trans(List<&2, U32>, List.take(&2, U32, X, N), List.take(&2, U32, BL.app(A, B), N), BL.app(A, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, N), X, BL.app(A, B), eX),
    Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(A, B), N), List.take(&2, U32, BL.app(A, B), Nat.add(Pk.lenn(A), K)), BL.app(A, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)),
      Equal.cong(Nat, List<&2, U32>, v => List.take(&2, U32, BL.app(A, B), v), N, Nat.add(Pk.lenn(A), K), Equal.sym(Nat, Nat.add(Pk.lenn(A), K), N, eN)),
      Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(A, B), Nat.add(Pk.lenn(A), K)), BL.app(A, List.take(&2, U32, B, K)), BL.app(A, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)),
        Gh.TKA(A, B, K),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(A, List.take(&2, U32, l, K)), B, List.drop(&2, U32, z, Nat.add(I, P)), Wp.ddrop(z, I, P)))))

# Small facts
# -----------

# a - b at least 1 + k: a at least b + 1 + k
def SUBGE(a: Nat, b: Nat, +k: Nat, +h: {Nat.is_lt(Nat.sub(a, b), 1n+k) == False{} : Bool}) -> {Nat.is_lt(a, Nat.add(b, 1n+k)) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, Nat.add(0n, 1n+k)) == False{} : Bool}, h)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, Nat.add(1n+q, 1n+k)) == False{} : Bool}, h)
    case 1n+(+p) 0n:
      h
    case 1n+(+p) 1n+(+q):
      SUBGE(p, q, k, h)

def ORT(e: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(e, b) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      h

def ANDT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

# The trailer
# -----------

# CRC32 c and ISIZE s, as SPEC.bend's le32 writes them
def T8(+c: U32, +s: U32) -> List<&2, U32>:
  [(c .&. 255 : U32), ((c >> 8n : U32) .&. 255 : U32), ((c >> 16n : U32) .&. 255 : U32), (c >> 24n : U32), (s .&. 255 : U32), ((s >> 8n : U32) .&. 255 : U32), ((s >> 16n : U32) .&. 255 : U32), (s >> 24n : U32)]

# a le32's bytes
def B4(+v: U32) -> List<&2, U32>:
  [(v .&. 255 : U32), ((v >> 8n : U32) .&. 255 : U32), ((v >> 16n : U32) .&. 255 : U32), (v >> 24n : U32)]

# Exported: SPEC.bend's trailer then tl is T8 then tl
def TA(+c: U32, +s: U32, +tl: List<&2, U32>) -> {List.append(&2, U32, G.le32(c), List.append(&2, U32, G.le32(s), tl)) == BL.app(T8(c, s), tl) : List<&2, U32>}:
  {==}

# U32 bounds: P + 8 below 2^32
def U8(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +N: Nat, +P: Nat, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(P, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +hN = Nt.lelt(Nat.add(P, 8n), N, Nat.add(N, 8n), Nt.nlt.le(Nat.add(P, 8n), N, h8), Lk.lt.addk(N, 7n))
  +hB = Nt.lt.le2(Nat.add(P, 8n), Nat.add(N, 8n), Lk.Bd(d), hN, Nt.lt.le1(Nat.add(N, 8n), Lk.Bd(d), hW))
  Nt.lt.le2(Nat.add(P, 8n), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hB, Nt.lt.le1(Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(d, h2)))

# Exported: at the input's end (I + N == |z|) the trailer is in the window
def H8E(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}) -> {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}:
  +eL = Equal.trans(Nat, Nat.sub(Pk.lenn(z), Nat.add(I, P)), Pk.lenn(List.drop(&2, U32, z, Nat.add(I, P))), Nat.add(8n, Pk.lenn(tl)), Equal.sym(Nat, Pk.lenn(List.drop(&2, U32, z, Nat.add(I, P))), Nat.sub(Pk.lenn(z), Nat.add(I, P)), Wp.dlen(z, Nat.add(I, P))),
    Equal.trans(Nat, Pk.lenn(List.drop(&2, U32, z, Nat.add(I, P))), Pk.lenn(BL.app(T8(c, s), tl)), Nat.add(8n, Pk.lenn(tl)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(T8(c, s), tl), hY), Lk.lenn.app(T8(c, s), tl)))
  +h1 = Wf.RWL(Nat.sub(Pk.lenn(z), Nat.add(I, P)), Nat.add(8n, Pk.lenn(tl)), 8n, False{}, eL, Nt.lt0(Pk.lenn(tl)))
  +h2 = SUBGE(Pk.lenn(z), Nat.add(I, P), 7n, h1)
  +eZ = Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE)
  +h3 = Wf.RWL(Nat.add(I, N), Pk.lenn(z), Nat.add(Nat.add(I, P), 8n), False{}, eZ, h2)
  +h4 = Wf.RWR(Nat.add(I, N), Nat.add(I, Nat.add(P, 8n)), Nat.add(Nat.add(I, P), 8n), False{}, Equal.sym(Nat, Nat.add(Nat.add(I, P), 8n), Nat.add(I, Nat.add(P, 8n)), Arr.C4.Nat.add_assoc(I, P, 8n)), h3)
  Equal.trans(Bool, Nat.is_lt(N, Nat.add(P, 8n)), Nat.is_lt(Nat.add(I, N), Nat.add(I, Nat.add(P, 8n))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(I, N), Nat.add(I, Nat.add(P, 8n))), Nat.is_lt(N, Nat.add(P, 8n)), Wc.ADDLT(I, N, Nat.add(P, 8n))), h4)

# Exported: the window with the trailer in it: its first P bytes, T8, then
# some of tl
def ZT(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {ZW(z, I, N) == BL.app(WP(z, I, P), BL.app(T8(c, s), List.take(&2, U32, tl, Nat.sub(N, Nat.add(P, 8n))))) : List<&2, U32>}:
  +hP = Wf.GEX(N, P, 8n, h8)
  +K = Nat.sub(N, Nat.add(P, 8n))
  +M = Nat.sub(N, P)
  +eK = Equal.trans(Nat, M, Nat.add(8n, Nat.sub(M, 8n)), Nat.add(8n, K), Equal.sym(Nat, Nat.add(8n, Nat.sub(M, 8n)), M, DM.add_sub(8n, M, Wf.SUBLE(N, P, 8n, h8))),
    Equal.cong(Nat, Nat, v => Nat.add(8n, v), Nat.sub(M, 8n), K, Wf.SSUB(N, P, 8n)))
  +A = WP(z, I, P)
  Equal.trans(List<&2, U32>, ZW(z, I, N), BL.app(A, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), M)), BL.app(A, BL.app(T8(c, s), List.take(&2, U32, tl, K))),
    WSP(z, I, N, P, hzI, hP),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(A, l), List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), M), BL.app(T8(c, s), List.take(&2, U32, tl, K)),
      Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), M), List.take(&2, U32, BL.app(T8(c, s), tl), M), BL.app(T8(c, s), List.take(&2, U32, tl, K)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, M), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(T8(c, s), tl), hY),
        Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(T8(c, s), tl), M), List.take(&2, U32, BL.app(T8(c, s), tl), Nat.add(8n, K)), BL.app(T8(c, s), List.take(&2, U32, tl, K)),
          Equal.cong(Nat, List<&2, U32>, v => List.take(&2, U32, BL.app(T8(c, s), tl), v), M, Nat.add(8n, K), eK),
          Gh.TKA(T8(c, s), tl, K)))))

# Reading it
# ----------

def ULE(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +v: Bool, +h: {Nat.is_lt(B, A) == v : Bool}) -> {U32.is_le(a, b) == Bool.not(v) : Bool}:
  +e = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nat.is_lt(B, U32.to_nat(a)), v, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(a)), U32.to_nat(b), B, hb),
    Equal.trans(Bool, Nat.is_lt(B, U32.to_nat(a)), Nat.is_lt(B, A), v, Equal.cong(Nat, Bool, x => Nat.is_lt(B, x), U32.to_nat(a), A, ha), h))
  Equal.trans(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(v), Arr.BP.U.le(a, b), Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), v, e))

def EXGE(+L: Nat, +x: Nat) -> {Nat.is_lt(Nat.add(L, x), L) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(L, x), L), Nat.is_lt(Nat.add(x, L), L), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, L), Nat.add(L, x), Nat.add(x, L), Arr.C4.Nat.add_comm(L, x)), Lk.ge.addl(x, L, L, Pk.lt.irrefl(L)))

# Exported: the CRC32's le32 at P
def TRC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +c: U32, +s: U32, +X: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(T8(c, s), X)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}) -> {Words.le32_at(H2.AZ(d, zw), p) == (H2.AZ(d, zw), c) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Words.le32_at(H2.AZ(d, zw), p), (H2.AZ(d, zw), By.b4(By.byte0(U32.and(U32.and(c, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(c, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(c, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(c, 24n), 255)))), (H2.AZ(d, zw), c),
    H2.LE(d, hd, h2, zw, hL, W, BL.app(T8(c, s), X), hz, p, hp),
    Equal.cong(U32, Array<U32> & U32, u => (H2.AZ(d, zw), u), By.b4(By.byte0(U32.and(U32.and(c, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(c, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(c, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(c, 24n), 255))), c, W8.LE4(c)))

# Exported: the ISIZE's le32 at P + 4
def TRS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +c: U32, +s: U32, +X: List<&2, U32>, +hz: {zw == BL.app(W, BL.app(T8(c, s), X)) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hU: {Nat.is_lt(Nat.add(Pk.lenn(W), 4n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Words.le32_at(H2.AZ(d, zw), (p + 4 : U32)) == (H2.AZ(d, zw), s) : Array<U32> & U32}:
  +K4 = B4(c)
  +S4 = B4(s)
  +hz2 = Equal.trans(List<&2, U32>, zw, BL.app(W, BL.app(K4, BL.app(S4, X))), BL.app(BL.app(W, K4), BL.app(S4, X)), hz, Equal.sym(List<&2, U32>, BL.app(BL.app(W, K4), BL.app(S4, X)), BL.app(W, BL.app(K4, BL.app(S4, X))), Lk.app.assoc(W, K4, BL.app(S4, X))))
  +hp4 = Equal.trans(Nat, U32.to_nat((p + 4 : U32)), Nat.add(Pk.lenn(W), 4n), Pk.lenn(BL.app(W, K4)), Gh.UA(p, 4, Pk.lenn(W), 4n, hp, {==}, hU), Equal.sym(Nat, Pk.lenn(BL.app(W, K4)), Nat.add(Pk.lenn(W), 4n), Lk.lenn.app(W, K4)))
  Equal.trans(Array<U32> & U32, Words.le32_at(H2.AZ(d, zw), (p + 4 : U32)), (H2.AZ(d, zw), By.b4(By.byte0(U32.and(U32.and(s, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(s, 24n), 255)))), (H2.AZ(d, zw), s),
    H2.LE(d, hd, h2, zw, hL, BL.app(W, K4), BL.app(S4, X), hz2, (p + 4 : U32), hp4),
    Equal.cong(U32, Array<U32> & U32, u => (H2.AZ(d, zw), u), By.b4(By.byte0(U32.and(U32.and(s, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(s, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(s, 24n), 255))), s, W8.LE4(s)))

# The step
# --------

# P <= N: P + 8 below 2^32
def U8b(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +N: Nat, +P: Nat, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {Nat.is_lt(Nat.add(P, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +hB = Nt.lelt(Nat.add(P, 8n), Nat.add(N, 8n), Lk.Bd(d), Nt.add.le.l(P, N, 8n, Nt.nlt.le(P, N, hP)), hW)
  Nt.lt.le2(Nat.add(P, 8n), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hB, Nt.lt.le1(Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(d, h2)))

def D0(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, 0n) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# Exported: the byte past the trailer
def TS.p8(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +N: Nat, +P: Nat, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == P : Nat}) -> {U32.to_nat((p + 8 : U32)) == Nat.add(P, 8n) : Nat}:
  Gh.UA(p, 8, P, 8n, hp, {==}, U8b(d, h2, N, P, hW, hP))

# Exported: z's bytes past the trailer are tl
def TS.tl(+z: List<&2, U32>, +I: Nat, +P: Nat, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}) -> {List.drop(&2, U32, z, Nat.add(I, Nat.add(P, 8n))) == tl : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.add(P, 8n))), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), 8n)), tl,
    Equal.cong(Nat, List<&2, U32>, v => List.drop(&2, U32, z, v), Nat.add(I, Nat.add(P, 8n)), Nat.add(Nat.add(I, P), 8n), Equal.sym(Nat, Nat.add(Nat.add(I, P), 8n), Nat.add(I, Nat.add(P, 8n)), Arr.C4.Nat.add_assoc(I, P, 8n))),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(Nat.add(I, P), 8n)), List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), 8n), tl,
      Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), 8n), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), 8n)), Wp.ddrop(z, Nat.add(I, P), 8n)),
      Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), 8n), List.drop(&2, U32, tl, 0n), tl,
        Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, 8n), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(T8(c, s), tl), hY), D0(tl))))

# the trailer's 8 bytes are in the window
def TOKT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {Gt.TOK(p, n, eof) == True{} : Bool}:
  +hP = Wf.GEX(N, P, 8n, h8)
  +hp8 = TS.p8(d, h2, N, P, hW, hP, p, hp)
  ORT(eof, Bool.and(U32.is_le((p + 8 : U32), n), U32.is_le(p, (p + 8 : U32))), ANDT(U32.is_le((p + 8 : U32), n), U32.is_le(p, (p + 8 : U32)), ULE((p + 8 : U32), n, Nat.add(P, 8n), N, hp8, hn, False{}, h8), ULE(p, (p + 8 : U32), P, Nat.add(P, 8n), hp, hp8, False{}, EXGE(P, 8n))))

# the window as TRC/TRS read it
def ZTW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {ZW(z, I, N) == BL.app(WP(z, I, P), BL.app(T8(c, s), List.take(&2, U32, tl, Nat.sub(N, Nat.add(P, 8n))))) : List<&2, U32>}:
  ZT(z, I, N, P, hzI, c, s, tl, hY, h8)

def HPW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {U32.to_nat(p) == Pk.lenn(WP(z, I, P)) : Nat}:
  Equal.trans(Nat, U32.to_nat(p), P, Pk.lenn(WP(z, I, P)), hp, Equal.sym(Nat, Pk.lenn(WP(z, I, P)), P, WPL(z, I, N, P, hzI, Wf.GEX(N, P, 8n, h8))))

def HLW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> {Nat.is_lt(Nat.add(Pk.lenn(ZW(z, I, N)), 8n), Lk.Bd(d)) == True{} : Bool}:
  Wf.RWL(Nat.add(Pk.lenn(ZW(z, I, N)), 8n), Nat.add(N, 8n), Lk.Bd(d), True{}, Equal.cong(Nat, Nat, v => Nat.add(v, 8n), Pk.lenn(ZW(z, I, N)), N, ZWL(z, I, N, hzI)), hW)

def HU4(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(WP(z, I, P)), 4n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +hP = Wf.GEX(N, P, 8n, h8)
  +h1 = Nt.lelt(Nat.add(P, 4n), Nat.add(P, 8n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(P, 4n, 8n, {==}), U8b(d, h2, N, P, hW, hP))
  Wf.RWL(Nat.add(Pk.lenn(WP(z, I, P)), 4n), Nat.add(P, 4n), Arr.C4.Nat.up(32n, 1n), True{}, Equal.cong(Nat, Nat, v => Nat.add(v, 4n), Pk.lenn(WP(z, I, P)), P, WPL(z, I, N, P, hzI, hP)), h1)

def HC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {Words.le32_at(H2.AZ(d, ZW(z, I, N)), p) == (H2.AZ(d, ZW(z, I, N)), c) : Array<U32> & U32}:
  TRC(d, hd, h2, ZW(z, I, N), HLW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof), WP(z, I, P), c, s, List.take(&2, U32, tl, Nat.sub(N, Nat.add(P, 8n))), ZTW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), p, HPW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8))

def HS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}) -> {Words.le32_at(H2.AZ(d, ZW(z, I, N)), (p + 4 : U32)) == (H2.AZ(d, ZW(z, I, N)), s) : Array<U32> & U32}:
  TRS(d, hd, h2, ZW(z, I, N), HLW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof), WP(z, I, P), c, s, List.take(&2, U32, tl, Nat.sub(N, Nat.add(P, 8n))), ZTW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), p, HPW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), HU4(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8))

# Exported: the trailer agrees: the reader goes on at P + 8 (AHdr)
def TS.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}, +hs: {U32.is_eq(s, cnt) == True{} : Bool}, +hcc: {U32.is_eq(c, crc) == True{} : Bool}) -> {Gt.T0(H2.AZ(d, ZW(z, I, N)), p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, ZW(z, I, N)), (p + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}} : Rr.Rd}:
  Gt.STR.ok(H2.AZ(d, ZW(z, I, N)), p, n, out, pos, crc, cnt, total, eof, s, c, TOKT(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), HS(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), hs, HC(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), hcc)

# Exported: ISIZE disagrees: RBadSize
def TS.bs(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}, +hs: {U32.is_eq(s, cnt) == False{} : Bool}) -> {Gt.T0(H2.AZ(d, ZW(z, I, N)), p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadSize{}} : Rr.Rd}:
  Gt.STR.bs(H2.AZ(d, ZW(z, I, N)), p, n, out, pos, crc, cnt, total, eof, s, TOKT(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), HS(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), hs)

# Exported: ISIZE agrees, the CRC32 does not: RBadCrc
def TS.bc(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool}, +hs: {U32.is_eq(s, cnt) == True{} : Bool}, +hcc: {U32.is_eq(c, crc) == False{} : Bool}) -> {Gt.T0(H2.AZ(d, ZW(z, I, N)), p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}} : Rr.Rd}:
  Gt.STR.bc(H2.AZ(d, ZW(z, I, N)), p, n, out, pos, crc, cnt, total, eof, s, c, TOKT(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), HS(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), hs, HC(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, c, s, tl, hY, out, pos, crc, cnt, total, eof, h8), hcc)

# Exported: before the input's end, the trailer not all in the window: RIn,
# unmoved
def TS.in(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, -a: Array<U32>, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == True{} : Bool}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32) -> {Gt.T0(a, p, n, out, pos, crc, cnt, total, False{}) == Rr.Rd{Rr.at_byte(a, p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, False{}, Rr.RIn{}} : Rr.Rd}:
  +hp8 = TS.p8(d, h2, N, P, hW, hP, p, hp)
  +hl = ULE((p + 8 : U32), n, Nat.add(P, 8n), N, hp8, hn, True{}, h8)
  Gt.STR.in(a, p, n, out, pos, crc, cnt, total, False{}, Equal.cong(Bool, Bool, b => Bool.and(b, U32.is_le(p, (p + 8 : U32))), U32.is_le((p + 8 : U32), n), False{}, hl))
