# The CRC of a byte list (Crc32.list, the register fold Crc32.list_go)
# against pure over the list packed into an array: PMA reads the packed
# bytes in order from any position, EXT is LAWS.bend's packed (from the
# first byte, any prior) on fast, which crcf's FASTA turns into the fold
# over the packed tree, and SEG the same after any bytes (LAWS.bend's
# segment). APP is LAWS.bend's append (the fold over an append).
import Base
import ../../proof-kit/array.bend as Arr
import ../../byte-words/lists.bend as BL
import ./crc.bend as Crc
import ./crcj.bend as Cj
import ../crc32.bend as Crc32
import ../../proof-kit/divmod.bend as DM
import ./crcf.bend as F
import ../../proof-kit/gget.bend as G
import ./crcl.bend as L
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../byte-words/words.bend as Words

# the CRC register over a byte list, each byte masked: crc32.bend's list_go
def clm(+c: U32, xs: List<&2, U32>) -> U32:
  Crc32.list_go(xs, c)

# the same, unmasked
def cl.go(xs: List<&2, U32>, +c: U32) -> U32:
  match xs:
    case Nil{}:
      c
    case Con{x, t}:
      cl.go(t, Crc32.byte(c, x))

def cl(+c: U32, xs: List<&2, U32>) -> U32:
  cl.go(xs, c)

def CLB(xs: List<&2, U32>, +c: U32) -> {cl(c, BL.bytes(xs)) == clm(c, xs) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      CLB(t, Crc32.byte(c, U32.and(x, 255)))

# n bytes of zs from i
def sub.go(n: Nat, +zs: List<&2, U32>, +i: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{Lk.at(zs, i), sub.go(k, zs, 1n+i)}

def sub(+zs: List<&2, U32>, +i: Nat, n: Nat) -> List<&2, U32>:
  sub.go(n, zs, i)

def SUBC(n: Nat, +z: U32, +t: List<&2, U32>, +i: Nat) -> {sub(Con{z, t}, 1n+i, n) == sub(t, i, n) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{Lk.at(t, i), l}, sub(Con{z, t}, 2n+i, k), sub(t, 1n+i, k), SUBC(k, z, t, 1n+i))

def SUBB(zs: List<&2, U32>) -> {sub(zs, 0n, Pk.lenn(zs)) == BL.bytes(zs) : List<&2, U32>}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +t}:
      Equal.trans(List<&2, U32>, Con{U32.and(z, 255), sub(Con{z, t}, 1n, Pk.lenn(t))}, Con{U32.and(z, 255), sub(t, 0n, Pk.lenn(t))}, Con{U32.and(z, 255), BL.bytes(t)},
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(z, 255), l}, sub(Con{z, t}, 1n, Pk.lenn(t)), sub(t, 0n, Pk.lenn(t)), SUBC(Pk.lenn(t), z, t, 0n)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(z, 255), l}, sub(t, 0n, Pk.lenn(t)), BL.bytes(t), SUBB(t)))

def snd(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# pm's byte at j is the packed byte at j
def PBL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {L.pB(t, j) == Pk.M.byte(d, t, P) : U32}:
  -A = Array<U32> & U32
  +q = (j >> 2n : U32)
  +sh = ((j .&. 3) << 3n : U32)
  +ba = Equal.cong(A, A, r => Words.wb_of(r, sh), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.D.bt.get(t, q)), G.gget(t, q))
  +e = Equal.trans(A, (Arr.AR.toArr(t), L.pB(t, j)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), Equal.sym(A, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), L.pB(t, j)), ba), Lk.bt(d, hd, t, h, j, P, hj, hb))
  Equal.cong(A, U32, r => snd(r), (Arr.AR.toArr(t), L.pB(t, j)), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), e)

# n steps of pm over zs reversed onto acc, from position lenn(acc) + i,
# fold zs's bytes from i
def PMA(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zs: List<&2, U32>, +acc: List<&2, U32>, +c: U32, +j: U32, +i: Nat, +P: Nat,
    +hP: {Nat.add(Pk.lenn(acc), i) == P : Nat}, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, n), Lk.Bd(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zs, acc)), Lk.Bd(d)) == True{} : Bool})
    -> {Crc.m2.c(L.pm(n, Pk.packr(d, Lk.rev_onto(zs, acc)), Crc.mm(c, j))) == cl(c, sub(zs, i, n)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      +rs = Lk.rev_onto(zs, acc)
      +t = Pk.packr(d, rs)
      +Bd = Lk.Bd(d)
      +hPb = Arr.BP.le.lt.trans(P, Nat.add(P, 1n+k), Bd, DM.nlt_add(P, 1n+k), hb)
      +e1 = PBL(d, hd, t, Pk.packr.perf(d, rs), j, P, hj, hPb)
      +e2 = Pk.Read(d, rs, P, Pk.q4.lt(P, Arr.AR.P2(d), hPb), hl)
      +e3 = Equal.trans(U32, Pk.Sp(rs, P), Pk.Sp(rs, Nat.add(Pk.lenn(acc), i)), Lk.at(zs, i), Equal.cong(Nat, U32, z => Pk.Sp(rs, z), P, Nat.add(Pk.lenn(acc), i), Equal.sym(Nat, Nat.add(Pk.lenn(acc), i), P, hP)), Lk.at.ro(zs, acc, i))
      +eb = Equal.trans(U32, L.pB(t, j), Pk.M.byte(d, t, P), Lk.at(zs, i), e1, Equal.trans(U32, Pk.M.byte(d, t, P), Pk.Sp(rs, P), Lk.at(zs, i), e2, e3))
      +x = Lk.at(zs, i)
      +eA = F.ADDS(P, k)
      +h1n = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 1n+k), 1n+P), Nat.is_lt(1n+Nat.add(P, k), 1n+P), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), Nat.add(P, 1n+k), 1n+Nat.add(P, k), eA), DM.nlt_add(P, k))
      +h1P = Arr.BP.le.lt.trans(1n+P, Nat.add(P, 1n+k), Bd, h1n, hb)
      +hj1 = Lk.succ.ok(d, h2, j, P, hj, h1P)
      +hP1 = Equal.trans(Nat, Nat.add(Pk.lenn(acc), 1n+i), 1n+Nat.add(Pk.lenn(acc), i), 1n+P, F.ADDS(Pk.lenn(acc), i), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Pk.lenn(acc), i), P, hP))
      +hb1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(P, k), Bd), Nat.is_lt(Nat.add(P, 1n+k), Bd), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bd), 1n+Nat.add(P, k), Nat.add(P, 1n+k), Equal.sym(Nat, Nat.add(P, 1n+k), 1n+Nat.add(P, k), eA)), hb)
      +ih = PMA(k, d, hd, h2, zs, acc, Crc32.byte(c, x), (j + 1 : U32), 1n+i, 1n+P, hP1, hj1, hb1, hl)
      Equal.trans(U32, Crc.m2.c(L.pm(k, t, Crc.mm(Crc32.byte(c, L.pB(t, j)), (j + 1 : U32)))), Crc.m2.c(L.pm(k, t, Crc.mm(Crc32.byte(c, x), (j + 1 : U32)))), cl(c, sub(zs, i, 1n+k)),
        Equal.cong(U32, U32, z => Crc.m2.c(L.pm(k, t, Crc.mm(Crc32.byte(c, z), (j + 1 : U32)))), L.pB(t, j), x, eb),
        ih)

# a word-aligned position
def al(+u: Word(30n)) -> U32:
  U32{WCon{False{}, WCon{False{}, u}}}

# 32768.s two low bits are clear
def tl2(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      match w:
        case WCon{a, w1}:
          match w1:
            case WCon{b, t}:
              t

# list is clm between the finishing xors
def LST(+p: U32, +xs: List<&2, U32>) -> {U32.xor(clm(U32.xor(p, 4294967295), xs), 4294967295) == Crc32.list(p, xs) : U32}:
  {==}

# BL.len of a list that fits in Bd(d) bytes is its length
def LN(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(BL.len(xs)) == Pk.lenn(xs) : Nat}:
  +hr = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)), Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(k, Lk.Bd(d)), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.ro.len0(xs)), hb)
  Equal.trans(Nat, U32.to_nat(BL.len(xs)), U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(xs),
    Equal.cong(U32, Nat, u => U32.to_nat(u), BL.len(xs), Lk.posn(xs, 0), Lk.lg.eq(xs, 0)),
    Equal.trans(Nat, U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.posn.ok(d, h2, xs, [], 0, {==}, hr), Lk.ro.len0(xs)))

# fast over the bytes A packed at depth E, from the first byte, n of them,
# after prior: list(prior, A)
def EXT(+E: Nat, +hd: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +A: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(A) : Nat}, +hb: {Nat.is_lt(Pk.lenn(A), Lk.Bd(E)) == True{} : Bool}, +prior: U32)
    -> {Crc32.fast(Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, []))), 0, n, prior) == (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, []))), Crc32.list(prior, A)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  +t = Pk.packr(E, Lk.rev_onto(A, []))
  +cc = U32.xor(prior, 4294967295)
  +S = al(Word.zero(30n))
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(A, [])), Lk.Bd(E)), Nat.is_lt(Nat.add(Pk.lenn(A), 0n), Lk.Bd(E)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(E)), Pk.lenn(Lk.rev_onto(A, [])), Nat.add(Pk.lenn(A), 0n), Lk.ro.len(A, [])),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(A), 0n), Lk.Bd(E)), Nat.is_lt(Pk.lenn(A), Lk.Bd(E)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(E)), Nat.add(Pk.lenn(A), 0n), Pk.lenn(A), F.ADD0(Pk.lenn(A))), hb))
  +pma = PMA(Pk.lenn(A), E, hd, h2, A, [], cc, S, 0n, 0n, {==}, {==}, hb, hl)
  +V0 = U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(cc, S))), 4294967295)
  +V1 = U32.xor(Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), 4294967295)
  +V2 = U32.xor(cl(cc, sub(A, 0n, Pk.lenn(A))), 4294967295)
  +V3 = U32.xor(cl(cc, BL.bytes(A)), 4294967295)
  +V4 = U32.xor(clm(cc, A), 4294967295)
  +ev = Equal.trans(U32, Crc.CV(t, S, n, prior), V0, V4, F.FASTA(t, Word.zero(30n), n, prior),
    Equal.trans(U32, V0, V1, V4, Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t, Crc.mm(cc, S))), 4294967295), U32.to_nat(n), Pk.lenn(A), hn),
      Equal.trans(U32, V1, V2, V4, Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), cl(cc, sub(A, 0n, Pk.lenn(A))), pma),
        Equal.trans(U32, V2, V3, V4, Equal.cong(List<&2, U32>, U32, z => U32.xor(cl(cc, z), 4294967295), sub(A, 0n, Pk.lenn(A)), BL.bytes(A), SUBB(A)),
          Equal.cong(U32, U32, z => U32.xor(z, 4294967295), cl(cc, BL.bytes(A)), clm(cc, A), CLB(A, cc))))))
  +V5 = Crc32.list(prior, A)
  Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, prior), (Arr.AR.toArr(t), V4), (Arr.AR.toArr(t), V5),
    Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, prior), (Arr.AR.toArr(t), Crc.CV(t, S, n, prior)), (Arr.AR.toArr(t), V4), Cj.fast.ok(t, S, n, prior), Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), Crc.CV(t, S, n, prior), V4, ev)),
    Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), V4, V5, LST(prior, A)))

# EXT after any bytes: fast over the bytes A that follow the bytes acc
# (held most recent first, as packr takes them), packed at depth E, from
# the word-aligned position |acc|, n = |A| of them, after prior:
# list(prior, A)
def SEG(+E: Nat, +hd: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +acc: List<&2, U32>, +A: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(A)), Lk.Bd(E)) == True{} : Bool}, +u: Word(30n), +hs: {U32.to_nat(U32{WCon{False{}, WCon{False{}, u}}}) == Pk.lenn(acc) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(A) : Nat}, +prior: U32)
    -> {Crc32.fast(Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, acc))), Crc32.list(prior, A)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  +t = Pk.packr(E, Lk.rev_onto(A, acc))
  +cc = U32.xor(prior, 4294967295)
  +S = al(u)
  +Bd = Lk.Bd(E)
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(A, acc)), Bd), Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(A)), Bd), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bd), Pk.lenn(Lk.rev_onto(A, acc)), Nat.add(Pk.lenn(acc), Pk.lenn(A)),
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(A, acc)), Nat.add(Pk.lenn(A), Pk.lenn(acc)), Nat.add(Pk.lenn(acc), Pk.lenn(A)), Lk.ro.len(A, acc), Arr.C4.Nat.add_comm(Pk.lenn(A), Pk.lenn(acc)))),
    hb)
  +pma = PMA(Pk.lenn(A), E, hd, h2, A, acc, cc, S, 0n, Pk.lenn(acc), F.ADD0(Pk.lenn(acc)), hs, hb, hl)
  +V0 = U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(cc, S))), 4294967295)
  +V1 = U32.xor(Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), 4294967295)
  +V2 = U32.xor(cl(cc, sub(A, 0n, Pk.lenn(A))), 4294967295)
  +V3 = U32.xor(cl(cc, BL.bytes(A)), 4294967295)
  +V4 = U32.xor(clm(cc, A), 4294967295)
  +ev = Equal.trans(U32, Crc.CV(t, S, n, prior), V0, V4, F.FASTA(t, u, n, prior),
    Equal.trans(U32, V0, V1, V4, Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t, Crc.mm(cc, S))), 4294967295), U32.to_nat(n), Pk.lenn(A), hn),
      Equal.trans(U32, V1, V2, V4, Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), cl(cc, sub(A, 0n, Pk.lenn(A))), pma),
        Equal.trans(U32, V2, V3, V4, Equal.cong(List<&2, U32>, U32, z => U32.xor(cl(cc, z), 4294967295), sub(A, 0n, Pk.lenn(A)), BL.bytes(A), SUBB(A)),
          Equal.cong(U32, U32, z => U32.xor(z, 4294967295), cl(cc, BL.bytes(A)), clm(cc, A), CLB(A, cc))))))
  +V5 = Crc32.list(prior, A)
  Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, prior), (Arr.AR.toArr(t), V4), (Arr.AR.toArr(t), V5),
    Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, prior), (Arr.AR.toArr(t), Crc.CV(t, S, n, prior)), (Arr.AR.toArr(t), V4), Cj.fast.ok(t, S, n, prior), Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), Crc.CV(t, S, n, prior), V4, ev)),
    Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), V4, V5, LST(prior, A)))

# The CRC of an append
# --------------------

# the register over xs then ys is the register over ys from xs's
def LGA(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) -> {Crc32.list_go(List.append(&2, U32, xs, ys), c) == Crc32.list_go(ys, Crc32.list_go(xs, c)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      LGA(t, ys, Crc32.byte(c, U32.and(x, 255)))

# the finishing xor undone
def XX(+x: U32) -> {U32.xor(U32.xor(x, 4294967295), 4294967295) == x : U32}:
  Equal.trans(U32, U32.xor(U32.xor(x, 4294967295), 4294967295), U32.xor(x, U32.xor(4294967295, 4294967295)), x, L.u.xa(x, 4294967295, 4294967295), L.u.x0(x))

# list over xs then ys is list over ys after xs's CRC
def APP(+prior: U32, +xs: List<&2, U32>, +ys: List<&2, U32>) -> {Crc32.list(prior, List.append(&2, U32, xs, ys)) == Crc32.list(Crc32.list(prior, xs), ys) : U32}:
  +cc = U32.xor(prior, 4294967295)
  +g = Crc32.list_go(xs, cc)
  Equal.trans(U32, U32.xor(Crc32.list_go(List.append(&2, U32, xs, ys), cc), 4294967295), U32.xor(Crc32.list_go(ys, g), 4294967295), U32.xor(Crc32.list_go(ys, U32.xor(U32.xor(g, 4294967295), 4294967295)), 4294967295),
    Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc32.list_go(List.append(&2, U32, xs, ys), cc), Crc32.list_go(ys, g), LGA(xs, ys, cc)),
    Equal.cong(U32, U32, z => U32.xor(Crc32.list_go(ys, z), 4294967295), g, U32.xor(U32.xor(g, 4294967295), 4294967295), Equal.sym(U32, U32.xor(U32.xor(g, 4294967295), 4294967295), g, XX(g))))
