# Bounds of the old name-only member head (Ustar.entry_head) that other
# proofs and the tool still use: digit counts (DLB, NDL, PK11), the pax
# records' length (SRL, RLB, RNR, NRB, EVs), the padding (PADL, PADW), the
# room of a packed archive (HL, HEND), and reading the trailer (RDE).
import Base
import ../../proof-kit/array.bend as Arr
import ../../byte-words/lists.bend as BL
import ./hx.bend as HX
import ./px.bend as PX
import ./tar5.bend as T5
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./tar1.bend as T1
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64

# Pax records
# -----------

# decs writes at most fuel digits
def DLB(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String) -> {Nat.is_lt(String.length(Ustar.decs(fuel, stop, v, tail)), 1n+Nat.add(fuel, String.length(tail))) == True{} : Bool}:
  match fuel, stop:
    case f, True{}:
      Nt.le.addl(f, String.length(tail))
    case 0n, False{}:
      Nt.le.refl(String.length(tail))
    case 1n+(+p), False{}:
      +X = String.length(Ustar.decs(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}))
      +TL = String.length(tail)
      Equal.trans(Bool, Nat.is_lt(X, 2n+Nat.add(p, TL)), Nat.is_lt(X, 1n+Nat.add(p, 1n+TL)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(X, 1n+z), 1n+Nat.add(p, TL), Nat.add(p, 1n+TL), Equal.sym(Nat, Nat.add(p, 1n+TL), 1n+Nat.add(p, TL), Arr.C4.Nat.add_succ(p, TL))),
        DLB(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}))

# ndigits is at most 10
def PK11(c: Bool, +a: U32, +b: U32, +ha: {Nat.is_lt(U32.to_nat(a), 11n) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 11n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.pick(c, a, b)), 11n) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def NDL(+v: U32) -> {Nat.is_lt(U32.to_nat(Ustar.ndigits(v)), 11n) == True{} : Bool}:
  PK11(U32.is_lt(v, 10), 1, Ustar.pick(U32.is_lt(v, 100), 2, Ustar.pick(U32.is_lt(v, 1000), 3, Ustar.pick(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))))))), {==}, PK11(U32.is_lt(v, 100), 2, Ustar.pick(U32.is_lt(v, 1000), 3, Ustar.pick(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10))))))), {==}, PK11(U32.is_lt(v, 1000), 3, Ustar.pick(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))))), {==}, PK11(U32.is_lt(v, 10000), 4, Ustar.pick(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10))))), {==}, PK11(U32.is_lt(v, 100000), 5, Ustar.pick(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)))), {==}, PK11(U32.is_lt(v, 1000000), 6, Ustar.pick(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10))), {==}, PK11(U32.is_lt(v, 10000000), 7, Ustar.pick(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10)), {==}, PK11(U32.is_lt(v, 100000000), 8, Ustar.pick(U32.is_lt(v, 1000000000), 9, 10), {==}, PK11(U32.is_lt(v, 1000000000), 9, 10, {==}, {==})))))))))

def SRL(+size: U64.U64) -> {Nat.is_lt(String.length(Ustar.size_record(size)), 100n) == True{} : Bool}:
  +d = Ustar.dec64(size)
  +l = Ustar.rec_len((Ustar.slen(d, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(l))
  +D = Ustar.decw(K, l, SNil{})
  +Tl = String.append(" size=", String.append(d, "\n"))
  +hD = Nt.lt.rw(String.length(D), K, 11n, Equal.trans(Nat, String.length(D), Nat.add(K, 0n), K, PX.len.w(K, l, SNil{}), Arr.C4.Nat.add_zero(K)), NDL(l))
  +hd1 = Nt.lt.rw(String.length(String.append(d, "\n")), Nat.add(String.length(d), 1n), 66n, T1.slen.app(d, "\n"), Nt.lt.add2(String.length(d), 65n, 1n, 1n, DLB(64n, False{}, size, SNil{}), {==}))
  +hT : {Nat.is_lt(String.length(Tl), 72n) == True{} : Bool} = hd1
  Nt.lt.rw(String.length(String.append(D, Tl)), Nat.add(String.length(D), String.length(Tl)), 100n, T1.slen.app(D, Tl), Nt.ltB(Nat.add(String.length(D), String.length(Tl)), 81n, 100n, Nt.lt.add2(String.length(D), 11n, String.length(Tl), 71n, hD, hT), {==}))

# ... under 8400 of them ...
def RLB.b(np: Bool, nb: Bool, +name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.pax_recs_if(np, nb, name, size)), 8400n) == True{} : Bool}:
  match np, nb:
    case True{}, False{}:
      Nt.lt.le(Lk.Bd(11n), String.length(Ustar.pax_record(name)), 8400n, PX.REC.el(name, hb), {==})
    case True{}, True{}:
      +P = String.length(Ustar.pax_record(name))
      +Q = String.length(Ustar.size_record(size))
      Nt.lt.rw(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Nat.add(P, Q), 8400n, T1.slen.app(Ustar.pax_record(name), Ustar.size_record(size)),
        Nt.lt.le(Nat.add(Lk.Bd(11n), 99n), Nat.add(P, Q), 8400n, Nt.lt.add2(P, Lk.Bd(11n), Q, 99n, PX.REC.el(name, hb), SRL(size)), {==}))
    case False{}, True{}:
      Nt.lt.le(100n, String.length(Ustar.size_record(size)), 8400n, SRL(size), {==})
    case False{}, False{}:
      {==}

def RLB(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(String.length(Ustar.pax_recs(name, size)), 8400n) == True{} : Bool}:
  RLB.b(Ustar.needs_pax(name), Ustar.big_size(size), name, size, hb)

# ... and counted right
def RNR(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0)) == String.length(Ustar.pax_recs(name, size)) : Nat}:
  +r = Ustar.pax_recs(name, size)
  +L = String.length(r)
  +h = Nt.lt.rw(Nat.add(L, 0n), L, Lk.Bd(12n), Arr.C4.Nat.add_zero(L), Nt.lt.le(8400n, L, Lk.Bd(12n), RLB(name, size, hb), {==}))
  Equal.trans(Nat, U32.to_nat(Ustar.slen(r, 0)), Nat.add(L, 0n), L, PX.SLNd(12n, {==}, r, 0, 0n, {==}, h), Arr.C4.Nat.add_zero(L))

def NRB(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0)), 8400n) == True{} : Bool}:
  Nt.lt.rw(U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0)), String.length(Ustar.pax_recs(name, size)), 8400n, RNR(name, size, hb), RLB(name, size, hb))

# The head's bytes
# ----------------

# Gzip's magic
# ------------

# Sizes
# -----

# padding is below 512, and a size with its padding is whole words
def PADL(+n: U64.U64) -> {Nat.is_lt(U32.to_nat(Ustar.padding(n)), 512n) == True{} : Bool}:
  HX.PDL(U64.low(n))

def PADW(+n: U64.U64) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}:
  match n:
    case U64.U64{+hi, +lo}:
      +H = U32.to_nat(hi)
      +L = U32.to_nat(lo)
      +P = U32.to_nat(Ustar.pad32(lo))
      +S0 = Nat.add(L, P)
      +S = Nat.add(Nat.add(U64.up(32n, H), L), P)
      +R = Nat.add(U64.up(30n, H), Pk.q4(S0))
      +DR = Nat.double(Nat.double(R))
      +eS = Equal.trans(Nat, S, Nat.add(U64.up(32n, H), S0), DR, Arr.C4.Nat.add_assoc(U64.up(32n, H), L, P),
        Equal.trans(Nat, Nat.add(U64.up(32n, H), S0), Nat.add(U64.up(32n, H), Nat.double(Nat.double(Pk.q4(S0)))), DR, Equal.cong(Nat, Nat, z => Nat.add(U64.up(32n, H), z), S0, Nat.double(Nat.double(Pk.q4(S0))), Equal.sym(Nat, Nat.double(Nat.double(Pk.q4(S0))), S0, T5.PADq(lo))),
          Equal.sym(Nat, DR, Nat.add(U64.up(32n, H), Nat.double(Nat.double(Pk.q4(S0)))), Nt.DDA(U64.up(30n, H), Pk.q4(S0)))))
      Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(S))), DR, S, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(S))), Nat.double(Nat.double(Pk.q4(DR))), DR, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Pk.q4(z))), S, DR, eS), Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), Pk.q4(DR), R, Pk.q4.c0(R))), Equal.sym(Nat, S, DR, eS))

def EVs(+name: String, +size: U64.U64, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat((1024 + Ustar.slen(Ustar.pax_recs(name, size), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)) : U32)) == Nat.add(Nat.add(1024n, U32.to_nat(Ustar.slen(Ustar.pax_recs(name, size), 0))), U32.to_nat(Ustar.pad32(Ustar.slen(Ustar.pax_recs(name, size), 0)))) : Nat}:
  +nr = Ustar.slen(Ustar.pax_recs(name, size), 0)
  +NR = U32.to_nat(nr)
  +PD = U32.to_nat(Ustar.pad32(nr))
  +g1 = Nt.add.le(1024n, NR, 1024n, 8399n, Nt.le.refl(1024n), NRB(name, size, hb))
  +g2 = Nt.add.le(Nat.add(1024n, NR), PD, 9423n, 511n, g1, HX.PDL(nr))
  +b2 = Nt.ltB(Nat.add(Nat.add(1024n, NR), PD), 9934n, Lk.Bd(12n), g2, {==})
  +b1 = Nt.ltB(Nat.add(1024n, NR), Nat.add(Nat.add(1024n, NR), PD), Lk.Bd(12n), Nt.le.addr(Nat.add(1024n, NR), PD), b2)
  +u1 = Lk.uadd(12n, {==}, 1024, nr, 1024n, NR, {==}, {==}, b1)
  Lk.uadd(12n, {==}, (1024 + nr : U32), Ustar.pad32(nr), Nat.add(1024n, NR), PD, u1, {==}, b2)

# The head's length
# -----------------

# Reading a member back
# ---------------------

# the packed list's length is within its bound
def HL(+xs: List<&2, U32>, +d: Nat, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)), Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.ro.len0(xs)), Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), room))

# H, written after pre in xs, ends within xs
def HEND(+pre: List<&2, U32>, +H: List<&2, U32>, +W: List<&2, U32>, +xs: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(H, W)) : List<&2, U32>}) -> {Nat.is_lt(Nat.add(Pk.lenn(pre), Pk.lenn(H)), 1n+Pk.lenn(xs)) == True{} : Bool}:
  +P = Pk.lenn(pre)
  +LH = Pk.lenn(H)
  +e = Equal.trans(Nat, Pk.lenn(xs), Nat.add(P, Pk.lenn(BL.app(H, W))), Nat.add(P, Nat.add(LH, Pk.lenn(W))), Lk.lenx(xs, pre, BL.app(H, W), hx), Equal.cong(Nat, Nat, z => Nat.add(P, z), Pk.lenn(BL.app(H, W)), Nat.add(LH, Pk.lenn(W)), Lk.lenn.app(H, W)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(P, LH), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(P, LH), 1n+Nat.add(P, Nat.add(LH, Pk.lenn(W)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, LH), 1n+z), Pk.lenn(xs), Nat.add(P, Nat.add(LH, Pk.lenn(W))), e), Nt.le.add3(P, LH, Pk.lenn(W)))

# the trailer reads as the archive's end
def RDE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +pre: List<&2, U32>, +hx: {xs == BL.app(pre, BL.zeros(1024n)) : List<&2, U32>},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool})
    -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  T5.HDR0(d, hd, h2, xs, HL(xs, d, room), pre, hx, off, hoff, q, hq, n, hn, room)

# The archive model
# -----------------
