# Level 0 at the top (PROOF-PLAN.md, "Top"): the stored blocks level 0
# writes are well formed, and the round trip holds at level 0. RT.gen is
# the law from any encoder's stream facts; L0LAW instantiates it.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./outbuf.bend as Ob
import ./chunks.bend as Ch
import ../../proof-kit/divmod.bend as DM
import ./writer.bend as Wr
import ./decoder.bend as Dc
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./topa.bend as Ta
import ./top.bend as Tp
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

def u.eq(+a: U32, +b: U32) -> {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == U32.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

def ueq.refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), U32.is_eq(x, x), u.eq(x, x)), Pk.eq.refl(U32.to_nat(x)))

def and.tt(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, c => Bool.and(c, b), a, True{}, ha), hb)

def sub.le(+a: Nat, +b: Nat) -> {Nat.is_lt(a, Nat.sub(a, b)) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Pk.lt.irrefl(x)
    case 1n+(+x) 1n+(+y):
      Lk.ge.s(x, Nat.sub(x, y), sub.le(x, y))

def padb.le(+c: Nat) -> {Nat.is_lt(8n, Wr.padb(c)) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+x):
      sub.le(8n, 1n+x)

def zp.le(+c: Nat) -> {Nat.is_lt(8n, S.blen(S.zeros(Wr.padb(c)))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(8n, S.blen(S.zeros(Wr.padb(c)))), Nat.is_lt(8n, Wr.padb(c)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(8n, z), S.blen(S.zeros(Wr.padb(c))), Wr.padb(c), RB.zeros.len(Wr.padb(c))), padb.le(c))

def lg.posn(+xs: List<&2, U32>, +p: U32) -> {BL.len_go(xs, p) == Lk.posn(xs, p) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      lg.posn(t, (p + 1 : U32))

def onto.ro(+bs: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(bs, h) == Lk.rev_onto(bs, h) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      onto.ro(t, Con{b, h})

def bytes.idem(+xs: List<&2, U32>) -> {BL.bytes(BL.bytes(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, Con{U32.and(U32.and(x, 255), 255), BL.bytes(BL.bytes(t))}, Con{U32.and(x, 255), BL.bytes(BL.bytes(t))}, Con{U32.and(x, 255), BL.bytes(t)},
        Equal.cong(U32, List<&2, U32>, w => Con{w, BL.bytes(BL.bytes(t))}, U32.and(U32.and(x, 255), 255), U32.and(x, 255), Ob.and255(U32.and(x, 255), Rd.mask.hi(x))),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(x, 255), l}, BL.bytes(BL.bytes(t)), BL.bytes(t), bytes.idem(t)))

def bytes.len(+xs: List<&2, U32>) -> {Pk.lenn(BL.bytes(xs)) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(BL.bytes(t)), Pk.lenn(t), bytes.len(t))

# the bytes of onto(bytes(xs), []) in order are bytes(xs)
def rm.bytes(+xs: List<&2, U32>) -> {Lk.RM(St.onto(BL.bytes(xs), []), []) == BL.bytes(xs) : List<&2, U32>}:
  +B = BL.bytes(xs)
  Equal.trans(List<&2, U32>, Lk.RM(St.onto(B, []), []), Lk.RM(Lk.rev_onto(B, []), []), BL.bytes(xs), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), St.onto(B, []), Lk.rev_onto(B, []), onto.ro(B, [])),
    Equal.trans(List<&2, U32>, Lk.RM(Lk.rev_onto(B, []), []), Lk.bytes_onto(B, []), BL.bytes(xs), Lk.RO(B, [], []),
      Equal.trans(List<&2, U32>, Lk.bytes_onto(B, []), BL.bytes(B), BL.bytes(xs), Lk.bo(B), bytes.idem(xs))))

# The round trip from an encoder's stream facts
# ---------------------------------------------
# For any level: if deflate_bytes(level, xs)'s bits are a well-formed
# nonempty stream fs (then anything), its bytes and 16 more fit the packed
# input, and fs decodes to xs's bytes, the round trip holds.

def RT.gen(+level: U32, +xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(R.deflate_bytes(level, xs)) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, xs), [])), 16n), Lk.Bd(23n)) == True{} : Bool}, +hsem: {St.sem(fs, []) == St.onto(BL.bytes(xs), []) : List<&2, U32>}) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  +RS = Lk.rev_onto(xs, [])
  +M = Pk.lenn(RS)
  +hM = Lk.SM(23n, {==}, {==}, {==}, xs, [], 0, {==}, ok, {==})
  +eS = Equal.trans(Nat, Pk.lenn(St.sem(fs, [])), Pk.lenn(St.onto(BL.bytes(xs), [])), M, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(fs, []), St.onto(BL.bytes(xs), []), hsem),
    Equal.trans(Nat, Pk.lenn(St.onto(BL.bytes(xs), [])), Nat.add(St.lenb(BL.bytes(xs)), 0n), M, Ta.onto.len(BL.bytes(xs), []),
      Equal.trans(Nat, Nat.add(St.lenb(BL.bytes(xs)), 0n), St.lenb(BL.bytes(xs)), M, Arr.C4.Nat.add_zero(St.lenb(BL.bytes(xs))),
        Equal.trans(Nat, St.lenb(BL.bytes(xs)), Pk.lenn(BL.bytes(xs)), M, Ta.lenb.lenn(BL.bytes(xs)),
          Equal.trans(Nat, Pk.lenn(BL.bytes(xs)), Pk.lenn(xs), M, bytes.len(xs), Equal.sym(Nat, M, Pk.lenn(xs), Lk.ro.len0(xs)))))))
  +hn = Equal.trans(Nat, U32.to_nat(BL.len(xs)), M, Pk.lenn(St.sem(fs, [])),
    Equal.trans(Nat, U32.to_nat(BL.len(xs)), U32.to_nat(Lk.posn(xs, 0)), M, Equal.cong(U32, Nat, w => U32.to_nat(w), BL.len(xs), Lk.posn(xs, 0), lg.posn(xs, 0)), Lk.posn.ok(23n, {==}, xs, [], 0, {==}, Lk.small.bd(xs, ok))),
    Equal.sym(Nat, Pk.lenn(St.sem(fs, [])), M, eS))
  +hN0 = Lk.M1024(23n, M, hM, {==})
  +hN = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Arr.AR.P2(1n+1n+23n)), Nat.is_lt(Nat.add(M, 1024n), 1n+Arr.AR.P2(1n+1n+23n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 1024n), 1n+Arr.AR.P2(1n+1n+23n)), Pk.lenn(St.sem(fs, [])), M, eS), hN0)
  +dt = Tp.DT(R.deflate_bytes(level, xs), fs, P, hz, hne, hw, hb, BL.len(xs), hn, 1n+1n+23n, {==}, hN)
  Equal.trans(List<&2, U32>, R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)), Lk.RM(St.sem(fs, []), []), BL.bytes(xs), dt,
    Equal.trans(List<&2, U32>, Lk.RM(St.sem(fs, []), []), Lk.RM(St.onto(BL.bytes(xs), []), []), BL.bytes(xs), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.RM(l, []), St.sem(fs, []), St.onto(BL.bytes(xs), []), hsem), rm.bytes(xs)))

# Level 0's blocks are well formed
# --------------------------------

# a segment's reads are bytes
def bok.sl(n: Nat, +rs: List<&2, U32>, +J: Nat) -> {Dc.bok(L0.sl(n, rs, J)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +B = Pk.Sp(rs, J)
      +e = Equal.trans(Bool, U32.is_eq(U32.and(B, 255), B), U32.is_eq(B, B), True{}, Equal.cong(U32, Bool, w => U32.is_eq(w, B), U32.and(B, 255), B, Ob.and255(B, Rd.Sp.hi(rs, J))), ueq.refl(B))
      and.tt(U32.is_eq(U32.and(B, 255), B), Dc.bok(L0.sl(p, rs, 1n+J)), e, bok.sl(p, rs, 1n+J))

# a U32 below 2^16 reads back from its 16 bits
def val16(+x: U32, +hz: {U32.shrn(x, 16n) == 0 : U32}) -> {S.val(S.bitsn(16n, x)) == U32.to_nat(x) : Nat}:
  Equal.trans(Nat, S.val(S.bitsn(16n, x)), S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), U32.to_nat(x),
    Equal.sym(Nat, S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), S.val(S.bitsn(16n, x)), RB.val.zeros(S.bitsn(16n, x), 16n)),
    Equal.trans(Nat, S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), S.val(S.bitsn(32n, x)), U32.to_nat(x),
      Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.app(S.bitsn(16n, x), S.zeros(16n)), S.bitsn(32n, x), Equal.sym(List<&2, Bool>, S.bitsn(Nat.add(16n, 16n), x), S.app(S.bitsn(16n, x), S.zeros(16n)), RB.hi(16n, 16n, x, hz))),
      RB.val.u32(x)))

# a stored block of at most 65535 bytes: its LEN field reads back
def okL(+x: U32, +rs: List<&2, U32>, +J: Nat, +hx: {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}) -> {Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(L0.sl(U32.to_nat(x), rs, J))))), St.lenb(L0.sl(U32.to_nat(x), rs, J))) == True{} : Bool}:
  +Lb = St.lenb(L0.sl(U32.to_nat(x), rs, J))
  +X = U32.to_nat(x)
  +e1 = Equal.cong(Nat, Bool, l => Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(l))), l), Lb, X, L0.lenb.sl(X, rs, J))
  +e2 = Equal.cong(U32, Bool, w => Nat.is_eq(S.val(S.bitsn(16n, w)), X), U32.from_nat(X), x, Nt.fn.tn(x))
  +e3 = Equal.cong(Nat, Bool, v => Nat.is_eq(v, X), S.val(S.bitsn(16n, x)), X, val16(x, L0l.sh16(x, hx)))
  Equal.trans(Bool, Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(Lb))), Lb), Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(X))), X), True{}, e1,
    Equal.trans(Bool, Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(X))), X), Nat.is_eq(S.val(S.bitsn(16n, x)), X), True{}, e2,
      Equal.trans(Bool, Nat.is_eq(S.val(S.bitsn(16n, x)), X), Nat.is_eq(X, X), True{}, e3, Pk.eq.refl(X))))

def pk.le(c: Bool, +W: Nat, +R: Nat, +ec: {Nat.is_lt(W, R) == c : Bool}) -> {Nat.is_lt(W, Bool.pick(Nat, c, W, R)) == False{} : Bool}:
  match c:
    case True{}:
      Pk.lt.irrefl(W)
    case False{}:
      ec

# a block's length is below 2^16
def bl16(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +k: U32, +cov: U32) -> {Nat.is_lt(U32.to_nat(L0l.blen(k, cov)), Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}:
  +y = (cov - k * 65535 : U32)
  +R = U32.to_nat(y)
  +e = L0l.pick.L(W, eW, y, R, {==})
  +g = Equal.trans(Bool, Nat.is_lt(W, U32.to_nat(L0l.blen(k, cov))), Nat.is_lt(W, Bool.pick(Nat, Nat.is_lt(W, R), W, R)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(W, z), U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, R), W, R), e), pk.le(Nat.is_lt(W, R), W, R, {==}))
  Arr.BP.le.lt.trans(U32.to_nat(L0l.blen(k, cov)), W, Arr.C4.Nat.up(16n, 1n), g, L0l.wup(W, eW))

def neq.k(+K: Nat, +p: Nat) -> {Nat.is_eq(K, Nat.add(K, 1n+p)) == False{} : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+(+j):
      neq.k(j, p)

# BFINAL (as K == Q) is set exactly on the last block
def BQ(p: Nat, +K: Nat, +Qn: Nat, +hpq: {Nat.add(K, p) == Qn : Nat}, +k: U32, +cov: U32, +count: U32, +rs: List<&2, U32>) -> {Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(L0l.fsl(p, k, cov, count, True{}, rs))) == True{} : Bool}:
  match p:
    case 0n:
      +e = Equal.trans(Nat, K, Nat.add(K, 0n), Qn, Equal.sym(Nat, Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K)), hpq)
      Equal.trans(Bool, Dc.beq(Nat.is_eq(K, Qn), True{}), Dc.beq(Nat.is_eq(K, K), True{}), True{}, Equal.cong(Nat, Bool, z => Dc.beq(Nat.is_eq(K, z), True{}), Qn, K, Equal.sym(Nat, K, Qn, e)), Equal.cong(Bool, Bool, c => Dc.beq(c, True{}), Nat.is_eq(K, K), True{}, Pk.eq.refl(K)))
    case 1n+(+q):
      +f = Equal.trans(Bool, Nat.is_eq(K, Qn), Nat.is_eq(K, Nat.add(K, 1n+q)), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(K, z), Qn, Nat.add(K, 1n+q), Equal.sym(Nat, Nat.add(K, 1n+q), Qn, hpq)), neq.k(K, q))
      Equal.cong(Bool, Bool, c => Dc.beq(c, False{}), Nat.is_eq(K, Qn), False{}, f)

def fin.eq(+k: U32, +K: Nat, +hk1: {U32.to_nat((k + 1 : U32)) == 1n+K : Nat}, +count: U32, +Qn: Nat, +hc: {U32.to_nat(count) == 1n+Qn : Nat}) -> {L0l.bfin(k, count, True{}) == Nat.is_eq(K, Qn) : Bool}:
  +k1 = (k + 1 : U32)
  Equal.trans(Bool, U32.is_eq(k1, count), Nat.is_eq(U32.to_nat(k1), U32.to_nat(count)), Nat.is_eq(K, Qn), Equal.sym(Bool, Nat.is_eq(U32.to_nat(k1), U32.to_nat(count)), U32.is_eq(k1, count), u.eq(k1, count)),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(k1), U32.to_nat(count)), Nat.is_eq(1n+K, U32.to_nat(count)), Nat.is_eq(K, Qn), Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(count)), U32.to_nat(k1), 1n+K, hk1),
      Equal.cong(Nat, Bool, z => Nat.is_eq(1n+K, z), U32.to_nat(count), 1n+Qn, hc)))

# one block of the loop, given the rest
def BLKW(+k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +Qn: Nat, +B: Nat, +hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hQB: {Nat.is_lt(Qn, B) == True{} : Bool}, +hKQ: {Nat.is_lt(Qn, K) == False{} : Bool}, +count: U32, +hc: {U32.to_nat(count) == 1n+Qn : Nat}, +cov: U32, +rs: List<&2, U32>, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +h: List<&2, U32>, +Qh: Nat, +r: List<&2, St.Fb>, +hbq: {Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(r)) == True{} : Bool}, +hr: {Dc.wfg(r, St.onto(L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(L0l.bj(k))), h), Qh) == True{} : Bool}) -> {Dc.wfg(Con{St.Fb{L0l.bfin(k, count, True{}), St.BS{L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(L0l.bj(k)))}}, r}, h, Qh) == True{} : Bool}:
  +bs = L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(L0l.bj(k)))
  +LEN = Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs))
  +hok = and.tt(Dc.bok(bs), LEN, bok.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(L0l.bj(k))), okL(L0l.blen(k, cov), rs, U32.to_nat(L0l.bj(k)), bl16(W, eW, k, cov)))
  +hkB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), B), Nat.is_lt(K, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), U32.to_nat(k), K, hK), Arr.BP.le.lt.trans(K, Qn, B, hKQ, hQB))
  +hk1 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), 1n+U32.to_nat(k), 1n+K, Ch.inc.ok(k, B, hB, hkB), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(k), K, hK))
  +ef = fin.eq(k, K, hk1, count, Qn, hc)
  +hbe = Equal.trans(Bool, Dc.beq(L0l.bfin(k, count, True{}), Dc.isnilF(r)), Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(r)), True{}, Equal.cong(Bool, Bool, c => Dc.beq(c, Dc.isnilF(r)), L0l.bfin(k, count, True{}), Nat.is_eq(K, Qn), ef), hbq)
  and.tt(Bool.and(Bool.and(Dc.bok(bs), LEN), True{}), Bool.and(Dc.beq(L0l.bfin(k, count, True{}), Dc.isnilF(r)), Dc.wfg(r, St.onto(bs, h), Qh)), and.tt(Bool.and(Dc.bok(bs), LEN), True{}, hok, {==}),
    and.tt(Dc.beq(L0l.bfin(k, count, True{}), Dc.isnilF(r)), Dc.wfg(r, St.onto(bs, h), Qh), hbe, hr))

# blocks k .. k + p of the loop, K + p = Q, count = Q + 1
def WF(p: Nat, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +Qn: Nat, +hpq: {Nat.add(K, p) == Qn : Nat}, +B: Nat, +hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hQB: {Nat.is_lt(Qn, B) == True{} : Bool}, +count: U32, +hc: {U32.to_nat(count) == 1n+Qn : Nat}, +cov: U32, +rs: List<&2, U32>, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +h: List<&2, U32>, +Qh: Nat) -> {Dc.wfg(L0l.fsl(1n+p, k, cov, count, True{}, rs), h, Qh) == True{} : Bool}:
  match p:
    case 0n:
      +hKQ = Equal.trans(Bool, Nat.is_lt(Qn, K), Nat.is_lt(Nat.add(K, 0n), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Qn, Nat.add(K, 0n), Equal.sym(Nat, Nat.add(K, 0n), Qn, hpq)), Arr.V.Ge.add(K, 0n))
      BLKW(k, K, hK, Qn, B, hB, hQB, hKQ, count, hc, cov, rs, W, eW, h, Qh, L0l.fsl(0n, (k + 1 : U32), cov, count, True{}, rs), BQ(0n, K, Qn, hpq, (k + 1 : U32), cov, count, rs), {==})
    case 1n+(+q):
      +hKQ = Equal.trans(Bool, Nat.is_lt(Qn, K), Nat.is_lt(Nat.add(K, 1n+q), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Qn, Nat.add(K, 1n+q), Equal.sym(Nat, Nat.add(K, 1n+q), Qn, hpq)), Arr.V.Ge.add(K, 1n+q))
      +hkB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), B), Nat.is_lt(K, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), U32.to_nat(k), K, hK), Arr.BP.le.lt.trans(K, Qn, B, hKQ, hQB))
      +hk1 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), 1n+U32.to_nat(k), 1n+K, Ch.inc.ok(k, B, hB, hkB), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(k), K, hK))
      +hpq2 = Equal.trans(Nat, 1n+Nat.add(K, q), Nat.add(K, 1n+q), Qn, Equal.sym(Nat, Nat.add(K, 1n+q), 1n+Nat.add(K, q), Arr.C4.Nat.add_succ(K, q)), hpq)
      +bs = L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(L0l.bj(k)))
      BLKW(k, K, hK, Qn, B, hB, hQB, hKQ, count, hc, cov, rs, W, eW, h, Qh, L0l.fsl(1n+q, (k + 1 : U32), cov, count, True{}, rs), BQ(1n+q, K, Qn, hpq, (k + 1 : U32), cov, count, rs),
        WF(q, (k + 1 : U32), 1n+K, hk1, Qn, hpq2, B, hB, hQB, count, hc, cov, rs, W, eW, St.onto(bs, h), Qh))

# Q W <= N = to_nat(cov), Q = cov / 65535
def QM(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +cov: U32) -> {Nat.is_lt(U32.to_nat(cov), Nat.mul(U32.to_nat((cov / 65535 : U32)), W)) == False{} : Bool}:
  +Mq = Nat.mul(U32.to_nat((cov / 65535 : U32)), W)
  +r = U32.to_nat((cov % 65535 : U32))
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(cov), Mq), Nat.is_lt(Nat.add(Mq, r), Mq), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Mq), U32.to_nat(cov), Nat.add(Mq, r), Equal.sym(Nat, Nat.add(Mq, r), U32.to_nat(cov), eD)), Arr.V.Ge.add(Mq, r))

# level 0's stream is well formed
def WF0.g(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {Dc.wfg(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), [], S.p2(15n)) == True{} : Bool}:
  +cov = Lk.posn(xs, 0)
  +Q = U32.to_nat((cov / 65535 : U32))
  +eN = Lk.posn.ok(23n, {==}, xs, [], 0, {==}, Lk.small.bd(xs, ok))
  +hNd = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cov), Lk.Bd(23n)), Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(23n)), U32.to_nat(cov), Pk.lenn(Lk.rev_onto(xs, [])), eN), Lk.small.bd(xs, ok))
  +hc = L0l.OUT.cnt1(W, eW, hW0, cov, 23n, {==}, hNd)
  +hMQ = Lk.ge.trans(U32.to_nat(cov), Nat.mul(Q, W), Q, QM(W, eW, cov), L0l.mle(Q, W, hW0))
  +hQB = Arr.BP.le.lt.trans(Q, U32.to_nat(cov), Lk.Bd(23n), hMQ, hNd)
  WF(Q, 0, 0n, {==}, Q, {==}, Lk.Bd(23n), Lk.Bd.lt(23n, {==}), hQB, (cov / 65535 + 1 : U32), hc, cov, Lk.rev_onto(xs, []), W, eW, [], S.p2(15n))

def WF0(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {Dc.wfg(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), [], S.p2(15n)) == True{} : Bool}:
  WF0.g(U32.to_nat(65535), {==}, L0l.c.pos65(), xs, ok)

# The round trip at level 0
# -------------------------

def allS.fsl(m: Nat, +k: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Ta.allS(L0l.fsl(m, k, cov, count, final, rs)) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      allS.fsl(p, (k + 1 : U32), cov, count, final, rs)

def ov.fsl(m: Nat, +k: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Ta.ov(L0l.fsl(m, k, cov, count, final, rs)) == Ta.f5(m) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 5n+z, Ta.ov(L0l.fsl(p, (k + 1 : U32), cov, count, final, rs)), Ta.f5(p), ov.fsl(p, (k + 1 : U32), cov, count, final, rs))

# the stored stream's bytes: 5 per block and the input's
def sbl0(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))) == Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), U32.to_nat(Lk.posn(xs, 0))) : Nat}:
  +M = U32.to_nat(Lk.posn(xs, 0))
  +hs = allS.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))
  +e1 = Ta.sbl.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), [], hs)
  +eL = Equal.trans(Nat, Pk.lenn(St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), [])), Pk.lenn(St.onto(L0.sl(M, Lk.rev_onto(xs, []), 0n), [])), M, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []), St.onto(L0.sl(M, Lk.rev_onto(xs, []), 0n), []), L0l.TOP.bytes(xs, ok)),
    Equal.trans(Nat, Pk.lenn(St.onto(L0.sl(M, Lk.rev_onto(xs, []), 0n), [])), Nat.add(St.lenb(L0.sl(M, Lk.rev_onto(xs, []), 0n)), 0n), M, Ta.onto.len(L0.sl(M, Lk.rev_onto(xs, []), 0n), []),
      Equal.trans(Nat, Nat.add(St.lenb(L0.sl(M, Lk.rev_onto(xs, []), 0n)), 0n), St.lenb(L0.sl(M, Lk.rev_onto(xs, []), 0n)), M, Arr.C4.Nat.add_zero(St.lenb(L0.sl(M, Lk.rev_onto(xs, []), 0n))), L0.lenb.sl(M, Lk.rev_onto(xs, []), 0n))))
  Equal.trans(Nat, Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Nat.add(Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), 0n), Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), M), Equal.sym(Nat, Nat.add(Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), 0n), Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Arr.C4.Nat.add_zero(Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))))),
    Equal.trans(Nat, Nat.add(Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), 0n), Nat.add(Ta.ov(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Pk.lenn(St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []))), Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), M), e1,
      Equal.trans(Nat, Nat.add(Ta.ov(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Pk.lenn(St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []))), Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), Pk.lenn(St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []))), Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), M),
        Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []))), Ta.ov(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), ov.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))),
        Equal.cong(Nat, Nat, z => Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), z), Pk.lenn(St.sem(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), [])), M, eL))))

# deflate_bytes(0, xs) and 16 more bytes fit the packed input
def HB0.g(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW28: {Nat.is_lt(W, 28n) == False{} : Bool}, +xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(0, xs), [])), 16n), Lk.Bd(23n)) == True{} : Bool}:
  +Z = R.deflate_bytes(0, xs)
  +M = U32.to_nat(Lk.posn(xs, 0))
  +F = Ta.f5(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)))
  +hs = allS.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))
  +g = Ta.ST.len(Z, L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}))))), L0l.TOP(xs, ok), hs, zp.le(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))
  +eS = sbl0(xs, ok)
  +eZ = Lk.ro.len0(Z)
  +h1 = Equal.trans(Bool, Nat.is_lt(6n+Nat.add(F, M), Pk.lenn(Lk.rev_onto(Z, []))), Nat.is_lt(1n+Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Pk.lenn(Z)), False{},
    Equal.trans(Bool, Nat.is_lt(6n+Nat.add(F, M), Pk.lenn(Lk.rev_onto(Z, []))), Nat.is_lt(6n+Nat.add(F, M), Pk.lenn(Z)), Nat.is_lt(1n+Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Pk.lenn(Z)),
      Equal.cong(Nat, Bool, w => Nat.is_lt(6n+Nat.add(F, M), w), Pk.lenn(Lk.rev_onto(Z, [])), Pk.lenn(Z), eZ),
      Equal.cong(Nat, Bool, w => Nat.is_lt(1n+w, Pk.lenn(Z)), Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), M), Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Equal.sym(Nat, Ta.sbl(L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Nat.add(Ta.f5(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32))), M), eS))),
    g)
  +eN = Lk.posn.ok(23n, {==}, xs, [], 0, {==}, Lk.small.bd(xs, ok))
  +h2 = Equal.trans(Bool, Nat.is_lt(M, 1n+Arr.AR.P2(1n+23n)), Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), 1n+Arr.AR.P2(1n+23n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(1n+23n)), M, Pk.lenn(Lk.rev_onto(xs, [])), eN), Lk.SM(23n, {==}, {==}, {==}, xs, [], 0, {==}, ok, {==}))
  +h3 = Ta.QB(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), W, hW28, M, QM(W, eW, Lk.posn(xs, 0)), Arr.AR.P2(1n+23n), h2, {==})
  Ta.GBd(23n, Pk.lenn(Lk.rev_onto(Z, [])), F, M, h1, h2, h3)

# The law at level 0
def L0LAW(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {R.inflate_bytes(R.deflate_bytes(0, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  RT.gen(0, xs, ok, L0l.fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(L0l.aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}))))), L0l.TOP(xs, ok), {==}, WF0(xs, ok), HB0.g(U32.to_nat(65535), {==}, {==}, xs, ok), L0l.TOP.sem.bytes(xs, ok))

# ... at any level equal to 0
def L0LAW.l(+level: U32, +hl: {level == 0 : U32}, +xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)), R.inflate_bytes(R.deflate_bytes(0, xs), BL.len(xs)), BL.bytes(xs),
    Equal.cong(U32, List<&2, U32>, v => R.inflate_bytes(R.deflate_bytes(v, xs), BL.len(xs)), level, 0, hl), L0LAW(xs, ok))
