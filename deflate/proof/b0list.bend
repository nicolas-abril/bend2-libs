# Batch Y, part (b), list facts (PROOF-PLAN.md, "Batch Y"): batch_parts
# packs cat_bytes(d, b), the dictionary then the batch; with rs its reversal
# (the packed list, last byte first), LD = |d| and LB = |b|: LD + LB = |rs|,
# bytes 0 .. LD - 1 of rs are d's, and the stored blocks' bytes LD .. LD +
# LB - 1 onto d's bytes are the bytes of d ++ b (most recent first).
# pb.ro / ro.ro / ro.cat / SLD are bbytes.bend's (branch proof/batch).
import Base
import ./stream.bend as St
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./concat.bend as Cn
import ./chunks2.bend as C2
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./top0.bend as T0
import ../roundtrip.bend as R

# push_bytes is rev_onto
def pb.ro(+xs: List<&2, U32>, +h: List<&2, U32>) -> {R.push_bytes(xs, h) == Lk.rev_onto(xs, h) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pb.ro(t, Con{x, h})

def ro.ro(+p: List<&2, U32>, +b: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(p, b), acc) == Lk.rev_onto(b, Cn.lapp(p, acc)) : List<&2, U32>}:
  match p:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      ro.ro(t, Con{x, b}, acc)

# Exported: the packed list of cat_bytes(d, b) is b's reversal onto d's
def ro.cat(+d: List<&2, U32>, +b: List<&2, U32>) -> {Lk.rev_onto(R.cat_bytes(d, b), []) == Lk.rev_onto(b, Lk.rev_onto(d, [])) : List<&2, U32>}:
  +e1 = Equal.trans(List<&2, U32>, R.cat_bytes(d, b), R.push_bytes(Lk.rev_onto(d, []), b), Lk.rev_onto(Lk.rev_onto(d, []), b), Equal.cong(List<&2, U32>, List<&2, U32>, z => R.push_bytes(z, b), R.push_bytes(d, []), Lk.rev_onto(d, []), pb.ro(d, [])), pb.ro(Lk.rev_onto(d, []), b))
  Equal.trans(List<&2, U32>, Lk.rev_onto(R.cat_bytes(d, b), []), Lk.rev_onto(Lk.rev_onto(Lk.rev_onto(d, []), b), []), Lk.rev_onto(b, Lk.rev_onto(d, [])),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, []), R.cat_bytes(d, b), Lk.rev_onto(Lk.rev_onto(d, []), b), e1),
    Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(Lk.rev_onto(d, []), b), []), Lk.rev_onto(b, Cn.lapp(Lk.rev_onto(d, []), [])), Lk.rev_onto(b, Lk.rev_onto(d, [])), ro.ro(Lk.rev_onto(d, []), b, []),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(b, z), Cn.lapp(Lk.rev_onto(d, []), []), Lk.rev_onto(d, []), Cn.lapp.nil(Lk.rev_onto(d, [])))))

# positions below |r0| do not see what was pushed onto r0
def SLD(+b: List<&2, U32>, +r0: List<&2, U32>, +k: Nat, +acc: List<&2, U32>, +hk: {Nat.is_lt(k, 1n+Pk.lenn(r0)) == True{} : Bool}) -> {Lk.SL(Lk.rev_onto(b, r0), k, acc) == Lk.SL(r0, k, acc) : List<&2, U32>}:
  match b:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, Lk.SL(Lk.rev_onto(t, Con{x, r0}), k, acc), Lk.SL(Con{x, r0}, k, acc), Lk.SL(r0, k, acc),
        SLD(t, Con{x, r0}, k, acc, Arr.V.Lt.succ(k, 1n+Pk.lenn(r0), hk)), Lk.SC(x, r0, k, acc, hk))

# Lengths
# -------

def len.ro(+xs: List<&2, U32>, +acc: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, acc)) == Nat.add(Pk.lenn(xs), Pk.lenn(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{x, acc})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(acc)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(acc)), len.ro(t, Con{x, acc}), Arr.C4.Nat.add_succ(Pk.lenn(t), Pk.lenn(acc)))

def len.r0(+xs: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, [])) == Pk.lenn(xs) : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(xs), 0n), Pk.lenn(xs), len.ro(xs, []), Arr.C4.Nat.add_zero(Pk.lenn(xs)))

# Exported: |d| + |b| = |d ++ b|
def len.cat(+d: List<&2, U32>, +b: List<&2, U32>) -> {Nat.add(Pk.lenn(Lk.rev_onto(d, [])), Pk.lenn(Lk.rev_onto(b, []))) == Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])) : Nat}:
  +LD = Pk.lenn(Lk.rev_onto(d, []))
  +e1 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), Pk.lenn(Lk.rev_onto(b, Lk.rev_onto(d, []))), Nat.add(Pk.lenn(b), LD),
    Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(R.cat_bytes(d, b), []), Lk.rev_onto(b, Lk.rev_onto(d, [])), ro.cat(d, b)), len.ro(b, Lk.rev_onto(d, [])))
  +e2 = Equal.trans(Nat, Nat.add(LD, Pk.lenn(Lk.rev_onto(b, []))), Nat.add(LD, Pk.lenn(b)), Nat.add(Pk.lenn(b), LD),
    Equal.cong(Nat, Nat, z => Nat.add(LD, z), Pk.lenn(Lk.rev_onto(b, [])), Pk.lenn(b), len.r0(b)), Arr.C4.Nat.add_comm(LD, Pk.lenn(b)))
  Equal.trans(Nat, Nat.add(LD, Pk.lenn(Lk.rev_onto(b, []))), Nat.add(Pk.lenn(b), LD), Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), e2,
    Equal.sym(Nat, Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), Nat.add(Pk.lenn(b), LD), e1))

def ld.le(+d: List<&2, U32>, +b: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(d, [])), 1n+Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), []))) == True{} : Bool}:
  C2.le.rwb(Pk.lenn(Lk.rev_onto(d, [])), Nat.add(Pk.lenn(Lk.rev_onto(d, [])), Pk.lenn(Lk.rev_onto(b, []))), Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), len.cat(d, b), C2.le.addr(Pk.lenn(Lk.rev_onto(d, [])), Pk.lenn(Lk.rev_onto(b, []))))

def lb.le(+d: List<&2, U32>, +b: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(b, [])), 1n+Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), []))) == True{} : Bool}:
  C2.le.rwb(Pk.lenn(Lk.rev_onto(b, [])), Nat.add(Pk.lenn(Lk.rev_onto(d, [])), Pk.lenn(Lk.rev_onto(b, []))), Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), len.cat(d, b), C2.le.addl(Pk.lenn(Lk.rev_onto(d, [])), Pk.lenn(Lk.rev_onto(b, []))))

# below 2^24 is below Bd(23)
def bd23(+L: Nat, +h: {Nat.is_lt(L, 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(L, Lk.Bd(23n)) == True{} : Bool}:
  Lk.lt.bd(23n, L, Equal.trans(Bool, Nat.is_lt(L, 1n+Arr.AR.P2(1n+23n)), Nat.is_lt(L, 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(L, 1n+Arr.AR.P2(e)), 1n+23n, 24n, {==}), h))

def le.bd(+X: Nat, +L: Nat, +hX: {Nat.is_lt(X, 1n+L) == True{} : Bool}, +h: {Nat.is_lt(L, 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(X, Lk.Bd(23n)) == True{} : Bool}:
  bd23(X, C2.le.trans(X, L, Arr.AR.P2(24n), hX, h))

# R.len as the length
def eLen(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}) -> {U32.to_nat(R.len(xs)) == Pk.lenn(Lk.rev_onto(xs, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(R.len(xs)), U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), Equal.cong(U32, Nat, z => U32.to_nat(z), R.len_go(xs, 0), Lk.posn(xs, 0), T0.lg.posn(xs, 0)), Lk.posn.ok(23n, {==}, xs, [], 0, {==}, hb))

# Exported: len(d) and len(b) as lengths, under the batch bound
def eD(+d: List<&2, U32>, +b: List<&2, U32>, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat(R.len(d)) == Pk.lenn(Lk.rev_onto(d, [])) : Nat}:
  eLen(d, le.bd(Pk.lenn(Lk.rev_onto(d, [])), Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), ld.le(d, b), hb24))

def eB(+d: List<&2, U32>, +b: List<&2, U32>, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat(R.len(b)) == Pk.lenn(Lk.rev_onto(b, [])) : Nat}:
  eLen(b, le.bd(Pk.lenn(Lk.rev_onto(b, [])), Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), lb.le(d, b), hb24))

# Bytes
# -----

# Exported: bytes 0 .. |d| - 1 of the packed list are d's
def sl.d(+d: List<&2, U32>, +b: List<&2, U32>) -> {L0.sl(Pk.lenn(Lk.rev_onto(d, [])), Lk.rev_onto(R.cat_bytes(d, b), []), 0n) == R.bytes(d) : List<&2, U32>}:
  +rs = Lk.rev_onto(R.cat_bytes(d, b), [])
  +r0 = Lk.rev_onto(d, [])
  +k = Pk.lenn(Lk.rev_onto(d, []))
  +e1 = Equal.trans(List<&2, U32>, L0.sl(k, rs, 0n), L0.sl(Nat.add(k, 0n), rs, 0n), Lk.SL(rs, k, []),
    Equal.cong(Nat, List<&2, U32>, z => L0.sl(z, rs, 0n), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k))),
    Equal.sym(List<&2, U32>, Lk.SL(rs, k, []), L0.sl(Nat.add(k, 0n), rs, 0n), L0l.slSL(k, 0n, rs)))
  +e2 = Equal.trans(List<&2, U32>, Lk.SL(rs, k, []), Lk.SL(Lk.rev_onto(b, r0), k, []), Lk.SL(r0, k, []),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.SL(z, k, []), rs, Lk.rev_onto(b, r0), ro.cat(d, b)), SLD(b, r0, k, [], C2.le.refl(k)))
  +e3 = Equal.trans(List<&2, U32>, Lk.SL(r0, k, []), Lk.RM(r0, []), R.bytes(d), Lk.SR(r0, []),
    Equal.trans(List<&2, U32>, Lk.RM(r0, []), Lk.bytes_onto(d, []), R.bytes(d), Lk.RO(d, [], []), Lk.bo(d)))
  Equal.trans(List<&2, U32>, L0.sl(k, rs, 0n), Lk.SL(rs, k, []), R.bytes(d), e1, Equal.trans(List<&2, U32>, Lk.SL(rs, k, []), Lk.SL(r0, k, []), R.bytes(d), e2, e3))

# Exported: b's stored bytes onto d's bytes are the bytes of d ++ b
def SEMD(+d: List<&2, U32>, +b: List<&2, U32>) -> {St.onto(L0.sl(Pk.lenn(Lk.rev_onto(b, [])), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))), St.onto(R.bytes(d), [])) == St.onto(R.bytes(R.cat_bytes(d, b)), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(R.cat_bytes(d, b), [])
  +LD = Pk.lenn(Lk.rev_onto(d, []))
  +LB = Pk.lenn(Lk.rev_onto(b, []))
  +a1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(L0.sl(LB, rs, LD), St.onto(z, [])), R.bytes(d), L0.sl(LD, rs, 0n), Equal.sym(List<&2, U32>, L0.sl(LD, rs, 0n), R.bytes(d), sl.d(d, b)))
  +a2 = Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(LB, rs, z), St.onto(L0.sl(LD, rs, 0n), [])), LD, Nat.add(LD, 0n), Equal.sym(Nat, Nat.add(LD, 0n), LD, Arr.C4.Nat.add_zero(LD)))
  +a3 = Equal.sym(List<&2, U32>, St.onto(L0.sl(Nat.add(LD, LB), rs, 0n), []), St.onto(L0.sl(LB, rs, Nat.add(LD, 0n)), St.onto(L0.sl(LD, rs, 0n), [])), L0.onto.split(LD, LB, rs, 0n, []))
  +a4 = Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, 0n), []), Nat.add(LD, LB), Pk.lenn(rs), len.cat(d, b))
  +a5 = Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(z, []), L0.sl(Pk.lenn(rs), rs, 0n), R.bytes(R.cat_bytes(d, b)), L0l.sl.bytes(R.cat_bytes(d, b)))
  Equal.trans(List<&2, U32>, St.onto(L0.sl(LB, rs, LD), St.onto(R.bytes(d), [])), St.onto(L0.sl(LB, rs, LD), St.onto(L0.sl(LD, rs, 0n), [])), St.onto(R.bytes(R.cat_bytes(d, b)), []), a1,
    Equal.trans(List<&2, U32>, St.onto(L0.sl(LB, rs, LD), St.onto(L0.sl(LD, rs, 0n), [])), St.onto(L0.sl(LB, rs, Nat.add(LD, 0n)), St.onto(L0.sl(LD, rs, 0n), [])), St.onto(R.bytes(R.cat_bytes(d, b)), []), a2,
      Equal.trans(List<&2, U32>, St.onto(L0.sl(LB, rs, Nat.add(LD, 0n)), St.onto(L0.sl(LD, rs, 0n), [])), St.onto(L0.sl(Nat.add(LD, LB), rs, 0n), []), St.onto(R.bytes(R.cat_bytes(d, b)), []), a3,
        Equal.trans(List<&2, U32>, St.onto(L0.sl(Nat.add(LD, LB), rs, 0n), []), St.onto(L0.sl(Pk.lenn(rs), rs, 0n), []), St.onto(R.bytes(R.cat_bytes(d, b)), []), a4, a5))))
