# A batch's input array (see PROOF-PLAN.md, Batch): batch_parts packs
# cat_bytes(d, b), the dictionary then the batch. Its packed tree read back:
# the bytes before len(d) are d's, most recent first.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./lzp.bend as P
import ./concat.bend as Cn
import ./stream.bend as St
import ./enhist.bend as Eh
import ./chunks2.bend as C2
import ../roundtrip.bend as R
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# push_bytes is rev_onto
def pb.ro(+xs: List<&2, U32>, +h: List<&2, U32>) -> {R.push_bytes(xs, h) == Lk.rev_onto(xs, h) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      pb.ro(t, Con{x, h})

# reversing a reversal onto b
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

# the older part of the list is no shorter
def len.ro(+b: List<&2, U32>, +r0: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(r0), 1n+Pk.lenn(Lk.rev_onto(b, r0))) == True{} : Bool}:
  match b:
    case Nil{}:
      Nt.le.refl(Pk.lenn(r0))
    case Con{+x, +t}:
      Nt.le.trans(Pk.lenn(r0), 1n+Pk.lenn(r0), Pk.lenn(Lk.rev_onto(t, Con{x, r0})), Nt.le.addl(1n, Pk.lenn(r0)), len.ro(t, Con{x, r0}))

# positions below |r0| do not see what was pushed onto r0
def SLD(+b: List<&2, U32>, +r0: List<&2, U32>, +k: Nat, +acc: List<&2, U32>, +hk: {Nat.is_lt(k, 1n+Pk.lenn(r0)) == True{} : Bool}) -> {Lk.SL(Lk.rev_onto(b, r0), k, acc) == Lk.SL(r0, k, acc) : List<&2, U32>}:
  match b:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, Lk.SL(Lk.rev_onto(t, Con{x, r0}), k, acc), Lk.SL(Con{x, r0}, k, acc), Lk.SL(r0, k, acc),
        SLD(t, Con{x, r0}, k, acc, Arr.V.Lt.succ(k, 1n+Pk.lenn(r0), hk)), Lk.SC(x, r0, k, acc, hk))

# Exported: the packed batch input's bytes before len(d) are d's, most recent first
def pre.dict(+d: List<&2, U32>, +b: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), Lk.Bd(23n)) == True{} : Bool}) -> {P.pre(23n, Pk.packr(23n, Lk.rev_onto(R.cat_bytes(d, b), [])), Pk.lenn(Lk.rev_onto(d, []))) == St.onto(BL.bytes(d), []) : List<&2, U32>}:
  +rs = Lk.rev_onto(R.cat_bytes(d, b), [])
  +r0 = Lk.rev_onto(d, [])
  +k = Pk.lenn(Lk.rev_onto(d, []))
  +T = Pk.packr(23n, Lk.rev_onto(R.cat_bytes(d, b), []))
  +ec = ro.cat(d, b)
  +lk = C2.le.rw(k, k, Pk.lenn(rs), {==}, Equal.trans(Bool, Nat.is_lt(k, 1n+Pk.lenn(rs)), Nat.is_lt(k, 1n+Pk.lenn(Lk.rev_onto(b, r0))), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(k, 1n+Pk.lenn(z)), rs, Lk.rev_onto(b, r0), ec), len.ro(b, r0)))
  +hk = Nt.le.trans(k, Pk.lenn(rs), Lk.Bd(23n), lk, C2.lt.le(Pk.lenn(rs), Lk.Bd(23n), hl))
  +e1 = Equal.trans(List<&2, U32>, P.pre(23n, T, k), Cn.lapp(P.pre(23n, T, k), []), St.onto(Lk.UL(23n, T, k, []), []), Equal.sym(List<&2, U32>, Cn.lapp(P.pre(23n, T, k), []), P.pre(23n, T, k), Cn.lapp.nil(P.pre(23n, T, k))),
    Equal.sym(List<&2, U32>, St.onto(Lk.UL(23n, T, k, []), []), Cn.lapp(P.pre(23n, T, k), []), Eh.pre.UL(k, 23n, T, [], [])))
  +e2 = Equal.trans(List<&2, U32>, Lk.UL(23n, T, k, []), Lk.SL(rs, k, []), BL.bytes(d), Lk.US(23n, rs, k, [], hk, hl),
    Equal.trans(List<&2, U32>, Lk.SL(rs, k, []), Lk.SL(Lk.rev_onto(b, r0), k, []), BL.bytes(d), Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.SL(z, k, []), rs, Lk.rev_onto(b, r0), ec),
      Equal.trans(List<&2, U32>, Lk.SL(Lk.rev_onto(b, r0), k, []), Lk.SL(r0, k, []), BL.bytes(d), SLD(b, r0, k, [], Nt.le.refl(k)),
        Equal.trans(List<&2, U32>, Lk.SL(r0, k, []), Lk.RM(r0, []), BL.bytes(d), Lk.SR(r0, []),
          Equal.trans(List<&2, U32>, Lk.RM(r0, []), Lk.bytes_onto(d, []), BL.bytes(d), Lk.RO(d, [], []), Lk.bo(d))))))
  Equal.trans(List<&2, U32>, P.pre(23n, T, k), St.onto(Lk.UL(23n, T, k, []), []), St.onto(BL.bytes(d), []), e1,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), Lk.UL(23n, T, k, []), BL.bytes(d), e2))
