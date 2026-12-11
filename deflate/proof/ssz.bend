# The stream's size for inputs of any size (LAWS.bend's stream_size):
# 2 |stream_bytes| <= 3 |all_bytes| + 183 batches, for any batches that fit
# (batches_fit: each at most 15237120 bytes, its U32 count exact), with no
# bound on their number or on the total.
# Each batch: bln3's BLEN.all (2 out <= 3 len(b) + Cb, any Cb > 182) at
# Cb = 183, from the batch's 2^24 room (HBF: bln3's HB24 with the count's
# exactness given instead of read off a total bound). The batches: stl1's
# EZ splits the stream at each batch (LEN), stl1's MB sums the bounds, and
# MBE counts them (stl2's CNT1/CNT2 without the 2^13 cap).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./stl1.bend as F
import ./stl2.bend as St2
import ./bln3.bend as B3
import ./bempty.bend as Be
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL
import ../batches.bend as Bt

# a batch that fits has room for its dictionary in 2^24 bytes
def HBF(+H: List<&2, U32>, +b: List<&2, U32>, +he: {Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)) == True{} : Bool}, +ok: {R.batch_ok(b) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +hle = Nt.nlt.le(U32.to_nat(BL.len(b)), U32.to_nat(15237120), B3.NOTT(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(BL.len(b))), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(BL.len(b)))), U32.is_le(BL.len(b), 15237120), True{}, Equal.sym(Bool, U32.is_le(BL.len(b), 15237120), Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(BL.len(b)))), Arr.BP.U.le(BL.len(b), 15237120)), ok)))
  +hb2 = Nt.le.rw(Pk.lenn(b), U32.to_nat(BL.len(b)), U32.to_nat(15237120), Equal.sym(Nat, U32.to_nat(BL.len(b)), Pk.lenn(b), Pk.eq.true(U32.to_nat(BL.len(b)), Pk.lenn(b), he)), hle)
  +es = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), Pk.lenn(R.cat_bytes(R.carry(H), b)), Nat.add(Pk.lenn(R.carry(H)), Pk.lenn(b)), Lk.ro.len0(R.cat_bytes(R.carry(H), b)), St2.LCB(R.carry(H), b))
  Nt.le.rw(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), Nat.add(Pk.lenn(R.carry(H)), Pk.lenn(b)), Arr.AR.P2(24n), es,
    Nt.le.trans(Nat.add(Pk.lenn(R.carry(H)), Pk.lenn(b)), Nat.add(32768n, U32.to_nat(15237120)), Arr.AR.P2(24n), Nt.add.le(Pk.lenn(R.carry(H)), Pk.lenn(b), 32768n, U32.to_nat(15237120), Be.carry.le(H), hb2), B3.c24()))

# a batch's bound (bln3's BLEN.all at Cb = 183), over catb
def BB(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +fin: Bool, +hb: {Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), []), []))), 1n+F.BG(b, 183n)) == True{} : Bool}:
  +he = St2.ANDL(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), hb)
  +ok = St2.ANDR(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), hb)
  %Lk.sb.cat(D.parts_list(R.batch_parts(level, R.carry(H), b, fin), [])) : {Nat.is_lt(Nat.double(Pk.lenn(_)), 1n+F.BG(b, 183n)) == True{} : Bool}
  B3.BLEN.all(level, U32.is_eq(level, 0), {==}, H, b, fin, HBF(H, b, he, ok), 183n, {==})

# the batches from history H: 2 |stream| <= MB (stl1's bound, Cb = 183)
def LEN(cl: List<&2, List<&2, U32>>, +level: U32, +H: List<&2, U32>, +fit: {Bt.batches_fit(Lk.up(cl)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Lk.up(cl), H, []), []))), 1n+F.MB(Lk.up(cl), 183n)) == True{} : Bool}:
  match cl:
    case Nil{}:
      {==}
    case Con{+b, r}:
      match r:
        case Nil{}:
          BB(level, H, b, True{}, St2.ANDL(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), True{}, fit))
        case Con{+c, +u}:
          +X = Lk.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), [])
          +hb = St2.ANDL(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(Con{c, Lk.up(u)}), fit)
          +hr = St2.ANDR(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(Con{c, Lk.up(u)}), fit)
          +hx = BB(level, H, b, False{}, hb)
          +hy = LEN(Con{c, u}, level, R.push_bytes(b, H), hr)
          +eS = Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Con{b, Con{c, Lk.up(u)}}, H, []), []), Lk.lapp(F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])), Lk.lapp(X, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])),
            F.EZ(level, b, c, Lk.up(u), H),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(z, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])), F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), X, Equal.sym(List<&2, U32>, X, F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), F.PA(R.batch_parts(level, R.carry(H), b, False{}), [], []))))
          +eD = Equal.trans(Nat, Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Con{b, Con{c, Lk.up(u)}}, H, []), []))), Nat.double(Pk.lenn(Lk.lapp(X, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))), Nat.add(Nat.double(Pk.lenn(X)), Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))),
            Equal.cong(List<&2, U32>, Nat, z => Nat.double(Pk.lenn(z)), Lk.catb(R.stream_parts(level, Con{b, Con{c, Lk.up(u)}}, H, []), []), Lk.lapp(X, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])), eS),
            Equal.trans(Nat, Nat.double(Pk.lenn(Lk.lapp(X, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))), Nat.double(Nat.add(Pk.lenn(X), Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))), Nat.add(Nat.double(Pk.lenn(X)), Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))),
              Equal.cong(Nat, Nat, k => Nat.double(k), Pk.lenn(Lk.lapp(X, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), []))), Nat.add(Pk.lenn(X), Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), []))), F.LL(X, Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), []))),
              Arr.C4.Nat.double_add(Pk.lenn(X), Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))))
          Nt.le.rw(Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Con{b, Con{c, Lk.up(u)}}, H, []), []))), Nat.add(Nat.double(Pk.lenn(X)), Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), [])))), F.MB(Con{b, Con{c, Lk.up(u)}}, 183n), eD,
            Nt.add.le(Nat.double(Pk.lenn(X)), Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Con{c, Lk.up(u)}, R.push_bytes(b, H), []), []))), F.BG(b, 183n), F.MB(Con{c, Lk.up(u)}, 183n), hx, hy))

# MB is 3 bytes and Cb a batch (stl2's tri and CB)
# one batch more
def MBE2(+b: List<&2, U32>, +c: List<&2, U32>, +u: List<&2, List<&2, U32>>, +Cb: Nat, ih: {F.MB(Con{c, Lk.up(u)}, Cb) == Nat.add(St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb)) : Nat})
    -> {F.MB(Con{b, Con{c, Lk.up(u)}}, Cb) == Nat.add(St2.tri(Pk.lenn(R.all_bytes(Con{b, Con{c, Lk.up(u)}}))), St2.CB(Bt.batch_count(Con{b, Con{c, Lk.up(u)}}), Cb)) : Nat}:
  +eN = St2.LCB(b, R.all_bytes(Con{c, Lk.up(u)}))
  Equal.trans(Nat, Nat.add(F.BG(b, Cb), F.MB(Con{c, Lk.up(u)}, Cb)), Nat.add(Nat.add(St2.tri(Pk.lenn(b)), Cb), Nat.add(St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb))), Nat.add(St2.tri(Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, Lk.up(u)})))), St2.CB(1n+Bt.batch_count(Con{c, Lk.up(u)}), Cb)),
    Equal.cong(Nat, Nat, k => Nat.add(F.BG(b, Cb), k), F.MB(Con{c, Lk.up(u)}, Cb), Nat.add(St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb)), ih),
    Equal.trans(Nat, Nat.add(Nat.add(St2.tri(Pk.lenn(b)), Cb), Nat.add(St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb))), Nat.add(Nat.add(St2.tri(Pk.lenn(b)), St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)})))), Nat.add(Cb, St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb))), Nat.add(St2.tri(Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, Lk.up(u)})))), St2.CB(1n+Bt.batch_count(Con{c, Lk.up(u)}), Cb)),
      Arr.C4.Nat.add_swap(St2.tri(Pk.lenn(b)), Cb, St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb)),
      Equal.cong(Nat, Nat, k => Nat.add(k, Nat.add(Cb, St2.CB(Bt.batch_count(Con{c, Lk.up(u)}), Cb))), Nat.add(St2.tri(Pk.lenn(b)), St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)})))), St2.tri(Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, Lk.up(u)})))),
        Equal.trans(Nat, Nat.add(St2.tri(Pk.lenn(b)), St2.tri(Pk.lenn(R.all_bytes(Con{c, Lk.up(u)})))), St2.tri(Nat.add(Pk.lenn(b), Pk.lenn(R.all_bytes(Con{c, Lk.up(u)})))), St2.tri(Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, Lk.up(u)})))),
          St2.TRD(Pk.lenn(b), Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))),
          Equal.cong(Nat, Nat, k => St2.tri(k), Nat.add(Pk.lenn(b), Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, Lk.up(u)}))), Equal.sym(Nat, Pk.lenn(R.cat_bytes(b, R.all_bytes(Con{c, Lk.up(u)}))), Nat.add(Pk.lenn(b), Pk.lenn(R.all_bytes(Con{c, Lk.up(u)}))), eN))))))

def MBE(cl: List<&2, List<&2, U32>>, +Cb: Nat) -> {F.MB(Lk.up(cl), Cb) == Nat.add(St2.tri(Pk.lenn(R.all_bytes(Lk.up(cl)))), St2.CB(Bt.batch_count(Lk.up(cl)), Cb)) : Nat}:
  match cl:
    case Nil{}:
      {==}
    case Con{+b, r}:
      match r:
        case Nil{}:
          +eN = Equal.trans(Nat, Pk.lenn(R.cat_bytes(b, [])), Nat.add(Pk.lenn(b), 0n), Pk.lenn(b), St2.LCB(b, []), Arr.C4.Nat.add_zero(Pk.lenn(b)))
          Equal.trans(Nat, Nat.add(St2.tri(Pk.lenn(b)), Cb), Nat.add(St2.tri(Pk.lenn(b)), Nat.add(Cb, 0n)), Nat.add(St2.tri(Pk.lenn(R.cat_bytes(b, []))), Nat.add(Cb, 0n)),
            Equal.cong(Nat, Nat, k => Nat.add(St2.tri(Pk.lenn(b)), k), Cb, Nat.add(Cb, 0n), Equal.sym(Nat, Nat.add(Cb, 0n), Cb, Arr.C4.Nat.add_zero(Cb))),
            Equal.cong(Nat, Nat, k => Nat.add(St2.tri(k), Nat.add(Cb, 0n)), Pk.lenn(b), Pk.lenn(R.cat_bytes(b, [])), Equal.sym(Nat, Pk.lenn(R.cat_bytes(b, [])), Pk.lenn(b), eN)))
        case Con{+c, +u}:
          MBE2(b, c, u, Cb, MBE(Con{c, u}, Cb))

# 3 N is tri(N); J Cb is CB(J, Cb)
def M3a(+N: Nat) -> {Nat.mul(3n, N) == Nat.add(N, Nat.add(N, Nat.add(N, 0n))) : Nat}:
  {==}

def M3d(+N: Nat) -> {Nat.add(N, Nat.add(N, 0n)) == Nat.double(N) : Nat}:
  Equal.trans(Nat, Nat.add(N, Nat.add(N, 0n)), Nat.add(N, N), Nat.double(N),
    Equal.cong(Nat, Nat, k => Nat.add(N, k), Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N)),
    Equal.sym(Nat, Nat.double(N), Nat.add(N, N), Nt.dbl.add(N)))

def M3(+N: Nat) -> {Nat.mul(3n, N) == St2.tri(N) : Nat}:
  Equal.trans(Nat, Nat.mul(3n, N), Nat.add(N, Nat.add(N, Nat.add(N, 0n))), St2.tri(N), M3a(N),
    Equal.cong(Nat, Nat, k => Nat.add(N, k), Nat.add(N, Nat.add(N, 0n)), Nat.double(N), M3d(N)))

def MC(J: Nat, +Cb: Nat) -> {Nat.mul(J, Cb) == St2.CB(J, Cb) : Nat}:
  match J:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => Nat.add(Cb, k), Nat.mul(p, Cb), St2.CB(p, Cb), MC(p, Cb))

# the law for a Data copy c
def SZc(+level: U32, +c: List<&2, List<&2, U32>>, +fit: {Bt.batches_fit(Lk.up(c)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(R.stream_bytes(level, Lk.up(c)))), 1n+Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(Lk.up(c)))), Nat.mul(Bt.batch_count(Lk.up(c)), 183n))) == True{} : Bool}:
  +N = Pk.lenn(R.all_bytes(Lk.up(c)))
  +J = Bt.batch_count(Lk.up(c))
  +eB = Equal.trans(Nat, F.MB(Lk.up(c), 183n), Nat.add(St2.tri(N), St2.CB(J, 183n)), Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)),
    MBE(c, 183n),
    Equal.trans(Nat, Nat.add(St2.tri(N), St2.CB(J, 183n)), Nat.add(Nat.mul(3n, N), St2.CB(J, 183n)), Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)),
      Equal.cong(Nat, Nat, k => Nat.add(k, St2.CB(J, 183n)), St2.tri(N), Nat.mul(3n, N), Equal.sym(Nat, Nat.mul(3n, N), St2.tri(N), M3(N))),
      Equal.cong(Nat, Nat, k => Nat.add(Nat.mul(3n, N), k), St2.CB(J, 183n), Nat.mul(J, 183n), Equal.sym(Nat, Nat.mul(J, 183n), St2.CB(J, 183n), MC(J, 183n)))))
  %Equal.sym(List<&2, U32>, R.stream_bytes(level, Lk.up(c)), Lk.catb(R.stream_parts(level, Lk.up(c), [], []), []), Lk.sb.cat(R.stream_parts(level, Lk.up(c), [], []))) : {Nat.is_lt(Nat.double(Pk.lenn(_)), 1n+Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n))) == True{} : Bool}
  Nt.le.rwb(Nat.double(Pk.lenn(Lk.catb(R.stream_parts(level, Lk.up(c), [], []), []))), F.MB(Lk.up(c), 183n), Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), eB, LEN(c, level, [], fit))

# batches_fit for the copy
def FITc(-bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {Lk.up(c) == bs : List<&1, List<&2, U32>>}, +fit: {Bt.batches_fit(bs) == True{} : Bool}) -> {Bt.batches_fit(Lk.up(c)) == True{} : Bool}:
  Equal.trans(Bool, Bt.batches_fit(Lk.up(c)), Bt.batches_fit(bs), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => Bt.batches_fit(l), Lk.up(c), bs, ec), fit)

# Exported: LAWS.bend's stream_size, through a Data copy (Lk.DUP)
def SS(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +fit: {Bt.batches_fit(bs) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(R.stream_bytes(level, bs))), 1n+Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(bs))), Nat.mul(Bt.batch_count(bs), 183n))) == True{} : Bool}:
  match r:
    case (+c, +ec):
      %ec : {Nat.is_lt(Nat.double(Pk.lenn(R.stream_bytes(level, _))), 1n+Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(_))), Nat.mul(Bt.batch_count(_), 183n))) == True{} : Bool}
      SZc(level, c, FITc(bs, c, ec, fit))
