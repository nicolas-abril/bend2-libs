# The chain's buffer check (par/chk.bend's bits_check) is sound: when it
# passes on a reader at byte P with C bits in buf, buf's bits are the view's
# own from bit q = 8 P - C on, so the reader start_at builds at the key
# (byte q / 8, bit q % 8) has the same view (CHK), and an invariant at a
# block head holds for it (RESTB, REST with the new check). The check gives
# its reader back whatever it says (BACK). Written by gen_lchk.py.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/rbits.bend as RB
import ../../../deflate/proof/fbits.bend as Fb
import ../../../deflate/proof/fview.bend as Fv
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/fast.bend as F
import ../../../deflate/deflate.bend as D
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/bits.bend as Bits
import ../../../proof-kit/gget.bend as Gg
import ../../chk.bend as CK
import ../../proof/chk.bend as CC
import ../../proof/aseg.bend as As
import ../../proof/rest.bend as Rs
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../chk.bend as Pc
import ../chain.bend as Cn

# The reader comes back
# ---------------------

# the word the check compares buf with
def msk(+cnt: U32) -> U32:
  D.pick(U32.is_lt(cnt, 32), (U32.shln(1, U32.to_nat(cnt)) - 1 : U32), 4294967295)

def okv(+lo: U32, +hi: U32, +q: U32, +buf: U32, +cnt: U32) -> Bool:
  Bool.and(U32.is_eq(buf, U32.and(F.fun(lo, hi, U32.and(q, 31)), msk(cnt))), U32.is_le(cnt, 32))

def q5(+q: U32) -> U32:
  U32.shrn(q, 5n)

# Exported: what the check does, for any array
def BACK(+t: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32) -> {Pc.bits_check(D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}) == (D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}, okv(Arr.D.bt.get(t, q5(CK.ck_q(bp, cnt))), Arr.D.bt.get(t, (q5(CK.ck_q(bp, cnt)) + 1 : U32)), CK.ck_q(bp, cnt), buf, cnt)) : D.Br & Bool}:
  +q = CK.ck_q(bp, cnt)
  +lo = Arr.D.bt.get(t, q5(q))
  Equal.trans(D.Br & Bool, Pc.cb_lo(Array.get(U32, Arr.AR.toArr(t), q5(q)), q, bp, n, buf, cnt), Pc.cb_lo((Arr.AR.toArr(t), lo), q, bp, n, buf, cnt), (D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}, okv(lo, Arr.D.bt.get(t, (q5(q) + 1 : U32)), q, buf, cnt)),
    Equal.cong(Array<U32> & U32, D.Br & Bool, r => Pc.cb_lo(r, q, bp, n, buf, cnt), Array.get(U32, Arr.AR.toArr(t), q5(q)), (Arr.AR.toArr(t), lo), Gg.gget(t, q5(q))),
    Equal.cong(Array<U32> & U32, D.Br & Bool, r => Pc.cb_hi(r, lo, U32.and(q, 31), bp, n, buf, cnt), Array.get(U32, Arr.AR.toArr(t), (q5(q) + 1 : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (q5(q) + 1 : U32))), Gg.gget(t, (q5(q) + 1 : U32))))

# The key's parts
# ---------------

def eq8(x: Nat) -> {Rd.e8(x) == Nat.double(Nat.double(Nat.double(x))) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.add(8n, z), Rd.e8(p), Nat.double(Nat.double(Nat.double(p))), eq8(p))

# q is 32 R + 8 c + j
def DQ(+q: U32, +c: Nat, +R: Nat) -> Data:
  Sigma<&2, &2, {U32.to_nat(q5(q)) == R : Nat}, _ =>
  Sigma<&2, &2, {U32.to_nat(U32.shrn(q, 3n)) == Nat.add(c, Ob.dd(R)) : Nat}, _ =>
  Sigma<&2, &2, {U32.to_nat(U32.and(q, 31)) == Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(c)) : Nat}, _ =>
  Sigma<&2, &2, {U32.to_nat(q) == Nat.add(U32.to_nat(U32.and(q, 7)), Rd.e8(Nat.add(c, Ob.dd(R)))) : Nat}, _ =>
  Sigma<&2, &2, {Nat.is_lt(U32.to_nat(U32.and(q, 31)), 32n) == True{} : Bool}, _ =>
  {Nat.is_lt(U32.to_nat(U32.and(q, 7)), 8n) == True{} : Bool}>>>>>

def pad2(+p: Nat, +t: Word(p)) -> {Word.to_nat(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t))) == Word.to_nat(p, t) : Nat}:
  Equal.trans(Nat, Word.to_nat(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t))), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), Arr.AR.shr.pad.val(1n+p, Word.shr.pad(p, t)), Arr.AR.shr.pad.val(p, t))

def pad3(+p: Nat, +t: Word(p)) -> {Word.to_nat(3n+p, Word.shr.pad(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t)))) == Word.to_nat(p, t) : Nat}:
  Equal.trans(Nat, Word.to_nat(3n+p, Word.shr.pad(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t)))), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), pad2(1n+p, Word.shr.pad(p, t)), Arr.AR.shr.pad.val(p, t))

def pad5(+p: Nat, +t: Word(p)) -> {Word.to_nat(5n+p, Word.shr.pad(4n+p, Word.shr.pad(3n+p, Word.shr.pad(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t)))))) == Word.to_nat(p, t) : Nat}:
  Equal.trans(Nat, Word.to_nat(5n+p, Word.shr.pad(4n+p, Word.shr.pad(3n+p, Word.shr.pad(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t)))))), Word.to_nat(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t))), Word.to_nat(p, t), pad3(2n+p, Word.shr.pad(1n+p, Word.shr.pad(p, t))), pad2(p, t))

def D5.mk(+q: U32, +c: Nat, +j: Nat, +R: Nat, +h31: {U32.to_nat(U32.and(q, 31)) == Nat.add(j, Rd.e8(c)) : Nat}, +h7: {U32.to_nat(U32.and(q, 7)) == j : Nat}, +hR: {U32.to_nat(q5(q)) == R : Nat}, +h3: {U32.to_nat(U32.shrn(q, 3n)) == Nat.add(c, Ob.dd(R)) : Nat}, +hq: {U32.to_nat(q) == Nat.add(j, Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R)))))) : Nat}, +b1: {Nat.is_lt(Nat.add(j, Rd.e8(c)), 32n) == True{} : Bool}, +b2: {Nat.is_lt(j, 8n) == True{} : Bool}) -> Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, R => DQ(q, c, R)>>:
  +a7 = U32.to_nat(U32.and(q, 7))
  +s7 = Equal.sym(Nat, a7, j, h7)
  (c, (R, (hR, (h3, (Equal.trans(Nat, U32.to_nat(U32.and(q, 31)), Nat.add(j, Rd.e8(c)), Nat.add(a7, Rd.e8(c)), h31, Equal.cong(Nat, Nat, z => Nat.add(z, Rd.e8(c)), j, a7, s7)),
    (Equal.trans(Nat, U32.to_nat(q), Nat.add(j, Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R)))))), Nat.add(a7, Rd.e8(Nat.add(c, Ob.dd(R)))), hq,
       Equal.trans(Nat, Nat.add(j, Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R)))))), Nat.add(a7, Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R)))))), Nat.add(a7, Rd.e8(Nat.add(c, Ob.dd(R)))), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R)))))), j, a7, s7),
         Equal.cong(Nat, Nat, z => Nat.add(a7, z), Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R))))), Rd.e8(Nat.add(c, Ob.dd(R))), Equal.sym(Nat, Rd.e8(Nat.add(c, Ob.dd(R))), Nat.double(Nat.double(Nat.double(Nat.add(c, Ob.dd(R))))), eq8(Nat.add(c, Ob.dd(R))))))),
     (Nt.lt.rw(U32.to_nat(U32.and(q, 31)), Nat.add(j, Rd.e8(c)), 32n, h31, b1), Nt.lt.rw(a7, j, 8n, h7, b2))))))))

def D5(q: U32) -> Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, R => DQ(q, c, R)>>:
  match q:
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 0n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(0n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 0n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 1n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(1n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 1n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 2n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(2n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 2n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 3n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(3n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 3n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 4n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(4n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 4n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 5n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(5n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 5n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 6n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(6n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 6n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, r}}}}}}, 0n, 7n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == Nat.add(7n, Rd.e8(0n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 7n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 0n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(0n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 0n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 1n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(1n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 1n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 2n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(2n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 2n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 3n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(3n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 3n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 4n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(4n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 4n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 5n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(5n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 5n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 6n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(6n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 6n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, r}}}}}}, 1n, 7n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}) == Nat.add(7n, Rd.e8(1n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 7n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{False{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 0n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(0n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 0n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 1n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(1n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 1n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 2n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(2n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 2n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 3n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(3n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 3n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 4n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(4n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 4n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 5n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(5n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 5n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 6n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(6n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 6n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, r}}}}}}, 2n, 7n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}) == Nat.add(7n, Rd.e8(2n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 7n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{False{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 0n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(0n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 0n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 1n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(1n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 1n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 2n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(2n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 2n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 3n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(3n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}) == 3n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 4n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(4n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 4n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 5n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(5n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 5n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 6n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(6n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 6n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})
    case U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, +r}}}}}}:
      D5.mk(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, r}}}}}}, 3n, 7n, Word.to_nat(27n, r), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}) == Nat.add(7n, Rd.e8(3n)) : Nat}; {==}), (%Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), Bits.and_zero(27n, r)) : {U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}) == 7n : Nat}; {==}), pad5(27n, r), pad3(29n, WCon{True{}, WCon{True{}, r}}), {==}, {==}, {==})

def EX.s(+a: Nat, +b: Nat, +x: Nat, r: Sigma<&2, &2, Nat, k => Sigma<&2, &2, {Nat.add(k, a) == b : Nat}, _ => {x == Rd.e8(k) : Nat}>>) -> Sigma<&2, &2, Nat, k => Sigma<&2, &2, {Nat.add(k, 1n+a) == 1n+b : Nat}, _ => {x == Rd.e8(k) : Nat}>>:
  match r:
    case (+k, +q):
      match q:
        case (+e1, +e2):
          (k, (Equal.trans(Nat, Nat.add(k, 1n+a), 1n+Nat.add(k, a), 1n+b, Arr.C4.Nat.add_succ(k, a), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(k, a), b, e1)), e2))

# The list facts
# --------------

# 8 a + x = 8 b: b is past a by some k, and x is 8 k
def EX(a: Nat, b: Nat, +x: Nat, +h: {Nat.add(Rd.e8(a), x) == Rd.e8(b) : Nat}) -> Sigma<&2, &2, Nat, k => Sigma<&2, &2, {Nat.add(k, a) == b : Nat}, _ => {x == Rd.e8(k) : Nat}>>:
  match a b:
    case 0n +b:
      (b, (Arr.C4.Nat.add_zero(b), h))
    case 1n+(+a) 0n:
      Nt.clash0(Sigma<&2, &2, Nat, k => Sigma<&2, &2, {Nat.add(k, 1n+a) == 0n : Nat}, _ => {x == Rd.e8(k) : Nat}>>, Nat.add(7n, Nat.add(Rd.e8(a), x)), Equal.sym(Nat, Nat.add(8n, Nat.add(Rd.e8(a), x)), 0n, h))
    case 1n+(+a) 1n+(+b):
      EX.s(a, b, x, EX(a, b, x, Arr.V.Cancel(8n, Nat.add(Rd.e8(a), x), Rd.e8(b), h)))

def lt64(k: Nat, +h: {Nat.is_lt(Rd.e8(k), 64n) == True{} : Bool}) -> {Nat.is_lt(k, 8n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+k:
      Nt.nolt0({Nat.is_lt(8n+k, 8n) == True{} : Bool}, Rd.e8(k), h)

# a run of bytes in two
def seg.add(a: Nat, +b: Nat, +rs: List<&2, U32>, +P: Nat) -> {S.bbits(Rd.seg(Nat.add(a, b), rs, P)) == S.app(S.bbits(Rd.seg(a, rs, P)), S.bbits(Rd.seg(b, rs, Nat.add(a, P)))) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      +x = S.bitsn(8n, Pk.Sp(rs, P))
      +A = S.bbits(Rd.seg(p, rs, 1n+P))
      Equal.trans(List<&2, Bool>, S.app(x, S.bbits(Rd.seg(Nat.add(p, b), rs, 1n+P))), S.app(x, S.app(A, S.bbits(Rd.seg(b, rs, Nat.add(p, 1n+P))))), S.app(S.app(x, A), S.bbits(Rd.seg(b, rs, 1n+Nat.add(p, P)))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(x, y), S.bbits(Rd.seg(Nat.add(p, b), rs, 1n+P)), S.app(A, S.bbits(Rd.seg(b, rs, Nat.add(p, 1n+P)))), seg.add(p, b, rs, 1n+P)),
        Equal.trans(List<&2, Bool>, S.app(x, S.app(A, S.bbits(Rd.seg(b, rs, Nat.add(p, 1n+P))))), S.app(x, S.app(A, S.bbits(Rd.seg(b, rs, 1n+Nat.add(p, P))))), S.app(S.app(x, A), S.bbits(Rd.seg(b, rs, 1n+Nat.add(p, P)))),
          Equal.cong(Nat, List<&2, Bool>, y => S.app(x, S.app(A, S.bbits(Rd.seg(b, rs, y)))), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)),
          Equal.sym(List<&2, Bool>, S.app(S.app(x, A), S.bbits(Rd.seg(b, rs, 1n+Nat.add(p, P)))), S.app(x, S.app(A, S.bbits(Rd.seg(b, rs, 1n+Nat.add(p, P))))), RB.app.assoc(x, A, S.bbits(Rd.seg(b, rs, 1n+Nat.add(p, P)))))))

# a word of the packed array is its four bytes' bits
def W32(+d: Nat, +rs: List<&2, U32>, +R: Nat, +hR: {Nat.is_lt(R, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {S.bbits(Rd.seg(4n, rs, Ob.dd(R))) == S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), R)) : List<&2, Bool>}:
  Fv.WB0(d, rs, R, hR, hl)

# k <= 8 bytes from word R on start the bits of the words R and R + 1 (hi:
# what is read for it, right when k > 4)
def PRE(g: Bool, +d: Nat, +rs: List<&2, U32>, +R: Nat, +k: Nat, +hi: U32, +hR: {Nat.is_lt(R, Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +hg: {Nat.is_lt(4n, k) == g : Bool},
    hhi: {Nat.is_lt(4n, k) == True{} : Bool} -> {S.bbits(Rd.seg(4n, rs, 4n+Ob.dd(R))) == S.bitsn(32n, hi) : List<&2, Bool>})
    -> Sigma<&2, &2, List<&2, Bool>, Z => {S.app(S.bbits(Rd.seg(k, rs, Ob.dd(R))), Z) == Fb.B64(Arr.AR.A.at(d, Pk.packr(d, rs), R), hi) : List<&2, Bool>}>:
  match g:
    case False{}:
      +lo = Arr.AR.A.at(d, Pk.packr(d, rs), R)
      +m = Nat.sub(4n, k)
      +em = Rd.add.sub(k, 4n, Nt.nlt.le(k, 4n, hg))
      +A = S.bbits(Rd.seg(k, rs, Ob.dd(R)))
      +B = S.bbits(Rd.seg(m, rs, Nat.add(k, Ob.dd(R))))
      +e1 = Equal.trans(List<&2, Bool>, S.app(A, B), S.bbits(Rd.seg(Nat.add(k, m), rs, Ob.dd(R))), S.bitsn(32n, lo), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(k, m), rs, Ob.dd(R))), S.app(A, B), seg.add(k, m, rs, Ob.dd(R))),
        Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(k, m), rs, Ob.dd(R))), S.bbits(Rd.seg(4n, rs, Ob.dd(R))), S.bitsn(32n, lo), Equal.cong(Nat, List<&2, Bool>, y => S.bbits(Rd.seg(y, rs, Ob.dd(R))), Nat.add(k, m), 4n, em), W32(d, rs, R, hR, hl)))
      (S.app(B, S.bitsn(32n, hi)), Equal.trans(List<&2, Bool>, S.app(A, S.app(B, S.bitsn(32n, hi))), S.app(S.app(A, B), S.bitsn(32n, hi)), S.app(S.bitsn(32n, lo), S.bitsn(32n, hi)), Equal.sym(List<&2, Bool>, S.app(S.app(A, B), S.bitsn(32n, hi)), S.app(A, S.app(B, S.bitsn(32n, hi))), RB.app.assoc(A, B, S.bitsn(32n, hi))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, hi)), S.app(A, B), S.bitsn(32n, lo), e1)))
    case True{}:
      +lo = Arr.AR.A.at(d, Pk.packr(d, rs), R)
      +m = Nat.sub(8n, k)
      +em = Rd.add.sub(k, 8n, hk)
      +A = S.bbits(Rd.seg(k, rs, Ob.dd(R)))
      +B = S.bbits(Rd.seg(m, rs, Nat.add(k, Ob.dd(R))))
      +X4 = S.bbits(Rd.seg(4n, rs, Ob.dd(R)))
      +Y4 = S.bbits(Rd.seg(4n, rs, 4n+Ob.dd(R)))
      (B, Equal.trans(List<&2, Bool>, S.app(A, B), S.bbits(Rd.seg(Nat.add(k, m), rs, Ob.dd(R))), S.app(S.bitsn(32n, lo), S.bitsn(32n, hi)), Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(k, m), rs, Ob.dd(R))), S.app(A, B), seg.add(k, m, rs, Ob.dd(R))),
        Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(k, m), rs, Ob.dd(R))), S.bbits(Rd.seg(8n, rs, Ob.dd(R))), S.app(S.bitsn(32n, lo), S.bitsn(32n, hi)), Equal.cong(Nat, List<&2, Bool>, y => S.bbits(Rd.seg(y, rs, Ob.dd(R))), Nat.add(k, m), 8n, em),
          Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(8n, rs, Ob.dd(R))), S.app(X4, Y4), S.app(S.bitsn(32n, lo), S.bitsn(32n, hi)), seg.add(4n, 4n, rs, Ob.dd(R)),
            Equal.trans(List<&2, Bool>, S.app(X4, Y4), S.app(S.bitsn(32n, lo), Y4), S.app(S.bitsn(32n, lo), S.bitsn(32n, hi)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, Y4), X4, S.bitsn(32n, lo), W32(d, rs, R, hR, hl)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(32n, lo), y), Y4, S.bitsn(32n, hi), hhi(hg)))))))

# k bytes, 8 k = r + C, are r low bits of lo and C low bits of hi:lo >> r
def MID(+M: List<&2, Bool>, +lo: U32, +hi: U32, +t: U32, +r: Nat, +m: Nat, +ht: {U32.to_nat(t) == r : Nat}, +e: {Nat.add(r, m) == 31n : Nat}, +C: Nat, +Q: Nat, +eC: {Nat.add(C, Q) == 32n : Nat}, +hM: {S.blen(M) == Nat.add(r, C) : Nat}, pz: Sigma<&2, &2, List<&2, Bool>, Z => {S.app(M, Z) == Fb.B64(lo, hi) : List<&2, Bool>}>) -> {M == S.app(S.bitsn(r, lo), S.bitsn(C, F.fun(lo, hi, t))) : List<&2, Bool>}:
  match pz:
    case (+Z, +hz):
      +v = F.fun(lo, hi, t)
      +a = S.bitsn(r, lo)
      +b = S.bitsn(C, v)
      +y = S.bitsn(Q, U32.shrn(v, C))
      +h = S.bitsn(32n, U32.shrn(hi, r))
      +z = S.zeros(r)
      +hlen = Equal.trans(Nat, S.blen(M), Nat.add(r, C), S.blen(S.app(a, b)), hM, Equal.trans(Nat, Nat.add(r, C), Nat.add(S.blen(a), S.blen(b)), S.blen(S.app(a, b)),
        Equal.trans(Nat, Nat.add(r, C), Nat.add(S.blen(a), C), Nat.add(S.blen(a), S.blen(b)), Equal.cong(Nat, Nat, x => Nat.add(x, C), r, S.blen(a), Equal.sym(Nat, S.blen(a), r, RB.bits.len(r, lo))), Equal.cong(Nat, Nat, x => Nat.add(S.blen(a), x), C, S.blen(b), Equal.sym(Nat, S.blen(b), C, RB.bits.len(C, v)))),
        Equal.sym(Nat, S.blen(S.app(a, b)), Nat.add(S.blen(a), S.blen(b)), RB.app.len(a, b))))
      RB.cancel.l(M, S.app(Z, z), S.app(a, b), S.app(y, h), hlen, Equal.trans(List<&2, Bool>, S.app(M, S.app(Z, z)), S.app(S.app(M, Z), z), S.app(S.app(a, b), S.app(y, h)), Equal.sym(List<&2, Bool>, S.app(S.app(M, Z), z), S.app(M, S.app(Z, z)), RB.app.assoc(M, Z, z)),
    Equal.trans(List<&2, Bool>, S.app(S.app(M, Z), z), S.app(Fb.B64(lo, hi), z), S.app(S.app(a, b), S.app(y, h)), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, z), S.app(M, Z), Fb.B64(lo, hi), hz),
    Equal.trans(List<&2, Bool>, S.app(Fb.B64(lo, hi), z), S.app(a, Fb.B64(v, U32.shrn(hi, r))), S.app(S.app(a, b), S.app(y, h)), Equal.sym(List<&2, Bool>, S.app(a, Fb.B64(v, U32.shrn(hi, r))), S.app(Fb.B64(lo, hi), z), Fb.FUN(lo, hi, t, r, m, ht, e)),
    Equal.trans(List<&2, Bool>, S.app(a, Fb.B64(v, U32.shrn(hi, r))), S.app(a, S.app(S.app(b, y), h)), S.app(S.app(a, b), S.app(y, h)), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a, S.app(x, h)), S.bitsn(32n, v), S.app(b, y), Fb.sp32(v, C, Q, eC)),
    Equal.trans(List<&2, Bool>, S.app(a, S.app(S.app(b, y), h)), S.app(a, S.app(b, S.app(y, h))), S.app(S.app(a, b), S.app(y, h)), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(a, x), S.app(S.app(b, y), h), S.app(b, S.app(y, h)), RB.app.assoc(b, y, h)),
    Equal.sym(List<&2, Bool>, S.app(S.app(a, b), S.app(y, h)), S.app(a, S.app(b, S.app(y, h))), RB.app.assoc(a, b, S.app(y, h)))))))))

# the mask
def msk.c(b: Bool, +cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hb: {U32.is_lt(cnt, 32) == b : Bool}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {D.pick(b, (U32.shln(1, U32.to_nat(cnt)) - 1 : U32), 4294967295) == Rd.mask(C) : U32}:
  match b:
    case True{}:
      Equal.cong(Nat, U32, z => Rd.mask(z), U32.to_nat(cnt), C, hC)
    case False{}:
      +ge = Nt.lt.rw(0n, 0n, 1n, {==}, {==})
      +e = Nt.antisym(32n, C, Nt.le.nlt(C, 32n, h33), Equal.trans(Bool, Nat.is_lt(C, 32n), Nat.is_lt(U32.to_nat(cnt), U32.to_nat(32)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), C, U32.to_nat(cnt), Equal.sym(Nat, U32.to_nat(cnt), C, hC)), Nt.u.nlt(cnt, 32, hb)))
      %e : {4294967295 == Rd.mask(_) : U32}
      {==}

def msk.ok(+cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {msk(cnt) == Rd.mask(C) : U32}:
  msk.c(U32.is_lt(cnt, 32), cnt, C, hC, {==}, h33)

def bits8(+x: U32, +j: Nat, +hj: {Nat.is_lt(j, 9n) == True{} : Bool}) -> {S.bitsn(8n, x) == S.app(S.bitsn(j, x), S.bitsn(Nat.sub(8n, j), U32.shrn(x, j))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(8n, x), S.bitsn(Nat.add(j, Nat.sub(8n, j)), x), S.app(S.bitsn(j, x), S.bitsn(Nat.sub(8n, j), U32.shrn(x, j))), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(y, x), 8n, Nat.add(j, Nat.sub(8n, j)), Equal.sym(Nat, Nat.add(j, Nat.sub(8n, j)), 8n, Rd.add.sub(j, 8n, hj))), RB.split(j, Nat.sub(8n, j), x))

# the bytes from word R on: r bits, then the key's view; r bits, then the
# reader's
def VIEWS(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32, +lo: U32, +w2: U32, +R: Nat, +c: Nat, +j: Nat, +k: Nat, +B: Nat, +eB: {Nat.add(c, Ob.dd(R)) == B : Nat}, +eP: {Nat.add(k, Ob.dd(R)) == P : Nat}, +hj: {Nat.is_lt(j, 9n) == True{} : Bool}, +hBE: {Nat.is_lt(B, E) == True{} : Bool}, +hPE: {Nat.is_lt(P, 1n+E) == True{} : Bool},
    +hM: {S.bbits(Rd.seg(k, rs, Ob.dd(R))) == S.app(S.bitsn(Nat.add(j, Rd.e8(c)), lo), S.bitsn(C, w2)) : List<&2, Bool>}, +hb: {S.bitsn(C, buf) == S.bitsn(C, w2) : List<&2, Bool>})
    -> {Rd.VW(rs, E, 1n+B, Nat.sub(8n, j), U32.shrn(Pk.Sp(rs, B), j)) == Rd.VW(rs, E, P, C, buf) : List<&2, Bool>}:
  +r = Nat.add(j, Rd.e8(c))
  +L = Fv.byt(rs, E, Ob.dd(R))
  +x = Pk.Sp(rs, B)
  +G = S.bbits(Rd.seg(c, rs, Ob.dd(R)))
  +a = S.bitsn(j, x)
  +V0 = Rd.VW(rs, E, 1n+B, Nat.sub(8n, j), U32.shrn(Pk.Sp(rs, B), j))
  +V1 = Rd.VW(rs, E, P, C, buf)
  +lw = S.bitsn(r, lo)
  +e1 = Equal.trans(List<&2, Bool>, L, S.app(G, Fv.byt(rs, E, Nat.add(c, Ob.dd(R)))), S.app(S.app(G, a), V0), Fv.byt.k(c, rs, E, Ob.dd(R), Nt.le.rw(Nat.add(c, Ob.dd(R)), B, E, eB, Nt.lt.le1(B, E, hBE))),
    Equal.trans(List<&2, Bool>, S.app(G, Fv.byt(rs, E, Nat.add(c, Ob.dd(R)))), S.app(G, Fv.byt(rs, E, B)), S.app(S.app(G, a), V0), Equal.cong(Nat, List<&2, Bool>, y => S.app(G, Fv.byt(rs, E, y)), Nat.add(c, Ob.dd(R)), B, eB),
    Equal.trans(List<&2, Bool>, S.app(G, Fv.byt(rs, E, B)), S.app(G, S.app(S.bitsn(8n, x), Fv.byt(rs, E, 1n+B))), S.app(S.app(G, a), V0), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(G, y), Fv.byt(rs, E, B), S.app(S.bitsn(8n, x), Fv.byt(rs, E, 1n+B)), Fv.byt.s(rs, E, B, hBE)),
    Equal.trans(List<&2, Bool>, S.app(G, S.app(S.bitsn(8n, x), Fv.byt(rs, E, 1n+B))), S.app(G, S.app(S.app(a, S.bitsn(Nat.sub(8n, j), U32.shrn(x, j))), Fv.byt(rs, E, 1n+B))), S.app(S.app(G, a), V0), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(G, S.app(y, Fv.byt(rs, E, 1n+B))), S.bitsn(8n, x), S.app(a, S.bitsn(Nat.sub(8n, j), U32.shrn(x, j))), bits8(x, j, hj)),
    Equal.trans(List<&2, Bool>, S.app(G, S.app(S.app(a, S.bitsn(Nat.sub(8n, j), U32.shrn(x, j))), Fv.byt(rs, E, 1n+B))), S.app(G, S.app(a, V0)), S.app(S.app(G, a), V0), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(G, y), S.app(S.app(a, S.bitsn(Nat.sub(8n, j), U32.shrn(x, j))), Fv.byt(rs, E, 1n+B)), S.app(a, V0), RB.app.assoc(a, S.bitsn(Nat.sub(8n, j), U32.shrn(x, j)), Fv.byt(rs, E, 1n+B))),
    Equal.sym(List<&2, Bool>, S.app(S.app(G, a), V0), S.app(G, S.app(a, V0)), RB.app.assoc(G, a, V0)))))))
  +M = S.bbits(Rd.seg(k, rs, Ob.dd(R)))
  +e2 = Equal.trans(List<&2, Bool>, L, S.app(M, Fv.byt(rs, E, Nat.add(k, Ob.dd(R)))), S.app(lw, V1), Fv.byt.k(k, rs, E, Ob.dd(R), Nt.le.rw(Nat.add(k, Ob.dd(R)), P, E, eP, hPE)),
    Equal.trans(List<&2, Bool>, S.app(M, Fv.byt(rs, E, Nat.add(k, Ob.dd(R)))), S.app(M, Fv.byt(rs, E, P)), S.app(lw, V1), Equal.cong(Nat, List<&2, Bool>, y => S.app(M, Fv.byt(rs, E, y)), Nat.add(k, Ob.dd(R)), P, eP),
    Equal.trans(List<&2, Bool>, S.app(M, Fv.byt(rs, E, P)), S.app(S.app(lw, S.bitsn(C, w2)), Fv.byt(rs, E, P)), S.app(lw, V1), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, Fv.byt(rs, E, P)), M, S.app(lw, S.bitsn(C, w2)), hM),
    Equal.trans(List<&2, Bool>, S.app(S.app(lw, S.bitsn(C, w2)), Fv.byt(rs, E, P)), S.app(S.app(lw, S.bitsn(C, buf)), Fv.byt(rs, E, P)), S.app(lw, V1), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(lw, y), Fv.byt(rs, E, P)), S.bitsn(C, w2), S.bitsn(C, buf), Equal.sym(List<&2, Bool>, S.bitsn(C, buf), S.bitsn(C, w2), hb)),
    RB.app.assoc(lw, S.bitsn(C, buf), Fv.byt(rs, E, P))))))
  +hl = Equal.trans(Nat, S.blen(S.app(G, a)), Nat.add(S.blen(G), S.blen(a)), S.blen(lw), RB.app.len(G, a),
    Equal.trans(Nat, Nat.add(S.blen(G), S.blen(a)), Nat.add(Rd.e8(c), S.blen(a)), S.blen(lw), Equal.cong(Nat, Nat, y => Nat.add(y, S.blen(a)), S.blen(G), Rd.e8(c), Fv.seg.len(c, rs, Ob.dd(R))),
    Equal.trans(Nat, Nat.add(Rd.e8(c), S.blen(a)), Nat.add(Rd.e8(c), j), S.blen(lw), Equal.cong(Nat, Nat, y => Nat.add(Rd.e8(c), y), S.blen(a), j, RB.bits.len(j, x)),
    Equal.trans(Nat, Nat.add(Rd.e8(c), j), r, S.blen(lw), Nt.add.comm(Rd.e8(c), j),
    Equal.sym(Nat, S.blen(lw), r, RB.bits.len(r, lo))))))
  RB.cancel.r(S.app(G, a), V0, lw, V1, hl, Equal.trans(List<&2, Bool>, S.app(S.app(G, a), V0), L, S.app(lw, V1), Equal.sym(List<&2, Bool>, L, S.app(S.app(G, a), V0), e1), e2))

# The key's value
# ---------------

# 8 P in a U32
def SH3(+bp: U32, +P: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +d: Nat, +h: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(bp, 3n)) == Rd.e8(P) : Nat}:
  +P1 = Nat.double(P)
  +P2 = Nat.double(P1)
  +b0 = U32.shl(bp)
  +b1 = U32.shl(b0)
  +h4 : {Nat.is_lt(4n+d, 30n) == True{} : Bool} = h6
  +h3 = Pk.lt.pred(3n+d, 30n, h4)
  +h2 = Pk.lt.pred(2n+d, 30n, h3)
  +l0 = Fv.HB(31n, P, 2n+d, h, Nt.lt.le1(2n+d, 30n, h2))
  +l1 = Fv.HB(31n, P1, 3n+d, Nt.dbl.p2(2n+d, P1, Fv.dbl.lt2(P, Arr.AR.P2(2n+d), h)), Nt.lt.le1(3n+d, 30n, h3))
  +l2 = Fv.HB(31n, P2, 4n+d, Nt.dbl.p2(3n+d, P2, Fv.dbl.lt2(P1, Arr.AR.P2(3n+d), Nt.dbl.p2(2n+d, P1, Fv.dbl.lt2(P, Arr.AR.P2(2n+d), h)))), Nt.lt.le1(4n+d, 30n, h4))
  +e0 = Equal.trans(Nat, U32.to_nat(b0), Nat.double(U32.to_nat(bp)), P1, Arr.AR.u32.shl(bp, Nt.lt.rw(U32.to_nat(bp), P, Arr.AR.H(32n), hP, l0)), Equal.cong(Nat, Nat, y => Nat.double(y), U32.to_nat(bp), P, hP))
  +e1 = Equal.trans(Nat, U32.to_nat(b1), Nat.double(U32.to_nat(b0)), P2, Arr.AR.u32.shl(b0, Nt.lt.rw(U32.to_nat(b0), P1, Arr.AR.H(32n), e0, l1)), Equal.cong(Nat, Nat, y => Nat.double(y), U32.to_nat(b0), P1, e0))
  Equal.trans(Nat, U32.to_nat(U32.shl(b1)), Nat.double(U32.to_nat(b1)), Rd.e8(P), Arr.AR.u32.shl(b1, Nt.lt.rw(U32.to_nat(b1), P2, Arr.AR.H(32n), e1, l2)),
    Equal.trans(Nat, Nat.double(U32.to_nat(b1)), Nat.double(P2), Rd.e8(P), Equal.cong(Nat, Nat, y => Nat.double(y), U32.to_nat(b1), P2, e1), Equal.sym(Nat, Rd.e8(P), Nat.double(P2), eq8(P))))

# a U32's difference, and what wraps
def USUB(+a: U32, +b: U32) -> {Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)) == Nat.add(U32.to_nat(a), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))))) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      Arr.V.Sub.val(32n, x, y)

# a difference that is small enough did not wrap (n for 32: 2^32 is never
# unfolded)
def NOWR(c: Bool, +n: Nat, +X: Nat, +A: Nat, +B: Nat, +hc: {Nat.is_lt(A, B) == c : Bool}, +e: {Nat.add(X, B) == Nat.add(A, Arr.C4.Nat.up(n, Arr.C4.Bit(Nat.is_lt(A, B)))) : Nat}, +h: {Nat.is_lt(Nat.add(X, B), Arr.C4.Nat.up(n, 1n)) == True{} : Bool}) -> {Nat.add(X, B) == A : Nat}:
  match c:
    case True{}:
      Arr.V.Wrap.no({Nat.add(X, B) == A : Nat}, A, Arr.C4.Nat.up(n, 1n), Nat.add(X, B), Equal.sym(Nat, Nat.add(X, B), Nat.add(A, Arr.C4.Nat.up(n, 1n)), (%hc : {Nat.add(X, B) == Nat.add(A, Arr.C4.Nat.up(n, Arr.C4.Bit(_))) : Nat}; e)), h)
    case False{}:
      Equal.trans(Nat, Nat.add(X, B), Nat.add(A, Arr.C4.Nat.up(n, 0n)), A, (%hc : {Nat.add(X, B) == Nat.add(A, Arr.C4.Nat.up(n, Arr.C4.Bit(_))) : Nat}; e),
        Equal.trans(Nat, Nat.add(A, Arr.C4.Nat.up(n, 0n)), Nat.add(A, 0n), A, Equal.cong(Nat, Nat, y => Nat.add(A, y), Arr.C4.Nat.up(n, 0n), 0n, Arr.V.Up.zero(n)), Arr.C4.Nat.add_zero(A)))

def le32(+d: Nat) -> {Nat.is_lt(32n, 1n+Arr.AR.P2(5n+d)) == True{} : Bool}:
  %Equal.sym(Nat, Arr.AR.P2(d), 1n+Arr.AR.M(d), Arr.AR.p2m(d)) : {Nat.is_lt(32n, 1n+Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(_)))))) == True{} : Bool}
  {==}

# q + C = 8 P, the key's byte below the array's
def QV(+bp: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +d: Nat, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hPB: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +j: Nat, +B: Nat, +hj: {Nat.is_lt(j, 8n) == True{} : Bool}, +hB: {Nat.is_lt(B, Lk.Bd(d)) == True{} : Bool}, +hq: {U32.to_nat(CK.ck_q(bp, cnt)) == Nat.add(j, Rd.e8(B)) : Nat}) -> {Nat.add(Nat.add(j, Rd.e8(B)), C) == Rd.e8(P) : Nat}:
  +q = CK.ck_q(bp, cnt)
  +Qn = Nat.add(j, Rd.e8(B))
  +e = Equal.trans(Nat, Nat.add(U32.to_nat(q), U32.to_nat(cnt)), Nat.add(Qn, U32.to_nat(cnt)), Nat.add(Qn, C), Equal.cong(Nat, Nat, y => Nat.add(y, U32.to_nat(cnt)), U32.to_nat(q), Qn, hq), Equal.cong(Nat, Nat, y => Nat.add(Qn, y), U32.to_nat(cnt), C, hC))
  +b1 = Equal.trans(Bool, Nat.is_lt(Qn, Nat.double(Nat.double(Nat.double(1n+B)))), Nat.is_lt(Nat.add(j, Nat.double(Nat.double(Nat.double(B)))), Nat.add(8n, Nat.double(Nat.double(Nat.double(B))))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(j, y), Nat.double(Nat.double(Nat.double(1n+B)))), Rd.e8(B), Nat.double(Nat.double(Nat.double(B))), eq8(B)), Rd.add.lt(j, Nat.double(Nat.double(Nat.double(B))), 8n, hj))
  +b2 = Nt.DM(Nat.double(Nat.double(1n+B)), Nat.double(Nat.double(Lk.Bd(d))), Nt.DM(Nat.double(1n+B), Nat.double(Lk.Bd(d)), Nt.DM(1n+B, Lk.Bd(d), hB)))
  +bq = Nt.lt.le2(Qn, Nat.double(Nat.double(Nat.double(1n+B))), Arr.AR.P2(5n+d), b1, b2)
  +C5 = Nt.le.trans(C, 32n, Arr.AR.P2(5n+d), h33, le32(d))
  +s1 = Nt.addlt(C, Qn, Arr.AR.P2(5n+d), C5, bq)
  +s2 = Arr.BP.lt.trans(Nat.add(C, Qn), Arr.AR.P2(6n+d), Arr.C4.Nat.up(32n, 1n), s1, Nt.p2up(6n+d, 32n, h6))
  +s3 = Nt.lt.rw(Nat.add(U32.to_nat(q), U32.to_nat(cnt)), Nat.add(C, Qn), Arr.C4.Nat.up(32n, 1n), Equal.trans(Nat, Nat.add(U32.to_nat(q), U32.to_nat(cnt)), Nat.add(Qn, C), Nat.add(C, Qn), e, Nt.add.comm(Qn, C)), s2)
  Equal.trans(Nat, Nat.add(Qn, C), Nat.add(U32.to_nat(q), U32.to_nat(cnt)), Rd.e8(P), Equal.sym(Nat, Nat.add(U32.to_nat(q), U32.to_nat(cnt)), Nat.add(Qn, C), e),
    Equal.trans(Nat, Nat.add(U32.to_nat(q), U32.to_nat(cnt)), U32.to_nat(U32.shln(bp, 3n)), Rd.e8(P), NOWR(Nat.is_lt(U32.to_nat(U32.shln(bp, 3n)), U32.to_nat(cnt)), 32n, U32.to_nat(q), U32.to_nat(U32.shln(bp, 3n)), U32.to_nat(cnt), {==}, USUB(U32.shln(bp, 3n), cnt), s3), SH3(bp, P, hP, d, hPB, h6)))

# Exported: a passed check, the key's byte in the window
# -----------------------------------------------------

# an index in range reads the mirror tree's word
def val2(r: Array<U32> & U32) -> U32:
  match r:
    case (a, v):
      v

def GAT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +i: U32, +K: Nat, +hi: {U32.to_nat(i) == K : Nat}, +hK: {Nat.is_lt(K, Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.D.bt.get(t, i) == Arr.AR.A.at(d, t, K) : U32}:
  %hi : {Arr.D.bt.get(t, i) == Arr.AR.A.at(d, t, _) : U32}
  Equal.trans(U32, Arr.D.bt.get(t, i), val2(Array.get(U32, Arr.AR.toArr(t), i)), Arr.AR.A.at(d, t, U32.to_nat(i)),
    Equal.sym(U32, val2(Array.get(U32, Arr.AR.toArr(t), i)), Arr.D.bt.get(t, i), Equal.cong(Array<U32> & U32, U32, r => val2(r), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i))),
    Equal.cong(Array<U32> & U32, U32, r => val2(r), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(i))), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, Nt.lt.rw(U32.to_nat(i), K, Arr.AR.P2(d), hi, hK))))

# word 1 + R is in the array when its first byte is
def WIN(+d: Nat, +R: Nat, +x: Nat, +h: {Nat.is_lt(Nat.add(x, Ob.dd(R)), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(R, Arr.AR.P2(d)) == True{} : Bool}:
  Nt.lt.rw(R, Pk.q4(Ob.dd(R)), Arr.AR.P2(d), Equal.sym(Nat, Pk.q4(Ob.dd(R)), R, Pk.q4.c0(R)), Pk.q4.lt(Ob.dd(R), Arr.AR.P2(d), Nt.lt.k(x, Ob.dd(R), Lk.Bd(d), h)))

def up1(+k: Nat, +X: Nat, +h: {Nat.is_lt(4n, k) == True{} : Bool}) -> {Nat.is_lt(4n+X, 1n+Nat.add(k, X)) == True{} : Bool}:
  Nt.add.le.l(4n, k, X, Nt.lt.le1(4n, k, h))

def HBUF(+lo: U32, +hi: U32, +q: U32, +buf: U32, +cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hck: {okv(lo, hi, q, buf, cnt) == True{} : Bool}) -> {S.bitsn(C, buf) == S.bitsn(C, F.fun(lo, hi, U32.and(q, 31))) : List<&2, Bool>}:
  +v = F.fun(lo, hi, U32.and(q, 31))
  +eb = Nt.ueq(buf, U32.and(v, msk(cnt)), Arr.BP.and.l(U32.is_eq(buf, U32.and(v, msk(cnt))), U32.is_le(cnt, 32), hck))
  Equal.trans(List<&2, Bool>, S.bitsn(C, buf), S.bitsn(C, U32.and(v, msk(cnt))), S.bitsn(C, v), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(C, y), buf, U32.and(v, msk(cnt)), eb),
    Equal.trans(List<&2, Bool>, S.bitsn(C, U32.and(v, msk(cnt))), S.bitsn(C, U32.and(v, Rd.mask(C))), S.bitsn(C, v), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(C, U32.and(v, y)), msk(cnt), Rd.mask(C), msk.ok(cnt, C, hC, h33)),
    Fv.MKL(v, C, Nat.sub(32n, C), Rd.add.sub(C, 32n, h33))))

# the word after word R, when the reader is past its first byte
def HIW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +R: Nat, +k: Nat, +i: U32, +hR: {U32.to_nat(i) == R : Nat}, +P: Nat, +eP: {Nat.add(k, Ob.dd(R)) == P : Nat}, +hPB: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +h4: {Nat.is_lt(4n, k) == True{} : Bool}) -> {S.bbits(Rd.seg(4n, rs, 4n+Ob.dd(R))) == S.bitsn(32n, Arr.D.bt.get(Pk.packr(d, rs), (i + 1 : U32))) : List<&2, Bool>}:
  +l1 = Nt.lelt(4n+Ob.dd(R), Nat.add(k, Ob.dd(R)), Lk.Bd(d), up1(k, Ob.dd(R), h4), Nt.lt.rw(Nat.add(k, Ob.dd(R)), P, Lk.Bd(d), eP, hPB))
  +l2 = WIN(d, 1n+R, 0n, l1)
  +ei = Nt.succ.gen(i, R, hR, Arr.BP.lt.trans(1n+R, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), l2, Nt.p2up(d, 32n, hd)))
  Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(4n, rs, Ob.dd(1n+R))), S.bitsn(32n, Arr.AR.A.at(d, Pk.packr(d, rs), 1n+R)), S.bitsn(32n, Arr.D.bt.get(Pk.packr(d, rs), (i + 1 : U32))), W32(d, rs, 1n+R, l2, hl),
    Equal.cong(U32, List<&2, Bool>, y => S.bitsn(32n, y), Arr.AR.A.at(d, Pk.packr(d, rs), 1n+R), Arr.D.bt.get(Pk.packr(d, rs), (i + 1 : U32)), Equal.sym(U32, Arr.D.bt.get(Pk.packr(d, rs), (i + 1 : U32)), Arr.AR.A.at(d, Pk.packr(d, rs), 1n+R), GAT(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), (i + 1 : U32), 1n+R, ei, l2))))

# the k bytes from word R on, as the check reads them
def MIDV(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +R: Nat, +k: Nat, +i: U32, +hR: {U32.to_nat(i) == R : Nat}, +hRP: {Nat.is_lt(R, Arr.AR.P2(d)) == True{} : Bool}, +P: Nat, +eP: {Nat.add(k, Ob.dd(R)) == P : Nat}, +hPB: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +t: U32, +r: Nat, +hr: {U32.to_nat(t) == r : Nat}, +r32: {Nat.is_lt(r, 32n) == True{} : Bool}, +C: Nat, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +ek: {Nat.add(r, C) == Rd.e8(k) : Nat})
    -> {S.bbits(Rd.seg(k, rs, Ob.dd(R))) == S.app(S.bitsn(r, Arr.D.bt.get(Pk.packr(d, rs), i)), S.bitsn(C, F.fun(Arr.D.bt.get(Pk.packr(d, rs), i), Arr.D.bt.get(Pk.packr(d, rs), (i + 1 : U32)), t))) : List<&2, Bool>}:
  +tr = Pk.packr(d, rs)
  +lo = Arr.D.bt.get(Pk.packr(d, rs), i)
  +hi = Arr.D.bt.get(Pk.packr(d, rs), (i + 1 : U32))
  +elo = GAT(d, hd, tr, Pk.packr.perf(d, rs), i, R, hR, hRP)
  +k8 = lt64(k, Nt.lt.rw(Rd.e8(k), Nat.add(r, C), 64n, Equal.sym(Nat, Nat.add(r, C), Rd.e8(k), ek), Nt.lt.add2(r, 32n, C, 32n, r32, h33)))
  +M = S.bbits(Rd.seg(k, rs, Ob.dd(R)))
  +pz = PRE(Nat.is_lt(4n, k), d, rs, R, k, hi, hRP, hl, Nt.lt.le1(k, 8n, k8), {==}, h4 => HIW(d, hd, rs, hl, R, k, i, hR, P, eP, hPB, h4))
  +pz2 : Sigma<&2, &2, List<&2, Bool>, Z => {S.app(M, Z) == Fb.B64(lo, hi) : List<&2, Bool>}> = (%Equal.sym(U32, lo, Arr.AR.A.at(d, tr, R), elo) : Sigma<&2, &2, List<&2, Bool>, Z => {S.app(M, Z) == Fb.B64(_, hi) : List<&2, Bool>}>; pz)
  +hM = Equal.trans(Nat, S.blen(M), Rd.e8(k), Nat.add(r, C), Fv.seg.len(k, rs, Ob.dd(R)), Equal.sym(Nat, Nat.add(r, C), Rd.e8(k), ek))
  MID(M, lo, hi, t, r, Nat.sub(31n, r), hr, Rd.add.sub(r, 31n, r32), C, Nat.sub(32n, C), Rd.add.sub(C, 32n, h33), hM, pz2)

def CHK.b(+d: Nat, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool}, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hPE: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Pk.lenn(rs)) == True{} : Bool}, +c: Nat, +R: Nat, +k: Nat, +hR: {U32.to_nat(q5(CK.ck_q(bp, cnt))) == R : Nat}, +hB: {U32.to_nat(CK.ck_b(bp, cnt)) == Nat.add(c, Ob.dd(R)) : Nat}, +hr: {U32.to_nat(U32.and(CK.ck_q(bp, cnt), 31)) == Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(c)) : Nat}, +h32: {Nat.is_lt(U32.to_nat(U32.and(CK.ck_q(bp, cnt), 31)), 32n) == True{} : Bool}, +hj8: {Nat.is_lt(U32.to_nat(CK.ck_j(bp, cnt)), 8n) == True{} : Bool}, +eP: {Nat.add(k, Ob.dd(R)) == P : Nat}, +ek: {Nat.add(Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(c)), C) == Rd.e8(k) : Nat},
    +hck: {okv(Arr.D.bt.get(Pk.packr(d, rs), q5(CK.ck_q(bp, cnt))), Arr.D.bt.get(Pk.packr(d, rs), (q5(CK.ck_q(bp, cnt)) + 1 : U32)), CK.ck_q(bp, cnt), buf, cnt) == True{} : Bool}) -> CC.CKR(rs, E, bp, buf, cnt, P, C):
  +q = CK.ck_q(bp, cnt)
  +t = U32.and(q, 31)
  +j = U32.to_nat(CK.ck_j(bp, cnt))
  +B = U32.to_nat(CK.ck_b(bp, cnt))
  +r = Nat.add(j, Rd.e8(c))
  +hd = Nt.lt.k(6n, d, 32n, h6)
  +hBl = Arr.BP.lt.trans(B, Pk.lenn(rs), Lk.Bd(d), hbn, hl)
  +hRP = WIN(d, R, c, Nt.lt.rw(Nat.add(c, Ob.dd(R)), B, Lk.Bd(d), Equal.sym(Nat, B, Nat.add(c, Ob.dd(R)), hB), hBl))
  +hPB = Nt.lelt(P, E, Lk.Bd(d), hPE, hEd)
  +r32 = Nt.lt.rw(r, U32.to_nat(t), 32n, Equal.sym(Nat, U32.to_nat(t), r, hr), h32)
  +lo = Arr.D.bt.get(Pk.packr(d, rs), q5(q))
  +hi = Arr.D.bt.get(Pk.packr(d, rs), (q5(q) + 1 : U32))
  +v = F.fun(lo, hi, t)
  +mid = MIDV(d, hd, rs, hl, R, k, q5(q), hR, hRP, P, eP, hPB, t, r, hr, r32, C, h33, ek)
  +hb = HBUF(lo, hi, q, buf, cnt, C, hC, h33, hck)
  +vw = VIEWS(rs, E, P, C, buf, lo, v, R, c, j, k, B, Equal.sym(Nat, B, Nat.add(c, Ob.dd(R)), hB), eP, Nt.lt.le1(j, 8n, hj8), Nt.lt.le2(B, Pk.lenn(rs), E, hbn, hLE), hPE, mid, hb)
  +Cn = U32.to_nat((8 - CK.ck_j(bp, cnt) : U32))
  +eCn = Fv.sub.of(j, Cn, 8n, Equal.trans(Nat, Nat.add(j, Cn), Nat.add(Cn, j), 8n, Nt.add.comm(j, Cn), CC.CN8(CK.ck_j(bp, cnt), hj8)))
  (hbn, (hj8, Equal.trans(List<&2, Bool>, Rd.VW(rs, E, 1n+B, Cn, U32.shrn(Pk.Sp(rs, B), j)), Rd.VW(rs, E, 1n+B, Nat.sub(8n, j), U32.shrn(Pk.Sp(rs, B), j)), Rd.VW(rs, E, P, C, buf), Equal.cong(Nat, List<&2, Bool>, y => Rd.VW(rs, E, 1n+B, y, U32.shrn(Pk.Sp(rs, B), j)), Cn, Nat.sub(8n, j), eCn), vw)))

def CHK.k(+d: Nat, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool}, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hPE: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Pk.lenn(rs)) == True{} : Bool}, +c: Nat, +R: Nat, +hR: {U32.to_nat(q5(CK.ck_q(bp, cnt))) == R : Nat}, +hB: {U32.to_nat(CK.ck_b(bp, cnt)) == Nat.add(c, Ob.dd(R)) : Nat}, +hr: {U32.to_nat(U32.and(CK.ck_q(bp, cnt), 31)) == Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(c)) : Nat}, +h32: {Nat.is_lt(U32.to_nat(U32.and(CK.ck_q(bp, cnt), 31)), 32n) == True{} : Bool}, +hj8: {Nat.is_lt(U32.to_nat(CK.ck_j(bp, cnt)), 8n) == True{} : Bool},
    +hck: {okv(Arr.D.bt.get(Pk.packr(d, rs), q5(CK.ck_q(bp, cnt))), Arr.D.bt.get(Pk.packr(d, rs), (q5(CK.ck_q(bp, cnt)) + 1 : U32)), CK.ck_q(bp, cnt), buf, cnt) == True{} : Bool}, ex: Sigma<&2, &2, Nat, k => Sigma<&2, &2, {Nat.add(k, Ob.dd(R)) == P : Nat}, _ => {Nat.add(Nat.add(U32.to_nat(CK.ck_j(bp, cnt)), Rd.e8(c)), C) == Rd.e8(k) : Nat}>>) -> CC.CKR(rs, E, bp, buf, cnt, P, C):
  match ex:
    case (+k, +y):
      match y:
        case (+eP, +ek):
          CHK.b(d, h6, rs, hl, E, hLE, hEd, bp, buf, cnt, P, C, hP, hC, h33, hPE, hbn, c, R, k, hR, hB, hr, h32, hj8, eP, ek, hck)

def CHK.a(+d: Nat, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool}, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hPE: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Pk.lenn(rs)) == True{} : Bool},
    +hck: {okv(Arr.D.bt.get(Pk.packr(d, rs), q5(CK.ck_q(bp, cnt))), Arr.D.bt.get(Pk.packr(d, rs), (q5(CK.ck_q(bp, cnt)) + 1 : U32)), CK.ck_q(bp, cnt), buf, cnt) == True{} : Bool}, dq: Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, R => DQ(CK.ck_q(bp, cnt), c, R)>>) -> CC.CKR(rs, E, bp, buf, cnt, P, C):
  match dq:
    case (+c, +x1):
      match x1:
        case (+R, +x2):
          match x2:
            case (+hR, +x3):
              match x3:
                case (+hB, +x4):
                  match x4:
                    case (+hr, +x5):
                      match x5:
                        case (+hq, +x6):
                          match x6:
                            case (+h32, +hj8):
                              +j = U32.to_nat(CK.ck_j(bp, cnt))
                              +Bx = Nat.add(c, Ob.dd(R))
                              +hBl = Nt.lt.rw(Bx, U32.to_nat(CK.ck_b(bp, cnt)), Lk.Bd(d), Equal.sym(Nat, U32.to_nat(CK.ck_b(bp, cnt)), Bx, hB), Arr.BP.lt.trans(U32.to_nat(CK.ck_b(bp, cnt)), Pk.lenn(rs), Lk.Bd(d), hbn, hl))
                              +e = QV(bp, cnt, P, C, hP, hC, h33, d, h6, Nt.lelt(P, E, Lk.Bd(d), hPE, hEd), j, Bx, hj8, hBl, hq)
                              CHK.k(d, h6, rs, hl, E, hLE, hEd, bp, buf, cnt, P, C, hP, hC, h33, hPE, hbn, c, R, hR, hB, hr, h32, hj8, hck, EX(Ob.dd(R), P, Nat.add(Nat.add(j, Rd.e8(c)), C), Equal.trans(Nat, Nat.add(Rd.e8(Ob.dd(R)), Nat.add(Nat.add(j, Rd.e8(c)), C)), Nat.add(Nat.add(Nat.add(j, Rd.e8(c)), C), Rd.e8(Ob.dd(R))), Rd.e8(P), Nt.add.comm(Rd.e8(Ob.dd(R)), Nat.add(Nat.add(j, Rd.e8(c)), C)),
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(j, Rd.e8(c)), C), Rd.e8(Ob.dd(R))), Nat.add(Nat.add(Nat.add(j, Rd.e8(c)), Rd.e8(Ob.dd(R))), C), Rd.e8(P), Fv.ad3(Nat.add(j, Rd.e8(c)), C, Rd.e8(Ob.dd(R))),
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(j, Rd.e8(c)), Rd.e8(Ob.dd(R))), C), Nat.add(Nat.add(j, Nat.add(Rd.e8(c), Rd.e8(Ob.dd(R)))), C), Rd.e8(P), Equal.cong(Nat, Nat, y => Nat.add(y, C), Nat.add(Nat.add(j, Rd.e8(c)), Rd.e8(Ob.dd(R))), Nat.add(j, Nat.add(Rd.e8(c), Rd.e8(Ob.dd(R)))), Fv.aas(j, Rd.e8(c), Rd.e8(Ob.dd(R)))),
    Equal.trans(Nat, Nat.add(Nat.add(j, Nat.add(Rd.e8(c), Rd.e8(Ob.dd(R)))), C), Nat.add(Nat.add(j, Rd.e8(Bx)), C), Rd.e8(P), Equal.cong(Nat, Nat, y => Nat.add(Nat.add(j, y), C), Nat.add(Rd.e8(c), Rd.e8(Ob.dd(R))), Rd.e8(Bx), Equal.sym(Nat, Rd.e8(Bx), Nat.add(Rd.e8(c), Rd.e8(Ob.dd(R))), Fv.e8.add(c, Ob.dd(R)))),
    e))))))

def CHK(+d: Nat, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool}, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +h33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hPE: {Nat.is_lt(P, 1n+E) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Pk.lenn(rs)) == True{} : Bool}, +n: U32,
    +hck: {CC.ok(Pc.bits_check(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt})) == True{} : Bool}) -> CC.CKR(rs, E, bp, buf, cnt, P, C):
  +ov = okv(Arr.D.bt.get(Pk.packr(d, rs), q5(CK.ck_q(bp, cnt))), Arr.D.bt.get(Pk.packr(d, rs), (q5(CK.ck_q(bp, cnt)) + 1 : U32)), CK.ck_q(bp, cnt), buf, cnt)
  CHK.a(d, h6, rs, hl, E, hLE, hEd, bp, buf, cnt, P, C, hP, hC, h33, hPE, hbn, Equal.trans(Bool, ov, CC.ok(Pc.bits_check(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt})), True{}, Equal.sym(Bool, CC.ok(Pc.bits_check(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt})), ov, Equal.cong(D.Br & Bool, Bool, r => CC.ok(r), Pc.bits_check(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt}), (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt}, ov), BACK(Pk.packr(d, rs), bp, n, buf, cnt))), hck), D5(CK.ck_q(bp, cnt)))

# Exported: an invariant restarted at the key
# ------------------------------------------

# the reader is not past its window's view
def PLE(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, eof: Bool, +T: List<&2, Bool>, +r: Hb.RS, +m: Wm.Mp, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +h33: {Nat.is_lt(Hb.rC(r), 33n) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool}, +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(m), T) : List<&2, Bool>}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool})
    -> {Nat.is_lt(Hb.rP(r), 1n+Wr.ew(xb, eof, N)) == True{} : Bool}:
  match eof:
    case False{}:
      Nt.nlt.le(Hb.rP(r), N, hP)
    case True{}:
      +E = Nat.add(N, xb)
      +V = Hb.rview(Wp.win(z, I, N), E, r)
      +e1 = Equal.trans(Nat, S.blen(V), Nat.add(S.blen(V), 0n), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), Equal.sym(Nat, Nat.add(S.blen(V), 0n), S.blen(V), Arr.C4.Nat.add_zero(S.blen(V))), Ws.VLEN(xb, z, I, N, True{}, hE, hzI, T, r, m, hP, hV))
      +h1 = Equal.trans(Bool, Nat.is_lt(S.blen(V), 128n), Nat.is_lt(Nat.add(S.blen(Wm.menc(m)), S.blen(T)), 128n), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 128n), S.blen(V), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), e1), Lk.ge.addl(S.blen(Wm.menc(m)), S.blen(T), 128n, hT))
      Nt.lt.k(8n, Hb.rP(r), 1n+E, Fv.ROOM(Wp.win(z, I, N), E, Hb.rP(r), Hb.rC(r), S.bitsn(Hb.rC(r), Hb.rbuf(r)), V, RB.bits.len(Hb.rC(r), Hb.rbuf(r)), Nt.lt.le2(Hb.rC(r), 33n, 65n, h33, {==}), {==}, h1))

# what the check looks at, for the array t
def okb(+t: Arr.D.BT, +bp: U32, +buf: U32, +cnt: U32) -> Bool:
  okv(Arr.D.bt.get(t, q5(CK.ck_q(bp, cnt))), Arr.D.bt.get(t, (q5(CK.ck_q(bp, cnt)) + 1 : U32)), CK.ck_q(bp, cnt), buf, cnt)

def RESTB.ck(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +eof: Bool, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hi: {Hb.rinv(r) == True{} : Bool}, +hPE: {Nat.is_lt(Hb.rP(r), 1n+Wr.ew(xb, eof, N)) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}) -> CC.CKR(Wp.win(z, I, N), Wr.ew(xb, eof, N), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r)):
  +wn = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +wl = Wr.wlen(z, I, N, hzI)
  +hl = Nt.lt.rw(Pk.lenn(wn), N, Lk.Bd(d), wl, Rs.ENB(xb, hxb, eof, N, Lk.Bd(d), hEd))
  +hLE = Nt.lt.rw(Pk.lenn(wn), N, 1n+E, wl, Rs.WLE(xb, hxb, eof, N))
  +b = U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))
  CHK.a(d, h6, wn, hl, E, hLE, hEd, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), Hb.ri.P(r, hi), Hb.ri.C(r, hi), Hb.ri.c33(r, hi), hPE, Nt.lt.sub2(b, Pk.lenn(wn), N, wl, hbn), hck, D5(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))))

# a reader at a block head with the invariant, the check passed, the key's
# byte in the window: the invariant holds for start_at's reader at the key
def RESTB(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +eof: Bool, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, False{}}), +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool})
    -> Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{As.r0(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))))), o, fs, ps, False{}}):
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  Rs.REST.go(mfl, xb, hxb, z, I, N, n, d, eof, Q, T, F, G, os, pos, r, o, fs, ps, hd, h2, hn, hzI, hE, hEd, hi, hP, hV, g3, q,
                    RESTB.ck(xb, hxb, z, I, N, d, eof, Q, T, F, G, os, pos, r, o, fs, ps, hd, h2, h6, hzI, hE, hEd, hi, PLE(xb, z, I, N, eof, T, r, Wm.MH{o, fs, ps}, hzI, hE, Hb.ri.c33(r, hi), hP, hV, hT), hbn, hck))

# Exported: the chain's `ready`: the chain back, and whether the check
# passed and the window is at most 32 KiB (it is then exactly that: the
# chain was rebased first)
def READY(+t: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +ct: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>)
    -> {Cn.ready(Cn.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}, o, pos, ph, last}, crc, ct, total, from, at, eof, st}, em, out}) == (Cn.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}, o, pos, ph, last}, crc, ct, total, from, at, eof, st}, em, out}, Bool.and(okb(t, bp, buf, cnt), U32.is_le(pos, Cn.hist()))) : Cn.Ch & Bool}:
  Equal.cong(D.Br & Bool, Cn.Ch & Bool, r => Cn.ok_rd(r, o, pos, ph, last, crc, ct, total, from, at, eof, st, em, out), Pc.bits_check(D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}), (D.Br{Arr.AR.toArr(t), bp, n, buf, cnt}, okb(t, bp, buf, cnt)), BACK(t, bp, n, buf, cnt))
