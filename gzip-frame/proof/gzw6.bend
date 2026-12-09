# Multi-member gzip, part 6: the walk past a member's trailer (PROOF-PLAN.md
# in gralha-deflate, "Multi-member gzip"). From the inflater's Fin (count
# k, stream end en) the walk reads ISIZE at en + 4, checks it against the
# member's count k - at and the counts against 2^30, and (chk) the CRC32
# at en against Crc32.fast over the member's bytes; all passing, it goes on
# at en + 8 with the count at + (k - at).
import Base
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../crc32/crc32.bend as Crc32
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt

def CHK(+d: Nat, +rs: List<&2, U32>, +e: Nat, +ls: List<&2, U32>, +at: U32, +m: U32, +en: U32, +t: U32, +crc: U32, +hc: {Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), en) == (Arr.AR.toArr(Pk.packr(d, rs)), crc) : Array<U32> & U32}, +hx: {Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, m, 0) == (Arr.AR.toArr(Pk.packr(e, ls)), crc) : Array<U32> & U32}, +chk: Bool) -> {Gz.wk_chk(chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t) == Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), t} : Gz.Wk}:
  match chk:
    case False{}:
      {==}
    case True{}:
      +e1 = Equal.cong(Array<U32> & U32, Gz.Wk, r => Gz.wk_crc(r, Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, m, 0), en, t), Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), en), (Arr.AR.toArr(Pk.packr(d, rs)), crc), hc)
      +e2 = Equal.cong(Array<U32> & U32, Gz.Wk, r => Gz.wk_crc((Arr.AR.toArr(Pk.packr(d, rs)), crc), r, en, t), Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, m, 0), (Arr.AR.toArr(Pk.packr(e, ls)), crc), hx)
      +e3 = Equal.cong(Bool, Gz.Wk, b => Gz.wk_crc_ok(b, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), en, t), U32.is_eq(crc, crc), True{}, Nt.ueqr(crc))
      Equal.trans(Gz.Wk, Gz.wk_crc(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), en), Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, m, 0), en, t), Gz.wk_crc((Arr.AR.toArr(Pk.packr(d, rs)), crc), Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, m, 0), en, t), Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), t}, e1,
        Equal.trans(Gz.Wk, Gz.wk_crc((Arr.AR.toArr(Pk.packr(d, rs)), crc), Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, m, 0), en, t), Gz.wk_crc((Arr.AR.toArr(Pk.packr(d, rs)), crc), (Arr.AR.toArr(Pk.packr(e, ls)), crc), en, t), Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), t}, e2, e3))

# Exported
def TRL(+d: Nat, +rs: List<&2, U32>, +e: Nat, +ls: List<&2, U32>, +at: U32, +k: U32, +en: U32, +isize: U32, +crc: U32, +hI: {Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), (en + 4 : U32)) == (Arr.AR.toArr(Pk.packr(d, rs)), isize) : Array<U32> & U32}, +hs: {U32.is_eq(isize, (k - at : U32)) == True{} : Bool}, +hf: {Bool.and(U32.is_le((k - at : U32), 1073741824), U32.is_le((at + (k - at : U32) : U32), 1073741824)) == True{} : Bool}, +hc: {Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), en) == (Arr.AR.toArr(Pk.packr(d, rs)), crc) : Array<U32> & U32}, +hx: {Crc32.fast(Arr.AR.toArr(Pk.packr(e, ls)), at, (k - at : U32), 0) == (Arr.AR.toArr(Pk.packr(e, ls)), crc) : Array<U32> & U32}, +chk: Bool) -> {Gz.wk_fin(Gz.Fin{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), k, en}, at, chk) == Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), (at + (k - at : U32) : U32)} : Gz.Wk}:
  +m = (k - at : U32)
  +t = (at + m : U32)
  +e1 = Equal.cong(Array<U32> & U32, Gz.Wk, r => Gz.wk_trl(r, Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, chk), Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), (en + 4 : U32)), (Arr.AR.toArr(Pk.packr(d, rs)), isize), hI)
  +e2 = Equal.cong(Bool, Gz.Wk, b => Gz.wk_fits(b, Bool.and(U32.is_le(m, 1073741824), U32.is_le(t, 1073741824)), chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t), U32.is_eq(isize, m), True{}, hs)
  +e3 = Equal.cong(Bool, Gz.Wk, b => Gz.wk_fits(True{}, b, chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t), Bool.and(U32.is_le(m, 1073741824), U32.is_le(t, 1073741824)), True{}, hf)
  Equal.trans(Gz.Wk, Gz.wk_trl(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), (en + 4 : U32)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, chk), Gz.wk_trl((Arr.AR.toArr(Pk.packr(d, rs)), isize), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, chk), Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), t}, e1,
    Equal.trans(Gz.Wk, Gz.wk_fits(U32.is_eq(isize, m), Bool.and(U32.is_le(m, 1073741824), U32.is_le(t, 1073741824)), chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t), Gz.wk_fits(True{}, Bool.and(U32.is_le(m, 1073741824), U32.is_le(t, 1073741824)), chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t), Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), t}, e2,
      Equal.trans(Gz.Wk, Gz.wk_fits(True{}, Bool.and(U32.is_le(m, 1073741824), U32.is_le(t, 1073741824)), chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t), Gz.wk_fits(True{}, True{}, chk, Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), at, m, en, t), Gz.Wgo{Arr.AR.toArr(Pk.packr(d, rs)), Arr.AR.toArr(Pk.packr(e, ls)), (en + 8 : U32), t}, e3,
        CHK(d, rs, e, ls, at, m, en, t, crc, hc, hx, chk))))
