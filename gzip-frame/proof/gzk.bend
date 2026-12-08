# gzip-frame's decode_checked: the decode, with the trailer's CRC32 (the
# le32 at n - 8) and ISIZE (the le32 at n - 4) handed back for the caller
# to check (DCK, LAWS' checked).
import Base
import ../../byte-words/words.bend as Words
import ../gzip.bend as Gz

# decode_checked from decode and the trailer's two words
def DCK(-a: Array<U32>, +n: U32, -b: Array<U32>, +m: U32, +I: U32, +C: U32,
    +eI: {Words.le32_at(a, (n - 4 : U32)) == (a, I) : Array<U32> & U32},
    +eC: {Words.le32_at(a, (n - 8 : U32)) == (a, C) : Array<U32> & U32},
    +eD: {Gz.decode(a, n) == (b, m) : Array<U32> & U32}) -> {Gz.decode_checked(a, n) == Gz.Dc{b, m, C, I} : Gz.Dc}:
  -P = Array<U32> & U32
  +eS = Equal.trans(P, Gz.gz_sized((a, I), n), Gz.gz_sized(Words.le32_at(a, (n - 4 : U32)), n), (b, m),
    Equal.cong(P, P, q => Gz.gz_sized(q, n), (a, I), Words.le32_at(a, (n - 4 : U32)), Equal.sym(P, Words.le32_at(a, (n - 4 : U32)), (a, I), eI)), eD)
  %Equal.sym(P, Words.le32_at(a, (n - 4 : U32)), (a, I), eI) : {Gz.dc_size(_, n) == Gz.Dc{b, m, C, I} : Gz.Dc}
  %Equal.sym(P, Words.le32_at(a, (n - 8 : U32)), (a, C), eC) : {Gz.dc_crc(_, I, n) == Gz.Dc{b, m, C, I} : Gz.Dc}
  %Equal.sym(P, Gz.gz_sized((a, I), n), (b, m), eS) : {Gz.dc_fin(_, C, I) == Gz.Dc{b, m, C, I} : Gz.Dc}
  {==}
