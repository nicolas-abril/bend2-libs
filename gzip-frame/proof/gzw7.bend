# Multi-member gzip, part 7: a member's magic at any offset (PROOF-PLAN.md
# in gralha-deflate, "Multi-member gzip"): bytes 31, 139 at w pass
# magic_at (gch2's LE, gch1's AND16).
import Base
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/bytes.bend as By
import ./gch1.bend as H1
import ./gch2.bend as H2

def MAG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +c2: U32, +c3: U32, +zs: List<&2, U32>, +hz: {z == BL.app(W, Con{31, Con{139, Con{c2, Con{c3, zs}}}}) : List<&2, U32>}) -> {Gz.magic_at(H2.AZ(d, z), w) == (H2.AZ(d, z), True{}) : Array<U32> & Bool}:
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(r), Words.le32_at(H2.AZ(d, z), w), (H2.AZ(d, z), By.b4(By.byte0(U32.and(31, 255)), By.byte0(U32.and(139, 255)), By.byte0(U32.and(c2, 255)), By.byte0(U32.and(c3, 255)))), H2.LE(d, hd, h2, z, hL, W, Con{31, Con{139, Con{c2, Con{c3, zs}}}}, hz, w, hw))
  +e2 = Equal.cong(U32, Array<U32> & Bool, u => (H2.AZ(d, z), U32.is_eq(u, 35615)), U32.and(By.b4(By.byte0(U32.and(31, 255)), By.byte0(U32.and(139, 255)), By.byte0(U32.and(c2, 255)), By.byte0(U32.and(c3, 255))), 65535), By.b4(By.byte0(U32.and(31, 255)), By.byte0(U32.and(139, 255)), Word.zero(8n), Word.zero(8n)), H1.AND16(By.byte0(U32.and(31, 255)), By.byte0(U32.and(139, 255)), By.byte0(U32.and(c2, 255)), By.byte0(U32.and(c3, 255))))
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.le32_at(H2.AZ(d, z), w)), Gz.gz_magic((H2.AZ(d, z), By.b4(By.byte0(U32.and(31, 255)), By.byte0(U32.and(139, 255)), By.byte0(U32.and(c2, 255)), By.byte0(U32.and(c3, 255))))), (H2.AZ(d, z), True{}), e1, e2)
