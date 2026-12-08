# gralha-ustar's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
#
# tar.bend models the archive round trip as pure functions over byte lists,
# over ustar.bend's real code: archive is what a tar c writes with
# Ustar.header, the data, Ustar.padding and the 1024-byte trailer;
# unarchive packs the bytes as Words.read packs a file and walks them as
# Ustar.walk does, with Ustar.header_at.
import Base
import ./tar.bend as T
import ./ustar.bend as Ustar
import ../byte-words/lists.bend as BL

# Reading an archive back gives its members, in order, for members whose
# names are at most 100 bytes with no NUL, every character and data byte
# below 256 (T.members_ok), and an archive of at most 1 GiB.
law archive:
  for ms: List<&1, T.Member>
  for ok: {T.members_ok(ms) == True{} : Bool}
  for big: {BL.large(T.archive(ms)) == True{} : Bool}
  {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}

# A live header (its 512 bytes end within the n bytes read, and are not all
# zero) whose checksum field f (bytes 148..155) does not agree with the sum
# of its bytes (bytes 0..147 and 156..511, the field counted as eight
# spaces) reads as kind Ustar.bad_kind(), with no name and size 0, so the
# walk stops there.
law bad_sum:
  for arr: Array<U32>
  for off: U32
  for n: U32
  for s148: U32
  for sum: U32
  for f: String
  for live: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}
  for nz: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, False{}} : Ustar.Hz}
  for e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, s148} : Ustar.Hk}
  for e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", s148)}, (off + 156 : U32)) == Ustar.Hk{arr, sum} : Ustar.Hk}
  for ef: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, f) : Array<U32> & String}
  for bad: {Ustar.sum_ok(f, sum) == False{} : Bool}
  {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, "", 0, Ustar.bad_kind(), off, False{}} : Ustar.Hdr}
